# Modules/_bisectmodule.c: round 1 (TM-0666)

Branch `tharkun/contrib-bisectmodule` of the fork, from upstream main `aeb5f5a2`. New module
`Bisect` (`lean/PyLean/Bisect.lean`, `lean/PyLean/Bisect/{Model,Props,Diff,Scenario}.lean`,
`difftest/bisect_diff.py`), wired with one line each in `lean/PyLean.lean`,
`lean/PyLean/All.lean` and `lean/DiffMain.lean`. `lean/.lake` was copied from TM-0618's
cache; full `lake build` was run under both lake locks.

## Rows (the bar of coverage/REVIEW_PROMPT.md; the review itself is left to the independent reviewers)

| row | lines | Lean (mirror) | property / theorem | mirror | property | proven | difftest | tsv |
|---|---|---|---|---|---|---|---|---|
| `get_sq_item` | 33-50 | `getSqItem` | `GetSqItemExact` / `getSqItemExact_proven` | yes | yes | yes | yes | modelled |
| `internal_bisect_right` | 53-145 | `internalBisectRight`, `bisectRightLoop`, `compareRight`, `getSqItem` | `BisectRightPartition`, `BisectHiMinusOne`, `BisectFailure` | yes | yes | yes | yes | modelled |
| `_bisect_bisect_right_impl` | 170-175 | `bisectRightImpl`, `bisectRightPublic` | `BisectRightPartition`, `BisectBounds`, `BisectHiMinusOne`, `BisectFailure` | yes | yes | yes | yes | modelled |
| `internal_bisect_left` | 233-325 | `internalBisectLeft`, `bisectLeftLoop`, `compareLeft`, `getSqItem` | `BisectLeftPartition`, `BisectHiMinusOne`, `BisectFailure` | yes | yes | yes | yes | modelled |
| `_bisect_bisect_left_impl` | 351-356 | `bisectLeftImpl`, `bisectLeftPublic` | `BisectLeftPartition`, `BisectBounds`, `BisectHiMinusOne`, `BisectFailure` | yes | yes | yes | yes | modelled |
| `_bisect_insort_right_impl` | 198-230 | `insortRightImpl`, `listInsertExact`, `callMethodInsert`, `insortRightPublic` | `InsortRightList`, `BisectBounds`, `BisectFailure` | yes | yes | yes | yes | modelled |
| `_bisect_insort_left_impl` | 380-411 | `insortLeftImpl`, `listInsertExact`, `callMethodInsert`, `insortLeftPublic` | `InsortLeftList`, `BisectBounds`, `BisectFailure` | yes | yes | yes | yes | modelled |
| `get_bisect_state` | 25-30 | - | - | - | - | - | - | excluded `no-behaviour:` (PyModule_GetState + assert, no Python-visible effect; as arraymodule `get_array_state`) |
| `bisect_clear` | 430-435 | - | - | - | - | - | - | excluded `no-behaviour:` (Py_CLEAR of the state's interned string; tp_clear policy) |
| `bisect_free` | 438-441 | - | - | - | - | - | - | excluded `no-behaviour:` (module teardown calling `bisect_clear`) |
| `bisect_modexec` | 444-452 | - | - | - | - | - | - | excluded `internal-bootstrap:` (module exec interns `"insert"`; as `array_modexec`) |
| `PyInit__bisect` | 474-477 | - | - | - | - | - | - | excluded `internal-bootstrap:` (returns `PyModuleDef_Init`; as `PyInit_array`) |

All 12 rows are settled: 7 modelled (8 registry entries, all `.proven`), 5 excluded with the
policy reasons above.

## What each mirror covers, and where the C failure paths are

- `get_sq_item`: `slotIn .sq_item` first; else `mp_subscript` gives `"%.200s is not a
  sequence"`, otherwise `"'%.200s' object does not support indexing"`, with `tp_name` cut at
  200 UTF-8 bytes (`trunc 200`), world unchanged. All three branches are in `GetSqItemExact`.
- `internal_bisect_right` / `internal_bisect_left`: `hi == -1` -> `PySequence_Size` (error
  propagates, success sets `hi = n`; `BisectHiMinusOne`), `get_sq_item`, `Py_EnterRecursiveCall`
  (fallible `enterRec` hook; failure propagates, `BisectFailure`), `tp = Py_TYPE(item)`,
  `compare = tp->tp_richcompare` read once before the loop, unsigned midpoint
  `((size_t)lo + hi) / 2` (`bisectMid`, exact 64-bit wrap model), `sq_item` probe, key call
  when `key != Py_None`, fast path when `compare != NULL && Py_IS_TYPE(litem, tp)` with
  `Py_True`/`Py_False`/`NULL`/`Py_NotImplemented`/`PyObject_IsTrue`, `NotImplemented` clearing
  `compare` and falling back to `PyObject_RichCompareBool`, generic path otherwise. Every
  callback can raise and change the world; the loop threads the world and propagates errors.
  Fuel `bisectFuel = 64` is proved sufficient for every `Py_ssize_t` interval with `0 ≤ lo`
  (`width_lt_fuel`); negative `lo` (out of contract: the clinic converter refuses it) can
  cycle in C through the unsigned midpoint and is not claimed.
- `_bisect_bisect_right_impl` / `_bisect_bisect_left_impl`: the body is the call to the
  internal search; `bisectRightPublic` / `bisectLeftPublic` add the Argument Clinic
  conversions in C order: `lo` through `_PyNumber_Index` + `PyLong_AsSsize_t`
  (`OverflowError("Python int too large to convert to C ssize_t")`), then the
  `"lo cannot be negative"` `ValueError`, then `hi` through `_Py_convert_optional_to_ssize_t`
  (`None` -> -1; non-index `TypeError("argument should be integer or None, not '...'")`;
  out-of-range `OverflowError("cannot fit '...' into an index-sized integer")`). `BisectBounds`
  proves every error message and that `lo` is converted before `hi` (so a negative `lo` wins
  over an unconvertible `hi`).
- `_bisect_insort_right_impl` / `_bisect_insort_left_impl`: with `key == None` the search
  item is `x`; otherwise `key_x = key(x)` first (its exception propagates before any insert,
  `BisectFailure`), then the search uses `key_x` while still applying `key` to every probed
  element. `PyList_CheckExact(a)` uses `PyList_Insert` (`ins1`: clip negative `where += n`,
  then `[0, n]`, then insert); other objects call `_PyObject_CallMethod(a, "insert", "nO",
  index, x)` (`PyObject_GetAttr`, `PyCallable_Check` with
  `TypeError("attribute of type '%.200s' is not callable")`, then call with the index as an
  int and `x`). Both return `None`. `InsortRightList` / `InsortLeftList` prove on an exact
  sorted list (pure strict-weak-order comparison and pure key) that the result is `None`,
  exactly one element is inserted at the search's rightmost/leftmost valid position, the list
  remains sorted by key, and it is a permutation of `x :: xs`.

Scope limits stated in the code: `_PyArg_UnpackKeywords` itself is not modelled (the public
models start from unpacked values; the difftest only emits valid calls); the recursion guard
is a fallible hook, not the C-stack accounting/message; `Py_DECREF`/`Py_SETREF` finalization
and `list_resize`'s `MemoryError` are out of scope (as in the surrounding models). Non-exact
`insort` targets' `insert` method may do anything; the sortedness theorem is for exact lists.

## Properties proved (all in `lean/PyLean/Bisect/Props.lean`)

- `GetSqItemExact`: every branch of `get_sq_item` including both messages and 200-byte cut.
- `BisectRightPartition`: for any sequence, `0 <= lo <= hiEff <= n` (`hi = -1` means
  `PySequence_Size(list) = n`), any strict weak order `<` without side effects and any pure
  key, `internal_bisect_right` and `_bisect_bisect_right_impl` return `ip in [lo, hiEff]`
  with `not (item < key(a[m]))` on `a[lo:ip]` and `item < key(a[m])` on `a[ip:hiEff]`.
- `BisectLeftPartition`: the same with `key(a[m]) < item` on the left and `not (...)` on the
  right. Together these are the docstring/doc partition properties for `bisect_left` /
  `bisect_right`, for any generic element type with a strict weak order (default key is
  `k = id`).
- `BisectBounds`: all clinic `lo`/`hi` bounds and messages, `lo` before `hi`, `hi = None` /
  explicit `None` -> -1, and explicit `hi = -1` passed to the search.
- `BisectHiMinusOne`: `hi = -1` calls `PySequence_Size(list)`, propagates its exception, and
  on success is the loop with `hi = n`.
- `BisectFailure`: `get_sq_item`, `Py_EnterRecursiveCall`, and `key(x)` failures propagate
  unchanged with the callback's world before any insertion.
- `InsortRightList` / `InsortLeftList`: exact-list insort keeps the list sorted by key and
  adds exactly one element (permutation), with the rightmost/leftmost tie rule.

## Tharkun receipt (`BisectBisectLeft`)

`src/tharkun/solve/contracts/rules_bisect.py` `BisectBisectLeft` (and `BisectInsort`) currently
states the return type/leftmost insertion description, `may_raise_other` for arbitrary
`__lt__`, `TypeError` for missing `__len__`/`__index__`, and `may_execute_callback`; it does
not state the partition property. It could use the proven `BisectLeftPartition` (and
`BisectRightPartition` for the right twin) as a receipt for the return-value contract in the
sorted, pure strict-weak-order case (and `InsortRightList` for exact-list insort's in-place
mutation + None). Our soundness reading is narrower than Tharkun's rule and should stay that
way: our partition theorems require the list sorted by the key, a strict weak order without
side effects and a pure key, and say nothing about unsorted inputs or raising/mutating
comparisons; Tharkun keeps `may_raise_other`, `may_execute_callback`, and "unsorted input
gives a meaningless result". `BisectFailure`/`BisectBounds` match Tharkun's error-class
reading for the C accelerator (including the exact clinic messages, which Tharkun's rule does
not promise), and Tharkun's `BisectInsort` is an alias of `insort_right` over arbitrary
objects with a user `insert` method, while our sortedness/permutation theorem is exact-list
only.

## Numbers (inside bern-run -b, CPython 3.15.2; see NUMBERS in the lane folder)

- `lake build`: `4734` jobs, `Build completed successfully`.
- `lake env lean Audit.lean`: `6089 properties: 5280 proven, 711 refuted, 98 open, 0 failing`
  (8 new entries, all proven).
- `difftest/bisect_diff.py`: seed 1 `50000/50000 agree`, seed 2 `20000/20000 agree`, seed 3
  `20000/20000 agree` on `python 3.15.2`. The scenarios cover lists/tuples/strings/dicts,
  `__getitem__`/`__len__`-only and raising classes, `__len__` edge returns, all `lo`/`hi`
  edges (0, ±1, n±1, 2**63, bools, None, floats, strings, `__index__` objects returning
  values/raising/non-int, 200-byte class names), keys (identity/negation/constant/attribute/
  raising/None), `__lt__` returning bool/int/str/None/NotImplemented/raising and `__bool__`
  raising, same-type fast path vs different-type fallback, and `insort` on exact lists, list
  subclasses overriding `insert`, custom `insert` (logging, raising, returning values), no
  `insert`, and non-callable `insert`.
- `scripts/check_coverage.py`: rc 0; `coverage/registry.tsv` re-exported (+8 rows).

## Rest of `Modules/_bisectmodule.c`

None: all 12 rows are modelled (7) or excluded (5). The clinic wrapper functions themselves
are not separate rows in `coverage/methods/Modules___bisectmodule.c.tsv`; their conversions
are mirrored in `convLo`/`convHi` and proved in `BisectBounds`. No review files were written
(the manager runs the independent review).

## Round 6 (2026-12-18): `KeyIs` at the search world + keyed non-vacuity

- `KeyIs` now takes the search world `w0` and the predicate `P` of values the key is
  applied to (`KeyDomain get n` for searches, `v = x ∨ KeyDomain get n v` for insort), so
  the keyed branch is not vacuous: it only assumes the key call succeeds at `w0` on the
  list elements (and `x`).
- `stdCmpWorld` now also carries the int `nb_absolute` slot (`long_abs`) and a
  `builtin_function_or_method` cell holding `abs`; `KeyedNonvacuous` / `keyed_nonvacuous`
  prove `abs` on the standard ints `-1, 0, 1` computes `abs` without changing the world.
- Entry `bisect-key-nonvacuous` added; partition/insort entry statements name `KeyIsOn`.
- `lake build` 4734 jobs; Audit `6094 properties: 5285 proven, 711 refuted, 98 open, 0
  failing`; `check_coverage.py` rc 0; `bisect_diff.py --cases 50000 --seed 1` 50000/50000
  agree on 3.15.2.
