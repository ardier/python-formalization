# Python/bltinmodule.c: round 1 (TM-0618)

Branch `tharkun/contrib-bltinmodule` of the fork, from upstream main 2841f99f. New module `Bltin`
(`lean/PyLean/Bltin.lean`, `lean/PyLean/Bltin/*.lean`, `difftest/bltin_diff.py`), wired with one line each in
`lean/PyLean.lean`, `lean/PyLean/All.lean` and `lean/DiffMain.lean` (a new module has no other way in).
`tools/qwen-pf/` (the Qwen pipeline) is `export-ignore` and is not part of an upstream PR.

## Rows (the bar of coverage/REVIEW_PROMPT.md; the review itself is left to the independent reviewers)

| row | Lean (mirror) | property / theorem | mirror | property | proven | difftest | tsv |
|---|---|---|---|---|---|---|---|
| builtin_ord (2233-2271) | `Bltin/Ord.lean` `builtinOrd` | `OrdValue`, `OrdChrInverse` | yes | yes | yes | yes | modelled |
| builtin_chr (790-811) | `Bltin/Ord.lean` `builtinChr` (over `asLongAndOverflow`, `fromOrdinal`, `unicodeCharChecked`) | `ChrValue`, `OrdChrInverse` | yes | yes | yes | yes | modelled |
| builtin_abs (368-372) | `Bltin/Obj.lean` `builtinAbs` = `PyNumber_Absolute` (TypeObj `pyNumberAbsolute`) | `AbsValue` | yes | yes | yes | yes | modelled |
| builtin_len (1998-2009) | `Bltin/Obj.lean` `builtinLen` (TypeObj `pyObjectSize`, `PyLong_FromSsize_t`) | `LenValue` | yes | yes | yes | yes | modelled |
| min_max (2045-2161) | `Bltin/MinMax.lean` `minMax`, `parseMinMaxKw`, `minMaxStep`, `minMaxArgs`, `minMaxIter` | `MinMaxFirstExtreme`, `MinMaxEdges` | yes | yes | yes | yes | modelled |
| builtin_min (2165-2168) | `builtinMin` | same | yes | yes | yes | yes | modelled |
| builtin_max (2182-2185) | `builtinMax` | same | yes | yes | yes | yes | modelled |
| builtin_sorted (2745-2773) | not this round | | | | | | todo |
| filter/map/zip `_dealloc`, `_traverse` (6 rows) | | | | | | | excluded (`no-behaviour:`, the AGENTS.md GC/dealloc policy) |

What each mirror covers, and where the C code's failure paths are:
- `ord`: the three storage checks in C's order, the `size == 1` fall-through to the length `TypeError`
  (`%zd`), `%.200s` of `tp_name` (cut at 200 UTF-8 bytes without splitting a character, TypeObj `trunc`).
  Subclasses of str/bytes/bytearray are read by storage; the difftest gives them failing `__len__`/`__getitem__`.
- `chr`: `PyLong_AsLongAndOverflow` (an int by its digits, anything else through `_PyNumber_Index`, whose
  exception propagates), the overflow and `SIZEOF_INT < SIZEOF_LONG` clamps, `PyUnicode_FromOrdinal`.
- `abs`, `len`: over TypeObj's world, so user `__abs__`/`__len__` run through `rt` and may raise, return a
  non-int, a negative or a huge value; `LenValue` covers every one of those outcomes and the builtin
  containers; `callBuiltin_abs`/`callBuiltin_len` prove the interpreter's `abs`/`len` are these functions.
- `min_max`: keyword parse of `"|$OO:min"` as `vgetargskeywordsfast_impl` does it (count check, then the
  first unexpected keyword with `_Py_CalculateSuggestions`' "Did you mean"), the no-argument and
  default-with-positional errors, `PyObject_GetIter`, `keyfunc == None`, the loop with `PyIter_Next`,
  `PyObject_CallOneArg(keyfunc)` and `PyObject_RichCompareBool(val, maxval, op)` each able to raise or
  change the world, the tie rule (keep the earlier), and the empty/default ending.
- `MinMaxFirstExtreme` is stated for any comparison that is a strict weak order without side effects
  and any pure key (julia-in-lean's form): the result is the FIRST extreme argument, which is the
  documented tie rule. It needs two or more positional arguments; the single-iterable form has
  `MinMaxEdges` (empty, default, `iter()` failure) and the difftest, not yet a first-extreme theorem.

Numbers (all inside `bern-run`, CPython 3.15.2 in bubblewrap): see NUMBERS in the lane folder.
- `lake build`: 4688 jobs, OK; `lake env lean Audit.lean`: `6037 properties: 5236 proven, 703 refuted, 98 open, 0 failing`
  (7 new, all proven; 6038/5237 with the dry-run row).
- `difftest/bltin_diff.py --cases 50000`, seeds 1, 2, 3: `python 3.15.2: 50000/50000 agree` each (seed 1: chr 12657,
  ord 12338, minmax 10015, len/abs scenarios 14990). len/abs run as TypeObj scenarios (`fn: scenario`) through the
  interpreter's `abs`/`len`, which `callBuiltin_abs`/`callBuiltin_len` prove equal to `builtinAbs`/`builtinLen`.
- `scripts/check_coverage.py`: rc 0; `coverage/registry.tsv` re-exported (+7 rows).

## Tharkun receipts: import or keep

F = fork branch `origin/tharkun/tm0604-lean-egglog` `lean/PyLean/`; N = `benchmarks/absint_equivalences/lean/` (TM-0604).

| row | Tharkun receipt | import ours? | adapter / why not |
|---|---|---|---|
| ord, chr | F/Ordinal/Model.lean:19 `builtinChr`, :47 `builtinOrd`; users F/Tharkun/ContractBuiltinsMissing.lean:41,54, N/adapter.json:2038,2048 | yes | `Ordinal.builtinChr r = Bltin.builtinChr (.other (Long.ofInt <$> r))` (both are `chrSpec`); `Ordinal.builtinOrd x = Long.toInt <$> Bltin.builtinOrd (conv x)`, with `trunc 200 name = name` for `.other` (Ordinal takes the name already cut). `OrdChrInverse` is the ord-of-chr row. |
| abs | F/BuiltinSeq/Model.lean:34 `builtinAbs : Int → Int`; ~25 int laws (IntegerLaws, Additional, SearchAndExtrema, ContractBuiltinsNumbers/Operator) | keep ours as the general semantics, Tharkun keeps its own | `AbsValue` conjunct 1 gives the same value for an int slot, but the receipts use a pure `Int` inside arithmetic (exact-int reading); switching would put every law inside a world. |
| len | F/BuiltinSeq/Model.lean:20 `objectSize`, :27 `builtinLen`; ~90 rows (BytesOps, Str, StrOps, ListObservations, N/TharkunNative.lean:187-1231) | keep Tharkun's | Tharkun's input is an exact object with no `__len__` and no world; `LenValue` has no `bytes` conjunct (TypeObj's `callLen` has none). Adapter for lists/str/tuple: `LenValue` conjuncts 1-3. |
| min, max | F/BuiltinCmp/Model.lean:21 `scan`, :26 `maximum`, :30 `extreme`; ~60 rows | keep Tharkun's for now | Tharkun compares exact ints (`longRichcompare`, pure, total) and returns `Int`; on a total order `FirstExtreme` implies its `maximum`/`minimum` for 2+ arguments. The one-iterable `extreme` needs the iterator lemma we do not have yet. |
| sorted | F/BuiltinSeq/Model.lean:43, F/TypedSort, F/CollectionLengths/Props.lean:18 | n/a | no upstream model yet. |

Any swap means regenerating N/adapter.json and N/statements.golden.

## Rest of Python/bltinmodule.c (estimate)

70 rows: 1 modelled before (`builtin___import___impl`), 7 here, 1 by the dry run (`builtin_callable`), 6 excluded here, 55 todo. The order and
tiers are in `tools/qwen-pf/queue.tsv` (Qwen's queue):
- tier 1-2 (16 rows: callable, repr, ascii, hash, id, format, divmod, pow, getattr/hasattr/setattr/delattr,
  iter, next, isinstance, issubclass): one call into a TypeObj model each; ~0.5-1 h per row by hand.
- tier 3-5 (10 rows: bin/oct/hex/round, all/any, cs_* and sum): LongObj formatting and Binary64; sum is
  the big one (234 lines, int and float fast paths, compensated sum): ~1 day.
- tier 6 (13 rows: filter/map/zip objects incl. strict zip, reduce/setstate): iterator objects in TypeObj; ~1-2 days.
- tier 8-10 (17 rows: aiter/anext, dir/vars/globals/locals, print/input, compile/eval/exec,
  __build_class__, update_bases, breakpoint, lazy import, _PyBuiltin_Init): need frame, I/O and compiler
  models; several are honest exclusions or long projects.
- builtin_sorted: `PySequence_List` + `list.sort`; TypeObj stubs `list.sort`, and ListSort's model is over
  pure `Py` comparisons. A bridge (or a TypeObj `list.sort` over ListSort's fallible sort) is ~0.5 day.

## The Qwen pipeline (tools/qwen-pf/, not for upstream)

- `make-packet.py <row> <dir>`: TASK.md (the bar), source.c (3.15.2 lines and docstring), callees.md (where
  each callee is modelled), row.tsv, examples/ (these rows), skeleton Row.lean and row_diff.py.
- `accept.sh <row> <dir>`: static checks (forbidden tokens incl. elaboration-time code, imports, namespace,
  pyFns only bltinmodule.c rows), install into `Bltin/Rows/`, lake build and Audit in bubblewrap,
  difftest 50,000 + 20,000 cases on 3.15.2 in bubblewrap (>= 10,000 of the row's own fn), coverage row and
  registry export, `check_coverage.py`, commit. Any failure restores the tree.
- `run.sh`: the loop Qwen runs in (bwrap: packet read-write, built library, toolchain and CPython read-only).
- `queue.tsv`: 61 rows in 10 tiers, small and self-contained first.
- Dry run (16 Dec 18:1x): `builtin_callable`, packet written by hand in the model's place
  (`.scratch/qwen-pf/dry-callable`), `CPUS=64-71 tools/qwen-pf/accept.sh builtin_callable <packet>`:
  `ACCEPT builtin_callable 7a3d30d8` in 2 min 54 s (static checks passed; Audit 6038 properties, 0 failing;
  50000/50000 and 20000/20000 agree, 50000 cases of builtin_callable; tsv row modelled; check_coverage rc 0).
  The commit is separate and can be dropped from the first PR. Negative checks: a packet with `sorry` is rejected
  by the static check, one with a broken proof by `lake build`; both leave `git status` clean.
- Not checked: `run.sh` itself (it starts Qwen; the manager runs it). The acceptance trusts the model's
  `row_diff.py` to test the row honestly (>= 10,000 cases of its fn is the only floor): the independent review
  must read it.

## Round 2: rows written by Qwen and accepted by tools/qwen-pf/accept.sh (listed 18 Dec 10:56)

Totals on this branch (coverage/methods/Python__bltinmodule.c.tsv): 70 rows, 35 modelled (1 before + 7 round 1 + 27 below), 6 excluded, 29 todo.
accept.sh machine-checks: build, Audit.lean 0 failing, proofs with no forbidden token, difftest 50,000 (seed 1) + 20,000 (seed 2) cases agreeing with CPython 3.15.2, coverage row -> modelled. The MIRROR item (C body faithfully mirrored, line citations) is not machine-checked: it is left to the independent review.

| row | Lean file | proven statements | mirror | property | proven | difftest | tsv |
|---|---|---|---|---|---|---|---|
| builtin_callable (dry run: packet written by hand, 16 Dec) | `Bltin/Rows/Callable.lean` | callableValue_proven, callBuiltin_callable | review | yes | yes | yes (50k+20k) | modelled |
| builtin_repr | `Bltin/Rows/Repr.lean` | reprValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_ascii | `Bltin/Rows/Ascii.lean` | asciiValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_hash | `Bltin/Rows/Hash.lean` | hashValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_id_impl | `Bltin/Rows/IdImpl.lean` | idValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_format_impl | `Bltin/Rows/FormatImpl.lean` | formatValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_divmod_impl | `Bltin/Rows/DivmodImpl.lean` | divmodValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_pow_impl | `Bltin/Rows/PowImpl.lean` | powValue_proven, powArgs_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_hasattr_impl | `Bltin/Rows/HasattrImpl.lean` | hasattrValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_getattr | `Bltin/Rows/Getattr.lean` | getattrValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_setattr_impl | `Bltin/Rows/SetattrImpl.lean` | setattrIsAssignment_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_delattr_impl | `Bltin/Rows/DelattrImpl.lean` | delattrIsDelete_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_iter | `Bltin/Rows/Iter.lean` | getD_push_last, getD_push_of_lt, iterValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_next | `Bltin/Rows/Next.lean` | nextValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_isinstance_impl | `Bltin/Rows/IsinstanceImpl.lean` | isinstanceValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_bin | `Bltin/Rows/Bin.lean` | longFormat_two, binValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_issubclass_impl | `Bltin/Rows/IssubclassImpl.lean` | issubclassValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_oct | `Bltin/Rows/Oct.lean` | longFormat_eight, octValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_hex | `Bltin/Rows/Hex.lean` | longFormat_sixteen, hexValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_round_impl | `Bltin/Rows/RoundImpl.lean` | roundValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_all | `Bltin/Rows/All.lean` | allValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| builtin_any | `Bltin/Rows/Any.lean` | anyValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| cs_add | `Bltin/Rows/CsAdd.lean` | csAddValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| cs_to_double | `Bltin/Rows/CsToDouble.lean` | csToDoubleValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| filter_new | `Bltin/Rows/FilterNew.lean` | getD_push_last, getD_push_of_lt, filterNewValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| filter_vectorcall | `Bltin/Rows/FilterVectorcall.lean` | getD_push_last, getD_push_of_lt, filterVectorcallValue_proven | review | yes | yes | yes (50k+20k) | modelled |
| cs_from_double | `Bltin/Rows/CsFromDouble.lean` | csFromDoubleValue_proven | review | yes | yes | yes (50k+20k) | modelled |
