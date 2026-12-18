# Modules/_collectionsmodule.c: round 1 (TM-0666)

Branch `tharkun/contrib-collectionsmodule` of the fork, from upstream main `aeb5f5a2`. Settles the 3
todo rows of `Modules/_collectionsmodule.c` (deque_richcompare, deque_dealloc, dequeiter_len); no new
module or registry area. `lean/PyLean/Sequences/{DequeModel,DequeCompare,Diff}.lean`,
`lean/PyLean/Sequences.lean`, `coverage/methods/Modules___collectionsmodule.c.tsv`,
`coverage/registry.tsv`, `difftest/sequences_diff.py`, `difftest/collections_rows_diff.py`.

## Rows (the bar of coverage/REVIEW_PROMPT.md; the review itself is left to the independent reviewers)

| row | lines | Lean (mirror) | property / theorem | mirror | property | proven | difftest | tsv |
|---|---|---|---|---|---|---|---|---|
| `deque_richcompare` | 1664-1740 | `Deque.richcompareRe` (+ `RichOut`, `resOf`, `richLoopRe`, `endCmp`) | `DequeCompareRe`, `DequeCompareSeq` | yes | yes | yes | yes | modelled |
| `deque_dealloc` | 1546-1566 | `Deque.dequeDealloc` (+ `DequeDeallocHooks`) | `DequeDeallocOrder` | yes | yes | yes | yes | modelled |
| `dequeiter_len` | 2046-2051 | - | - | - | - | - | - | excluded `trivial:` |

The three rows are settled: 2 modelled with 3 proven registry entries (the two richcompare entries
updated, `sequences-deque-dealloc` new), 1 excluded `trivial:` (returns one field, no branch, like
`deque_len`). `dequeiter_len` is removed from the `pyFns` of `sequences-deque-iter-walk` and
`sequences-deque-iter-new`; the `__length_hint__` properties there remain auxiliary invariants of
`iterNext`/`dequeiter_new`.

## What each mirror covers

- `deque_richcompare`: the body now starts with the `PyObject_TypeCheck` guard (:1670-1674):
  `richcompareRe vDeque wDeque ...` returns `.notImpl` when either flag is false, before reading
  either operand. With both true it mirrors the identity/size shortcuts (:1676-1690), both iterators
  made before any callback (:1693-1698), the loop (:1699-1722: `it1` next/error :1700-1702, `it2`
  next :1703, `x == NULL || y == NULL` break :1704-1705, `Py_EQ` :1706, `b == 0` → `rich`
  :1707-1712, `b < 0` :1715-1716, `PyErr_Occurred` :1721-1722) and the end switch (:1723-1730).
  Every callback is world-threaded and may raise or mutate either deque; `richLoopRe`'s fuel
  `len(v) + 1` is enough (proved). `DequeCompareRe` covers the non-deque `NotImplemented`, all
  shortcuts, raising `==`, false `==` → `rich`, mutation-counter detection (forward
  `RuntimeError('deque mutated during iteration')` at :1973-1978) and the end switch;
  `DequeCompareSeq` covers the pure lexicographic comparison. Citations corrected to the 3.15.2
  line numbers.
- `deque_dealloc`: `FT_CLEAR_WEAKREFS(self, deque->weakreflist)` (:1553) is modelled explicitly, not
  excluded: `DequeDeallocHooks` has `clearWeakrefs` (`PyObject_ClearWeakRefs`,
  `Include/internal/pycore_weakref.h:32-52`, `Objects/weakrefobject.c:1016-1117`) and `dropItems`
  (`deque_clear` at :1555, whose decrefs can run `__del__`, the finalization scope limit as in
  `set-dealloc-order`). `DequeDeallocOrder` states for every world and hooks: with weak references
  callbacks run first in the world as it is and items are released afterwards in the world the
  callbacks left; without weak references no callback runs; without a leftblock nothing is released.
  Block frees, `tp_free` and `Py_DECREF(tp)` have no visible effect.
- `dequeiter_len`: excluded `trivial:` per the review note: `FT_ATOMIC_LOAD_SSIZE(it->counter)`
  (:2046-2051), one field with no branch; nothing to prove (same as `deque_len`).

## Scope limits stated in the code

`deque_richcompare` is the deques' own iterators (a subclass overriding `__iter__` is out of
scope, as before). The weakref callback list order and `unraisablehook` reporting are inside the
`clearWeakrefs` hook, not modelled separately; the property is the ordering/explicit-effect law.
`deque_dealloc`'s item `__del__` is a hook (finalization scope limit).

## Evidence

- `lake build`: Build completed successfully (4724 jobs).
- `lake env lean Audit.lean`: 6082 properties: 5273 proven, 711 refuted, 98 open, 0 failing.
- `difftest/collections_rows_diff.py` (new focused driver over the `sequences` handler):
  `ONLY=deque_dealloc` 50000/50000 agree seed 1; `ONLY=deque` (richcompare including new
  `cmp_other` non-deque operands, iterators/length hints) 50000/50000 agree seed 1 on CPython
  3.15.2.
- `python3 scripts/check_coverage.py`: exit 0.
- `coverage/registry.tsv` regenerated from `Report.lean`: +1 entry (`sequences-deque-dealloc`), and
  `dequeiter_len` dropped from two existing entries' `pyFns`.

## Notes

No Tharkun source changes: this is formalization coverage only.
