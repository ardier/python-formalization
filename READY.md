# Modules/_functoolsmodule.c: round 1 (TM-0666)

Branch `tharkun/contrib-functoolsmodule` from upstream main `aeb5f5a2` (head `87a412f8`).
Settles all 18 todo rows of `Modules/_functoolsmodule.c`: 17 modelled rows (14 new proven
registry entries, plus the existing `corelibs-functools-placeholder-repr-eval` and
`corelibs-functools-placeholder-pickle` entries extended to the C constants), and
`keyobject_text_signature` excluded `trivial:` (constant `"(obj)"`, no branch).
New file `lean/PyLean/CoreLibs/Functools/Rows.lean`; difftest handlers in
`lean/PyLean/CoreLibs/Functools/Diff.lean`; focused difftest
`difftest/functools_rows_diff.py`; registry regenerated.

## Rows settled

| row | lines | mirror / property |
|---|---|---|
| `placeholder_repr` | 63-66 | existing `Descr.placeholderRepr` + `PlaceholderReprEval` (both twins) |
| `placeholder_reduce` | 69-72 | existing `Descr.placeholderReduce` + `PlaceholderPickle` (both twins) |
| `partial_new` | 161-322 | `partialNewC35` + `PartialNewC35Body` (exact index loop, signed phcount, OOB read `oobNewArgs`, fallible keyword merge hook) |
| `partial_dealloc` | 348-357 | `partialDealloc` + `PartialDeallocOrder` (weakref callbacks before field release) |
| `partial_setvectorcall` | 575-587 | `partialSetVectorcall` + `dispatchVSlot` + `PartialSetvectorcallBody` |
| `partial_call` | 592-675 | `partialCallC35` + `PartialCallC35Body` (phcount read before merge; re-entrant merge may replace fn/args/phcount; OOB `oobRead`) |
| `keyobject_text_signature` | 949-952 | excluded `trivial:` (constant string, no branch) |
| `keyobject_call` | 986-1004 | `parseKeyArgsC` + `keyobjectCallC` + `KeyobjectCallBody` (C parser messages, new key copies cmp, chaining) |
| `_functools_cmp_to_key_impl` | 1050-1064 | `cmpToKeyC` + `CmpToKeyFactoryBody` (obj none, AttributeError object, callable factory) |
| `_functools_reduce_impl` | 1088-1155 | `reduceC35` + `ReduceC35Body` (iter TypeError replacement, explicit initial/sentinel value, args tuple recycle ids, left fold for pure f) |
| `lru_cache_new` | 1620-1692 | `lruCacheNewC` + `LruCacheNewBody` (typed truth test first, callable, maxsize None/index/other, OverflowError name) |
| `lru_cache_unlink_list` | 1695-1704 | `lruUnlinkList` on `CRing` + `LruUnlinkListBody` |
| `lru_cache_dealloc` | 1731-1742 | `lruCacheDealloc` + `LruCacheDeallocOrder` (weakref callbacks before refs) |
| `lru_cache_call` | 1745-1751 | `lruCacheCallC` + `LruCacheCallBody` (mode dispatch to bounded/infinite/uncached) |
| `cache_info` | 1770-1786 | `infoCFull` + `LruCacheInfoBody` (maxsize -1 -> None; constructor exception) |
| `lru_cache_reduce` | 1815-1818 | `lruReduceAttr`/`lruReduceAttrs` + `LruReduceBody` |
| `lru_cache_copy` / `lru_cache_deepcopy` | 1821-1830 | `lruCopy` + `LruCopyBody` (identity) |

## Scope limits stated in the code

- Allocation failures (`PyTuple_New`, `PyDict_Copy`, `PyObject_GC_New`, `PyLong`/`PyTuple_New`
  in C bodies) are out of scope as elsewhere; the keyword merge in `partial_new`/`partial_call`
  is a fallible hook (models `PyDict_Merge` and any re-entrant code), and unchecked reads past
  argument tuples are the model errors `oobRead`/`oobNewArgs`.
- `partial_new`/`partial_call`/`reduce` models are whole-body over all states including stale
  `__setstate__` phcounts; the existing `PartialCallTwins`/`PartialNewTwins` theorems over
  well-formed partials remain in place.
- `lru_cache_unlink_list` is stated on the C ring cells (`CRing`), and `lru_cache_call` on the
  wrapper kind chosen by `lru_cache_new`; `cache_info` calls the constructor hook.
- `lru_cache_reduce` takes the attribute lookup as a hook; `lruReduceAttrs` states the value /
  AttributeError for an attribute list.

## Evidence

- `lake build`: Build completed successfully (4726 jobs).
- `lake env lean Audit.lean`: 6095 properties: 5286 proven, 711 refuted, 98 open, 0 failing.
- `difftest/functools_rows_diff.py` (focused handler in `CoreLibs/Functools/Diff.lean`):
  each of 12 families 50000/50000 agree on CPython 3.15.2 seed 1:
  `placeholder`, `partial_new`, `partial_call`, `partial_setvectorcall`, `keyobject_call`,
  `cmp_to_key`, `reduce`, `lru_new`, `cache_info`, `lru_call`, `lru_reduce_copy`,
  `lru_dealloc`.
- `python3 scripts/check_coverage.py`: exit 0.
- `coverage/registry.tsv` regenerated: +14 entries.

## Notes

No Tharkun source changes: formalization coverage only. Tharkun models `functools.reduce`
and `lru_cache`; the new `ReduceC35Body` and `LruCache*` properties are available as receipts.

## Round 4 mirror-review fixes (commit f07e7613)

The independent DeepSeek review flagged 5 of the 17 modelled rows HOLLOW; all 5 are fixed on
`tharkun/contrib-functoolsmodule` (head `f07e7613`):

- `partial_setvectorcall`: `fnVectorcall` models `PyVectorcall_Function(pto->fn)` structurally
  (base callables by their slot, bound methods non-NULL, not-callable/partial cases);
  `partialSetVectorcall vcBase func` tests `func` and `PartialSetvectorcallBody` links the slot
  to dispatch and proves the well-formed-partial agreement (`partialVectorcall_spec`).
- `partial_new`: `partialNewC35` takes `Option (Fn α)` and raises `TypeError("type 'partial'
  takes at least one argument")` for an empty args tuple (:168-172); `PObjC` carries the
  `tp_alloc` type `override` (:226), `placeholder` (:231) and `vectorcall` (:320); citations
  fixed (:280-283, :295-313).
- `lru_cache_call`: `LruSelfC` carries the wrapper field `lru_cache_new` stores; `lruCacheCallC`
  calls that wrapper on self; `LruCacheCallBody` quantifies over `lru_cache_newC` results and
  states each mode's wrapper result/state/misses.
- `_functools_reduce_impl`: `reduceC35` now interleaves a fallible `RawNext`/`pyIterNext` pull
  (StopIteration cleared to end, other errors propagate) with the callback over a state `σ` that
  the callback mutates (next pull sees it); `TupleMeta`/`tupleRecycle` model `_PyTuple_Recycle`
  (hash cache reset, GC re-tracking) and `ReduceC35Body` states the interleaving, recycle and
  unique-flag/id behaviour; GetIter citation :1097-1103.
- `lru_cache_reduce`: `LruReduceBody` covers every attribute list, present or absent, including
  the exact `AttributeError("'functools._lru_cache_wrapper' object has no attribute
  '__qualname__'")` for the missing lookup (:1817).

Evidence: `lake build` 4726 jobs OK; Audit 6095 properties: 5286 proven, 711 refuted, 98 open,
0 failing; `check_coverage.py` rc 0; focused difftest each of the 5 families 50000/50000 agree
on CPython 3.15.2 seed 1.

## Round 5 mirror-review fixes (claude-r5)

Five NOT FAITHFUL rows fixed on `tharkun/contrib-functoolsmodule`:

- `partial_setvectorcall`: `fnVectorcall` now mirrors `PyVectorcall_Function`
  (`Include/internal/pycore_call.h:91-106`): `.fails e vc` carries its HAVE_VECTORCALL answer,
  `.pobj (some _)` (a partial subclass overriding `__call__`, `Objects/typeobject.c:9005-9009`,
  `:12129-12133`) has no vectorcall function, `.pobj none` recurses on its fn, bound methods true;
  property pins `.fails`/`.pobj some`/`.pobj none` cases; difftest adds a raising callable.
- `partial_new`: citations fixed (`:280-283` stores `new_args`, `:284-293` concatenates,
  `:295-314` keyword merge); inherits the `fnVectorcall` fix at `:320`.
- `_functools_reduce_impl`: `isStopIterationExc` clears `.stopIteration` and `.named` subclasses
  (`MyStopIteration`), `IterInit.error` no longer has a caller Bool and uses `isTypeErrorExc`
  (`TypeError` or subclass); `ReduceC35Body` now also states the general pure left fold for lists
  of any length (result, exact trace, recycled) and the one-item no-initial case (no call).
- `lru_cache_call`: `lruSelfOf` builds the wrapper from `lru_cache_new`'s stores (`wrapper`,
  `maxsize`, one `func` and faults for every mode); `lruCacheNewC_mode_maxsize` uses the
  `lruCacheNewC` hypothesis to tie mode to stored maxsize; hit/miss behaviour stated for a pure
  function on an empty cache (bounded/infinite: misses 1 then hits 1, cache 1; uncached: misses
  1 then 2).
- `lru_cache_reduce`: `lruReduceAttr` is now `pyGetAttrString` (`TypeObj/Wrappers.lean:16`) over
  `pyGetAttr` (`TypeObj/Attr.lean:786`) in a concrete `functools._lru_cache_wrapper` world
  (`lruWrapperWorld`, generic `tp_getattro`, instance dict); `LruReduceBody` states the present
  value and the absent `AttributeError("'functools._lru_cache_wrapper' object has no attribute
  '__qualname__'")` for that function itself.

Evidence: lake build 4726 jobs; Audit 6095 properties: 5286 proven, 711 refuted, 98 open, 0
failing; check_coverage rc 0; focused difftest 50000/50000 each for partial_setvectorcall,
partial_new, reduce, lru_call, lru_reduce_copy on CPython 3.15.2 seed 1.
