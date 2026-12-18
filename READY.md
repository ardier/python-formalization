# Objects/listobject.c: round 4 (TM-0666)

Branch `tharkun/contrib-listobject` from upstream main `aeb5f5a2` (head `425f9a22`).
Settles all 5 todo rows of `Objects/listobject.c`: 4 modelled, 1 excluded.

## Rows settled

| row | lines | status / entries |
|---|---|---|
| `list_get_item_ref` (free-threaded) | 375-399 | excluded `platform:` compiled only under `Py_GIL_DISABLED`; the model is of the default build (as `list_item_impl`, `list_allocate_array`) |
| `_PyList_BinarySlice` | 741-762 | modelled `bytesobj-list-binary-slice`: `sliceConv`/`listBinarySliceIdx` mirror `_PyEval_SliceIndex` on arbitrary index objects (start then stop, `__index__` may raise or mutate the list, size read after both, `PySlice_AdjustIndices(len, &istart, &istop, 1)`, `list_slice_lock_held`), plus the int/None twin agreement; `ListBinarySliceIdx` proved, difftest `binsliceidx` added to `bytesobj_diff.py`/`Diff.lean` |
| `merge_force_collapse` | 2751-2764 | modelled `listsort-merge-force-collapse`: `ForceCollapseSpec` (stack reduced to at most one run, C's first merge choice `:2757-2760`, mergeAtArr keeps a permutation) |
| `unsafe_float_compare` | 2885-2896 | modelled `listsort-unsafe-float-compare`: `unsafeFloatCompare` = `F64.lt`; `UnsafeFloatCompareSpec` (equals `float_richcompare`'s `ieeeRel .lt` for every float pair, NaNs false, infinities/zeros/finite) |
| `list_ass_subscript` | 3919-3934 | modelled via the existing `list_ass_subscript_lock_held` entries (arms, slice errors/iter/del, slice assign): the default-build wrapper calls `list_ass_subscript_lock_held`; the free-threaded branch is platform-excluded |

## Evidence

- `lake build`: Build completed successfully (4726 jobs).
- `lake env lean Audit.lean`: 6083 properties: 5274 proven, 711 refuted, 98 open, 0 failing.
- `python3 scripts/check_coverage.py`: exit 0.
- `difftest/bytesobj_diff.py --family seq --cases 50000 --seed 1`: 50000/50000 agree on CPython 3.15.2.
- `difftest/listsort_diff.py --cases 50000 --seed 1`: 50000/50000 agree on CPython 3.15.2.

## Round 5 mirror-review fix (claude-r5)

`merge_force_collapse` was NOT FAITHFUL because `forceCollapse` took a total merge function and
had no error return. Added `forceCollapseC` in `ListSort/Rows.lean` with the merge function
returning `(state, ok)` (ok = false is `merge_at < 0`), the C stack update before the merge
(:2641-2647), early failure return leaving the reduced stack (C `return -1`, :2760-2761), and
success/failure stack-length clauses (`min n 1` on success; `1 <= length < n` on failure, with the
immediate failure length n-1 > 1 for three or more runs); the permutation clause uses the fallible
`mergeAtArrF` on success and failure alike. Entry `listsort-merge-force-collapse` updated.

Evidence: lake build 4726 jobs; Audit 6083 properties: 5274 proven, 711 refuted, 98 open, 0
failing; check_coverage rc 0; `difftest/listsort_diff.py --cases 50000 --seed 1` 50000/50000 agree
on CPython 3.15.2.
