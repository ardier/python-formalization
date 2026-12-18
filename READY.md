# Objects/enumobject.c: round 5 (TM-0666)

Branch `tharkun/contrib-enumobject` from upstream main `aeb5f5a2`.
Settles all 12 todo rows of `Objects/enumobject.c`: 8 modelled, 4 excluded.
New file `lean/PyLean/Bytecode/EnumRows.lean` (models + proofs), difftest handler
`lean/PyLean/Bytecode/EnumDiff.lean`, script `difftest/enumobject_rows_diff.py`.
The two previously open properties `bytecode-enum-reduce` and
`bytecode-reversed-setstate` are now proved too.

## Rows settled

| row | lines | status / entries |
|---|---|---|
| `check_keyword` | 90-100 | modelled `enumobject-check-keyword` (`CheckKeywordSpec`): unicode text compared with `_PyUnicode_EqualToASCIIString`; on mismatch `%S` calls `PyObject_Str(kw)` (a str subclass's `__str__` may raise or return another string), producing its error or `TypeError("'<str>' is an invalid keyword argument for enumerate()")`; equal names never call `__str__` |
| `enum_dealloc` | 156-164 | excluded `no-behaviour:` GC untrack + drops en_sit/en_result/en_longindex + free |
| `enum_traverse` | 167-174 | excluded `no-behaviour:` GC traversal only (policy) |
| `enum_reduce` | 275-289 | modelled `enumobject-enum-reduce` (`EnumReduceTupleSpec`): `(type, (sit, longindex))` when `en_longindex` set else `(type, (sit, en_index))`; existing `bytecode-enum-reduce` pickling round-trip proved (`enumReduce_proven`) via the invariant `longindex.isSome -> index = PY_SSIZE_T_MAX` |
| `reversed_new_impl` | 366-407 | modelled `enumobject-reversed-new` (`ReversedNewSpec`): `__reversed__` lookup (descriptor may raise; `None` -> TypeError), call with no args and return result, else `PySequence_Check` TypeError, `PySequence_Size` error, fresh `reversedobject` of the requested type with `index = n-1` and `seq = seq` |
| `reversed_vectorcall` | 410-423 | modelled `enumobject-reversed-vectorcall` (`ReversedVectorcallSpec`): non-empty kwnames TypeError first (empty tuple passes), `reversed expected 1 argument, got N` for 0 or >1 positional, then `reversed_new_impl` |
| `reversed_dealloc` | 426-432 | excluded `no-behaviour:` GC untrack + drops seq + free |
| `reversed_traverse` | 435-440 | excluded `no-behaviour:` GC traversal only (policy) |
| `reversed_next` | 443-464 | modelled `enumobject-reversed-next` (`ReversedNextSpec`): `PySequence_GetItem(seq, index)` on success stores `index-1`; IndexError/StopIteration (subclasses via `stops`) cleared; other exception kept; every failure sets `index=-1`, `Py_CLEAR(seq)`; `index<0` exhausts; released state is `null_error` SystemError |
| `reversed_len` | 467-481 | modelled `enumobject-reversed-len` (`ReversedLenSpec`): `index == -1` returns 0 without reading seq; else `PySequence_Size` (error propagates) and `min(seqsize, index+1)` in `[0, seqsize]` for `index >= -1` |
| `reversed_reduce` | 486-496 | modelled `enumobject-reversed-reduce` (`ReversedReduceSpec`): live `(type, (seq,), index)` 3-tuple; `index == -1` gives `(type, ((),))` 2-tuple whose args is a 1-tuple holding `()`; NULL object in live state is `Py_BuildValue` SystemError |
| `reversed_setstate` | 499-520 | modelled `enumobject-reversed-setstate` (`ReversedSetstateSpec`): `PyLong_AsSsize_t` always runs first (int/bool/int subclasses only, no `__index__`; TypeError `an integer is required`; OverflowError outside ssize); exhausted index -1 left unchanged; else `PySequence_Size` error propagates and index clamped to `[-1, n-1]`; existing `bytecode-reversed-setstate` clamp property proved (`revSetstate_proven`) |

## Scope limits stated in the code

- `check_keyword` assumes `kwnames` entries are unicode objects (`_PyUnicode_CHECK` is a
  debug assert; the Python calling protocol supplies str keys); non-str entries are out of scope.
- Allocation failures (`tp_alloc` NULL / MemoryError) are out of scope, as elsewhere.
- `reversed_next`/`reversed_len`/`reversed_setstate` call `PySequence_GetItem`/`PySequence_Size`
  through hooks that may raise and thread interpreter state; `stops` is
  `PyErr_ExceptionMatches(IndexError) || PyErr_ExceptionMatches(StopIteration)`, including
  subclasses (`MyIndexError` in the difftest).
- `reversed_next` on a released state (`index >= 0`, `seq == NULL`) is not reachable from the C
  bodies; the model states `null_error`'s SystemError as the release build would report.

## Evidence

- `lake build`: Build completed successfully (4728 jobs).
- `lake env lean Audit.lean`: 6089 properties: 5282 proven, 711 refuted, 96 open, 0 failing.
- `python3 scripts/check_coverage.py`: exit 0.
- `difftest/enumobject_rows_diff.py` (focused `ONLY`): all 8 families 50000/50000 agree on
  CPython 3.15.2 seed 1: `enum_check`, `enum_reduce`, `rev_new`, `rev_vectorcall`, `rev_next`,
  `rev_len`, `rev_reduce`, `rev_setstate`.
- `coverage/registry.tsv` regenerated: +8 entries, 2 open entries proved.
