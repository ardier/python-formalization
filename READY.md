# Objects/rangeobject.c: round 5 (TM-0666)

Branch `tharkun/contrib-rangeobject` from upstream main `aeb5f5a2`.
Settles all 5 todo rows of `Objects/rangeobject.c`: 2 modelled, 3 excluded.

## Rows settled

| row | lines | status / entries |
|---|---|---|
| `range_dealloc` | 185-193 | excluded `no-behaviour:` deallocation only drops references to start/stop/step/length and returns the object to the range freelist; range has no weakrefs and its fields are owned exact ints |
| `range_item` | 406-416 | modelled `rangeslice-item` (`RangeItemSpec`): `PyLong_FromSsize_t(i)` then `compute_range_item`; for every well-formed range and `Py_ssize_t i`, the value `computeItem` at `i` (or `L+i`) inside `-L <= i < L` and `IndexError('range object index out of range')` otherwise; `rangeItemSpec_proven` + `rangeItem_example` |
| `range_repr` | 699-717 | modelled `rangeslice-repr` (`RangeReprSpec`): `PyNumber_AsSsize_t(step, NULL)` clamps without error, `range(start, stop)` iff step == 1, else `range(start, stop, step)`, decimal int repr, first field over the default 4300-digit limit raises `ValueError` with CPython's message; `rangeReprSpec_proven` + `rangeRepr_example` |
| `rangeiter_dealloc` | 943-946 | excluded `no-behaviour:` returns the iterator to the range_iters freelist; drops no owned references |
| `longrangeiter_dealloc` | 1152-1159 | excluded `no-behaviour:` deallocation only drops start/step/len references and frees the object |

## Scope limits stated in the code

- `PyLong_FromSsize_t` allocation failure (MemoryError) is out of scope; `sq_item` takes a
  `Py_ssize_t`, so `RangeItemSpec` is stated for `ssizeMin <= i <= ssizeMax`.
- `range_repr` assumes the default 4300-digit int/str limit (`sys.set_int_max_str_digits`
  is interpreter state); `PyUnicode_FromFormat`'s `%R` evaluates left to right and stops at
  the first failure, so start is reported before stop before step.
- The difftest reaches `range_item` through `PySequence_GetItem`: for `i >= 0` it calls
  `sq_item` with `i`; for `i < 0` it adds `len(r)` first, so the generated `Py_ssize_t`
  argument `j` is passed as `j` when non-negative and as `j - L` (small lengths) otherwise.
  `repr` cases carry ints around the 4300-digit limit as `[sign, k, d] = sign*10**k + d`.

## Evidence

- `lake build`: Build completed successfully (4726 jobs).
- `lake env lean Audit.lean`: 6083 properties: 5274 proven, 711 refuted, 98 open, 0 failing.
- `python3 scripts/check_coverage.py`: exit 0.
- `difftest/rangeslice_diff.py` (focused `ONLY`): `item` 50000/50000 and `repr` 50000/50000
  agree on CPython 3.15.2 seed 1.
- `coverage/registry.tsv` regenerated: +2 entries (`rangeslice-item`, `rangeslice-repr`).
