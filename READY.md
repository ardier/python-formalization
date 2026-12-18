# Objects/floatobject.c: round 4 (TM-0666)

Branch `tharkun/contrib-floatobject` from upstream main `aeb5f5a2` (head `1fdb6e97`).
Settles all 6 todo rows of `Objects/floatobject.c`: all modelled.

## Rows settled

| row | lines | entries / properties |
|---|---|---|
| `float_from_string_inner` | 140-177 | `float-from-string-infnan`, `float-blank-string`, `float-from-string-inner-body` (`FloatFromStringInnerBody`: leading-space skip, empty ValueError, conversion by the model `PyOS_string_to_double`/`_Py_dg_strtod`/inf-nan, `end != last` ValueError) |
| `PyFloat_FromString` | 180-227 | `float-from-string-dispatch`, `float-from-string-infnan`, `float-blank-string`, `float-from-string-body` (`FromStringBody`: str transform / bytes / buffers and `_Py_string_to_number_with_underscores` with the inner, underscores and errors) |
| `float_repr` | 339-354 | `float-repr-special`, `float-repr-body` (`FloatReprBody`: `PyOS_double_to_string(x,'r',0,ADD_DOT_0)` rendered, for every double) |
| `double_round` | 906-956 | `float-round-extremes`, `float-double-round-body` (`DoubleRoundBody`: `_Py_dg_dtoa(x,3,ndigits)` formatting, `_Py_dg_strtod` parse, ERANGE >= 1 OverflowError, else the double; the `_PY_SHORT_FLOAT_REPR == 1` version) |
| `float___round___impl` | 1024-1066 | `float-round-object`, `float-round-extremes`, `float-round-body` (`FloatRoundBody`: non-finite unchanged, >323 x, <-308 0.0*x, else `double_round`) |
| `float___format___impl` | 1725-1741 | `unicodeobj-format-float-impl`: one-call wrapper of `_PyFloat_FormatAdvancedWriter`, credited to `FloatEntryDoc` (UnicodeObj) |

The deep numerical-correctness entries `strtod-correctly-rounded`, `dtoa-fixed-correct`,
`dtoa-shortest-roundtrip`, `float-repr-roundtrip`, `float-round-half-even` stay open on their own
rows; the new body properties pin each row's finite branch to the exact C mirror, so a version
raising for every numeral or returning a constant repr no longer satisfies the row.

## Evidence

- `lake build`: Build completed successfully (4726 jobs).
- `lake env lean Audit.lean`: 6087 properties: 5278 proven, 711 refuted, 98 open, 0 failing.
- `python3 scripts/check_coverage.py`: exit 0.
- `difftest/float_rows_diff.py --cases 50000 --seed 1`: 50000/50000 agree on CPython 3.15.2
  (`repr`, `parse`, `f_round`, `f_round0`).

## Round 5 mirror-review fix (claude-r5)

`float___format___impl` was NOT FAITHFUL because no Lean function modelled its body and
`FloatEntryDoc` covered only grammar specs. Added in `UnicodeObj/FormatEntryDoc.lean`:
`floatFormatImpl` mirrors the body (writer init; `_PyFloat_FormatAdvancedWriter` over the whole
spec; `ret == -1` dealloc + NULL propagating the callee's exception; `_PyUnicodeWriter_Finish`
returning the string), and `FloatFormatImplSpec` states for every spec string that the wrapper
returns exactly `formatFloatAdvancedObj`'s result, gives `FloatEntryDoc` on grammar specs, and
pins specs outside the grammar (`'1.2.3'` -> `ValueError("Invalid format specifier '1.2.3' for
object of type 'float'")`, `'d'` -> `ValueError("Unknown format code 'd' for object of type
'float'")`). Registry entry `unicodeobj-format-float-impl` now uses this property/theorem.

Evidence: lake build 4726 jobs; Audit 6087 properties: 5278 proven, 711 refuted, 98 open, 0
failing; check_coverage rc 0; `difftest/float_rows_diff.py --cases 50000 --seed 1` 50000/50000
agree on CPython 3.15.2.
