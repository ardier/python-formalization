import PyLean.Registry
import PyLean.Bltin.Diff
import PyLean.Bltin.Ord

/-!
`Python/bltinmodule.c`, CPython 3.15.2: the builtin functions.
* `Ord`: `ord`, `chr`, over `LongObj` (`PyLong_AsLongAndOverflow`, `PyLong_FromLong`) and
  `UnicodeObj` (`unicode_char`).
-/

namespace PyLean.Bltin

open PyLean.Registry

def entries : List Entry := [
  { id := "bltin-ord-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_ord"]
    statement := "ord of a one-character str is its code point (a surrogate included), of a one-byte bytes or bytearray its unsigned value, the same for both; any other length raises TypeError with that length and any other type raises TypeError naming it."
    source := "docstring, Python/bltinmodule.c:2221-2227"
    status := .proven, prop := ``OrdValue, thm := some ``ordValue_proven },
  { id := "bltin-chr-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_chr"]
    statement := "chr(i) is the one-character string with code point i for 0 <= i <= 0x10ffff and raises ValueError for every other int, including those beyond C int and C long; for a non-int the same holds of its __index__ value, and an exception from __index__ propagates unchanged."
    source := "docstring, Python/bltinmodule.c:785"
    status := .proven, prop := ``ChrValue, thm := some ``chrValue_proven },
  { id := "bltin-ord-chr-inverse", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_ord", "builtin_chr"]
    statement := "ord(chr(i)) == i for every 0 <= i <= 0x10ffff, and chr(ord(c)) == c for every one-character str c."
    source := "docstrings, Python/bltinmodule.c:785 and :2221-2224"
    status := .proven, prop := ``OrdChrInverse, thm := some ``ordChrInverse_proven }
]

end PyLean.Bltin
