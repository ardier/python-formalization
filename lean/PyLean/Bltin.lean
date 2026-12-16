import PyLean.Registry
import PyLean.Bltin.Diff
import PyLean.Bltin.Ord
import PyLean.Bltin.Obj
import PyLean.Bltin.MinMaxProps
import PyLean.Bltin.Rows

/-!
`Python/bltinmodule.c`, CPython 3.15.2: the builtin functions.
* `Ord`: `ord`, `chr`, over `LongObj` (`PyLong_AsLongAndOverflow`, `PyLong_FromLong`) and
  `UnicodeObj` (`unicode_char`).
* `Obj`: `abs`, `len`, over the object model of `TypeObj` (`PyNumber_Absolute`, `PyObject_Size`).
* `MinMax`, `MinMaxProps`: `min`, `max` and `min_max`, over `TypeObj`.
* `Rows/`: one file per further row, collected by `Rows.lean`.
-/

namespace PyLean.Bltin

open PyLean.Registry

def entries : List Entry := Rows.entries ++ [
  { id := "bltin-ord-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_ord"]
    statement := "ord of a one-character str is its code point (a surrogate included), of a one-byte bytes or bytearray its unsigned value, the same for both; any other length raises TypeError with that length and any other type raises TypeError naming it."
    source := "docstring, Python/bltinmodule.c:2223-2229"
    status := .proven, prop := ``OrdValue, thm := some ``ordValue_proven },
  { id := "bltin-chr-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_chr"]
    statement := "chr(i) is the one-character string with code point i for 0 <= i <= 0x10ffff and raises ValueError for every other int, including those beyond C int and C long; for a non-int the same holds of its __index__ value, and an exception from __index__ propagates unchanged."
    source := "docstring, Python/bltinmodule.c:786"
    status := .proven, prop := ``ChrValue, thm := some ``chrValue_proven },
  { id := "bltin-ord-chr-inverse", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_ord", "builtin_chr"]
    statement := "ord(chr(i)) == i for every 0 <= i <= 0x10ffff, and chr(ord(c)) == c for every one-character str c."
    source := "docstrings, Python/bltinmodule.c:786 and :2223-2226"
    status := .proven, prop := ``OrdChrInverse, thm := some ``ordChrInverse_proven },
  { id := "bltin-abs-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs"]
    statement := "abs of an int (bool, int subclass without __abs__) is the exact absolute value; of a float the float with its sign bit cleared and exponent and fraction kept; of an object with __abs__ whatever __abs__ returns; any type without nb_absolute raises TypeError naming it."
    source := "Doc/library/functions.rst (abs); docstring, Python/bltinmodule.c:364"
    status := .proven, prop := ``AbsValue, thm := some ``absValue_proven },
  { id := "bltin-len-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_len"]
    statement := "len of a str, tuple, list or dict is its number of items; for __len__ returning an int n: n when 0 <= n <= sys.maxsize, ValueError when n < 0, OverflowError when n > sys.maxsize; TypeError for a result without __index__; an exception from __len__ propagates; TypeError for a type with no length."
    source := "Doc/library/functions.rst (len, CPython implementation detail); Doc/reference/datamodel.rst (__len__)"
    status := .proven, prop := ``LenValue, thm := some ``lenValue_proven },
  { id := "bltin-minmax-first-extreme", pyFile := "Python/bltinmodule.c"
    pyFns := ["min_max", "builtin_min", "builtin_max"]
    statement := "With two or more positional arguments (and optionally key=), if the keys' comparison (< for min, > for max) is a strict weak order without side effects and the key function has none, min/max return the first extreme argument: no argument's key is beyond its key and every earlier argument's key is strictly before it."
    source := "Doc/library/functions.rst (max, min: 'If multiple items are maximal, the function returns the first one encountered'); docstrings, Python/bltinmodule.c:2170-2177, :2187-2194"
    status := .proven, prop := ``MinMaxFirstExtreme, thm := some ``minMaxFirstExtreme_proven },
  { id := "bltin-minmax-edges", pyFile := "Python/bltinmodule.c"
    pyFns := ["min_max", "builtin_min", "builtin_max"]
    statement := "min()/max() with no argument raise TypeError; default= with two or more positional arguments raises TypeError; an iterable that is empty gives default if given, else ValueError; an exception from iter() propagates unchanged."
    source := "docstrings, Python/bltinmodule.c:2170-2177 ('The default keyword-only argument specifies an object to return if the provided iterable is empty')"
    status := .proven, prop := ``MinMaxEdges, thm := some ``minMaxEdges_proven }
]

end PyLean.Bltin
