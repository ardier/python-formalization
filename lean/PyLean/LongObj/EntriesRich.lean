import PyLean.Registry
import PyLean.LongObj.Compare

namespace PyLean.LongObj
open PyLean.Registry

def entriesRich : List Entry := [
  { id := "longobj-compare", pyFile := "Objects/longobject.c", pyFns := ["long_compare"]
    statement := "long_compare(a, b) is negative exactly when a < b, zero exactly when a == b and positive exactly when a > b, for all ints of every size, on the compact path and on the digit path."
    source := "comment at longobject.c:3600-3602", status := .proven
    prop := ``LongCompareExact, thm := some ``longCompareExact_proven },
  { id := "longobj-richcompare", pyFile := "Objects/longobject.c", pyFns := ["long_richcompare", "long_compare"]
    statement := "For two ints, each of <, <=, ==, !=, >, >= gives the comparison of the values (through the identity shortcut or long_compare); a non-int operand on either side gives NotImplemented."
    source := "stdtypes: comparisons; CHECK_BINOP at longobject.c:1843-1847", status := .proven
    prop := ``LongRichcompareExact, thm := some ``longRichcompareExact_proven
    notes := "Smoke-tested through int.__lt__ ... int.__ge__ on 3.15.2, with bool and int subclasses, float and str operands, and the same object on both sides." }
]
end PyLean.LongObj
