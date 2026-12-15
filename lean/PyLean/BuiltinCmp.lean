import PyLean.Registry
import PyLean.BuiltinCmp.Props

namespace PyLean.BuiltinCmp
open PyLean.Registry

def entries : List Entry := [
  { id := "builtincmp-extrema", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_min", "builtin_max", "min_max", "PyObject_RichCompareBool", "long_richcompare", "long_compare"]
    statement := "For exact integers max(x,y) selects the larger value. With an exact list, min and max select an extremal member or report the empty iterable error."
    source := "bltinmodule.c:2170-2195, no key or default"
    status := .proven, prop := ``Extrema, thm := some ``extrema_proven },
  { id := "builtincmp-membership", pyFile := "Objects/listobject.c"
    pyFns := ["list_contains", "PyObject_RichCompareBool"]
    statement := "For a fixed list with total value equality, every consistent identity shortcut produces exactly membership, including on an empty list."
    source := "listobject.c:677-693 and object.c:1122-1148"
    status := .proven, prop := ``Membership, thm := some ``membership_proven },
  { id := "builtincmp-text", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Contains", "findchar"]
    statement := "On ready exact strings of representable length, successful storage conversion, membership iff an occurrence exists anywhere, equivalently find is nonnegative."
    source := "unicodeobject.c:11298-11354"
    status := .proven, prop := ``TextMembership, thm := some ``textMembership_proven }]
end PyLean.BuiltinCmp
