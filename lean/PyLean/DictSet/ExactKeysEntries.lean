import PyLean.Registry
import PyLean.DictSet.ExactKeysProps

namespace PyLean.DictSet.ExactKeys
open PyLean.Registry

def entries : List Entry := [
  { id := "dict-exact-key-honesty", pyFile := "Objects/object.c"
    pyFns := ["PyObject_Hash", "PyObject_RichCompareBool", "long_richcompare", "PyUnicode_RichCompare"]
    statement := "For every pair of exact integer or string keys and every hash seed, comparison is pure content equality and equal keys have equal hashes."
    source := "data model, object.__hash__"
    status := .proven, prop := ``ExactHonest, thm := some ``exactHonest_proven },
  { id := "dict-exact-key-hash-slots", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_hash", "long_hash", "Py_HashBuffer", "siphash13"]
    statement := "The integer slot gives the signed residue, empty strings hash to zero, no string hash returns the sentinel and every one-byte string hashes as its Latin-1 bytes."
    source := "numeric hashing, pyhash.c:149-197 and unicodeobject.c:11730-11746"
    status := .proven, prop := ``HashSlots, thm := some ``hashSlots_proven }]
end PyLean.DictSet.ExactKeys
