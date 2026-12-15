import PyLean.Ordinal.Props

namespace PyLean.Ordinal
open PyLean.Registry

def entries : List Entry := [
  { id := "ordinal-chr", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_chr", "PyLong_AsLongAndOverflow", "PyUnicode_FromOrdinal", "unicode_char"]
    statement := "The index exception propagates, otherwise every Unicode code point gives exactly that singleton and every other integer raises ValueError, even beyond C long."
    source := "bltinmodule.c:790-811, longobject.c:593-667, unicodeobject.c:3436-3445 and :1834-1855"
    status := .proven, prop := ``Character, thm := some ``character_proven },
  { id := "ordinal-ord", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_ord", "PyLong_FromLong"]
    statement := "Exactly one stored character or unsigned byte succeeds, returning its integer value for str, bytes and bytearray. All other lengths and kinds raise the corresponding TypeError."
    source := "bltinmodule.c:2233-2271 and longobject.c:370-411"
    status := .proven, prop := ``ReadCode, thm := some ``readCode_proven }]
end PyLean.Ordinal
