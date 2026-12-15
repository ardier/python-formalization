import PyLean.Registry
import PyLean.BuiltinSeq.Props

namespace PyLean.BuiltinSeq
open PyLean.Registry

def entries : List Entry := [
  { id := "builtinseq-length", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_len", "PyObject_Size", "bytes_length", "unicode_length", "list_length"]
    statement := "len of any representable exact bytes, str or list of ints counts elements."
    source := "len docstring, bltinmodule.c:1998-2009"
    status := .proven, prop := ``LenExact, thm := some ``lenExact_proven },
  { id := "builtinseq-absolute", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_abs", "PyNumber_Absolute", "long_abs"]
    statement := "abs of every exact int returns its magnitude."
    source := "abs docstring, bltinmodule.c:368-372"
    status := .proven, prop := ``AbsExact, thm := some ``absExact_proven },
  { id := "builtinseq-sorted", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "PySequence_List", "list_extend_fast", "list_sort_impl"]
    statement := "sorted(xs) on every exact list of exact ints with room for its copy returns the list.sort result, a nondecreasing permutation."
    source := "sorted docstring, bltinmodule.c:2745-2773"
    status := .proven, prop := ``SortedExact, thm := some ``sortedExact_proven },
  { id := "builtinseq-reverse", pyFile := "Objects/enumobject.c"
    pyFns := ["reversed_new_impl", "list___reversed___impl", "listreviter_next"]
    statement := "Collecting reversed(xs) yields the same elements in reverse order for every fixed representable exact list."
    source := "reversed docstring, enumobject.c:366-404"
    status := .proven, prop := ``ReversedExact, thm := some ``reversedExact_proven },
  { id := "builtinseq-join", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_join", "PyUnicode_Join", "_PyUnicode_JoinArray"]
    statement := "For every exact str separator and list of exact strings whose join fits, join returns the intercalation."
    source := "str.join docstring, unicodeobject.c:12268-12272"
    status := .proven, prop := ``JoinExact, thm := some ``joinExact_proven }]
end PyLean.BuiltinSeq
