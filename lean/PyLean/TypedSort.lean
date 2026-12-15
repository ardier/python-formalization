import PyLean.TypedSort.Props

namespace PyLean.TypedSort
open PyLean.Registry

def entries : List Entry := [
  { id := "text-sort-order", pyFile := "Objects/listobject.c"
    pyFns := ["list_sort_impl", "unicode_compare"]
    statement := "Sorting by Unicode comparison returns a permutation in code point order, including ties and prefixes."
    source := "listobject.c:2965-3229 and unicodeobject.c:10960-11073"
    status := .proven, prop := ``TextOrder, thm := some ``textOrder_proven },
  { id := "list-reverse-values", pyFile := "Objects/listobject.c"
    pyFns := ["listreviter_len", "listreviter_next"]
    statement := "The hint is the exact original length and the unmodified iterator yields the reverse through exhaustion."
    source := "listobject.c:4204-4276"
    status := .proven, prop := ``ReverseValues, thm := some ``reverseValues_proven },
  { id := "repeat-values", pyFile := "Modules/itertoolsmodule.c"
    pyFns := ["repeat_new", "repeat_len", "repeat_next"]
    statement := "A supplied integer outside Py_ssize_t raises OverflowError. Otherwise the hint and all yielded elements agree with the nonnegative repetition count."
    source := "itertoolsmodule.c:3734-3757, :3780-3792 and :3808-3816"
    status := .proven, prop := ``RepeatValues, thm := some ``repeatValues_proven },
  { id := "list-iterator-values", pyFile := "Objects/listobject.c"
    pyFns := ["list_extend_iter_lock_held", "list_preallocate_exact"]
    statement := "A fresh list from a pure iterator with exact hint stores every item in order, or signals MemoryError at the even-rounded pointer limit."
    source := "listobject.c:218-249, :1300-1373, :1478-1543 and :3544-3589"
    status := .proven, prop := ``ListValues, thm := some ``listValues_proven },
  { id := "sort-values", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "PySequence_List", "list_extend_fast", "list_sort_impl"]
    statement := "Both exact sequence paths and the honest iterator path propagate preallocation failure or sort the whole input with the selected comparator."
    source := "bltinmodule.c:2745-2773, abstract.c:2081-2101 and listobject.c:1263-1373, :2965-3229"
    status := .proven, prop := ``SortValues, thm := some ``sortValues_proven }]
end PyLean.TypedSort
