import PyLean.CollectionLengths.Props

namespace PyLean.CollectionLengths
open PyLean.Registry

def entries : List Entry := [
  { id := "sorted-fallible-list", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_sorted", "PySequence_List", "list_sort_impl"]
    statement := "After successful preallocation, propagate the comparison error or return the whole permutation on the private list."
    source := "bltinmodule.c:2745-2773, abstract.c:2081-2101, listobject.c:1263-1299 and :2965-3229"
    status := .proven, prop := ``SortedResult, thm := some ``sortedResult_proven },
  { id := "dict-copy-length", pyFile := "Objects/dictobject.c"
    pyFns := ["dict_copy_impl", "copy_lock_held_untracked", "dict_dict_merge"]
    statement := "The three-times-growth check suffices for an ordered copy of a combined table, even on the sparse merge path."
    source := "dictobject.c:584-628, :4169-4256 and :4404-4564"
    status := .proven, prop := ``DictCopyLength, thm := some ``dictCopyLength_proven },
  { id := "dict-union-length", pyFile := "Objects/dictobject.c"
    pyFns := ["_PyDict_Or", "dict_update_arg", "dict_dict_merge"]
    statement := "If three times the sum of live counts fits the model's table growth check, union succeeds, preserves update order and adds at most one entry per right-hand pair."
    source := "dictobject.c:584-628, :3990-4005, :4169-4256 and :5150-5166"
    status := .proven, prop := ``UnionLength, thm := some ``unionLength_proven },
  { id := "set-copy-length", pyFile := "Objects/setobject.c"
    pyFns := ["set_copy_impl", "set_merge_lock_held", "set_table_resize"]
    statement := "The live count alone bounds the fresh table allocation and guarantees the same entries and count, even with dummy slots."
    source := "setobject.c:324-326, :483-563, :828-898 and :1570-1602"
    status := .proven, prop := ``SetCopyLength, thm := some ``setCopyLength_proven }]
end PyLean.CollectionLengths
