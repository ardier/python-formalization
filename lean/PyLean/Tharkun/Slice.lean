import PyLean.BuiltinCmp
import PyLean.BuiltinSeq
import PyLean.BytesObj.Bytes.Entries
import PyLean.CollectionLengths
import PyLean.DictSet
import PyLean.DictSet.ExactKeysEntries
import PyLean.ExactSlots
import PyLean.ListSort
import PyLean.LongObj.EntriesArith
import PyLean.LongObj.EntriesConv
import PyLean.LongObj.EntriesStr
import PyLean.LongObj.EntriesRich
import PyLean.MathInt
import PyLean.Ordinal
import PyLean.RangeSlice
import PyLean.Sequences
import PyLean.StrSearch
import PyLean.Tharkun
import PyLean.TypedSort
import PyLean.UnicodeObj.CaseIdempotent
import PyLean.UnicodeObj.CodecReg
import PyLean.UnicodeObj.MethReg
import PyLean.UnicodeObj.ObjectReg
import PyLean.Tharkun.Diff

/-! The catalogue's dependency slice. Like PyLean.All, combine the module
registries themselves. No theorem names or copies of the entries here.
The standalone case closure and exact key properties also belong to this
slice, including properties not yet collected by PyLean.All. -/
namespace PyLean.Tharkun

def sliceEntries : List Registry.Entry :=
  PyLean.BuiltinCmp.entries ++
  PyLean.BuiltinSeq.entries ++
  PyLean.BytesObj.Bytes.entries ++
  PyLean.CollectionLengths.entries ++
  PyLean.DictSet.entries ++
  PyLean.DictSet.ExactKeys.entries ++
  PyLean.ExactSlots.entries ++
  PyLean.ListSort.entries ++
  PyLean.LongObj.entriesArith ++
  PyLean.LongObj.entriesConv ++
  PyLean.LongObj.entriesStr ++
  PyLean.LongObj.entriesRich ++
  PyLean.MathInt.entries ++
  PyLean.Ordinal.entries ++
  PyLean.RangeSlice.entries ++
  PyLean.Sequences.entries ++
  PyLean.StrSearch.entries ++
  PyLean.TypedSort.entries ++
  PyLean.UnicodeObj.caseStableEntries ++
  PyLean.UnicodeObj.codecEntries ++
  PyLean.UnicodeObj.methEntries ++
  PyLean.UnicodeObj.objectEntries ++
  PyLean.Tharkun.entries

end PyLean.Tharkun
