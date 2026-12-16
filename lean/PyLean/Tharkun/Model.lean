import PyLean.Tharkun.IntegerValues
import PyLean.BytesObj.Bytes.Specs
import PyLean.BytesObj.Bytes.Ctype
import PyLean.BytesObj.Bytes.BasicProps5
import PyLean.BytesObj.Bytes.Specs3
import PyLean.StrSearch.Replace
import PyLean.StrSearch.Strip
import PyLean.StrSearch.Find
import PyLean.StrSearch.Pad
import PyLean.UnicodeObj.TextCase
import PyLean.UnicodeObj.ObjectKinds
import PyLean.MathInt.Lehmer
import PyLean.MathInt.Isqrt
import PyLean.MathInt.Comb
import PyLean.LongObj.EntriesConv
import PyLean.ListSort.Props
import PyLean.BuiltinSeq
import PyLean.BuiltinSeq.ResultSize
import PyLean.BytesObj.Bytes.StripCaseLaws
import PyLean.BytesObj.Bytes.Slots
import PyLean.UnicodeObj.MethSliceProps
import PyLean.DictSet.ExactKeysEntries
import PyLean.UnicodeObj.CodecProps
import PyLean.Sequences.ListModel
import PyLean.Sequences.Index
import PyLean.Sequences.DequeProps
import PyLean.DictSet.Copy315
import PyLean.LongObj.DivOps
import PyLean.MathInt.FltFns
import PyLean.LongObj.RoundNear
import PyLean.BuiltinCmp
import PyLean.ExactSlots
import PyLean.MathInt.FltLemmas
import PyLean.RangeSlice.Index
import PyLean.LongObj.PylongInt
import PyLean.BytesObj.Seq.TupleRows
import PyLean.DictSet.SetModel
import PyLean.UnicodeObj.CaseIdempotent
import PyLean.Ordinal
import PyLean.TypedSort
import PyLean.CollectionLengths

set_option maxRecDepth 8192
namespace PyLean.Tharkun.Adapter
open PyLean
/-- What a Tharkun rewrite claims about two Python terms: both evaluate normally to the same value, or both fail with the same Python exception. -/
def Agree {α : Type} (l r : Py α) : Prop :=
  (∃ v, l = .ok v ∧ r = .ok v) ∨ (∃ e, e ≠ .modelFuel ∧ l = .error e ∧ r = .error e)
/-- The same claim for a relation lemma `lhs R rhs`. -/
def RelAgree {α : Type} (R : α → α → Prop) (l r : Py α) : Prop :=
  (∃ v w, l = .ok v ∧ r = .ok w ∧ R v w) ∨ (∃ e, e ≠ .modelFuel ∧ l = .error e ∧ r = .error e)
end PyLean.Tharkun.Adapter

namespace PyLean.Tharkun.Adapter
open PyLean
open UnicodeObj in
theorem joinSize_exact (sep : Str) (xs : List Str) :
    joinSize sep.length 0 (xs.map JItem.exact) = (sep.intercalate xs).length := by
  have aux (i : Nat) :
      joinSize sep.length i (xs.map JItem.exact) =
        (sep.intercalate xs).length + (if i ≠ 0 ∧ xs ≠ [] then sep.length else 0) := by
    induction xs generalizing i with
    | nil => simp [joinSize]
    | cons x xs ih =>
      rw [List.map_cons, joinSize, ih]
      cases xs <;> simp [JItem.text, List.intercalate_cons_cons] <;> omega
  simpa using aux 0
end PyLean.Tharkun.Adapter

namespace PyLean.Tharkun.Adapter
open LongObj
/-- Observe True on the exact integer slot. Distinct identities work for every
pair of values. LongRichcompareExact also covers shared identities. -/
def richCmp (op : RichOp) (x y : Int) : Bool :=
  longRichcompare (.int 0 (.ofInt x)) (.int 1 (.ofInt y)) op == .bool true
end PyLean.Tharkun.Adapter
