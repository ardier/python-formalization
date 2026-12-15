import PyLean.TypedSort.Model

namespace PyLean.TypedSort
open BytesObj.Seq UnicodeObj Itertools
variable {α : Type}

def ReverseValues : Prop :=
  ∀ (α : Type) (xs : List α), (xs.length : Int) ≤ ssizeMax →
    reverseStream xs = .ok (xs.length, xs.reverse)

theorem reverseValues_proven : ReverseValues := by
  intro α xs h
  simp [reverseStream, BuiltinSeq.reversedExact_proven α xs h, listRevIterLen, listReversed,
    bind, Except.bind, pure, Except.pure]

theorem collectRepeat_spec (x : α) (n : Nat) :
    collectRepeat (n + 1) ⟨x, n⟩ = .ok (List.replicate n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [collectRepeat, List.replicate_succ]
    simp [cRepeatNext, show (n : Int) + 1 ≠ 0 by omega, ih, bind, Except.bind, pure, Except.pure]

def RepeatValues : Prop :=
  ∀ (α : Type) (x : α) (n : Int), repeatStream x n =
    if InSsize n then .ok (max 0 n, List.replicate n.toNat x)
    else .error (.overflowError ssizeOverflowMsg)

theorem repeatValues_proven : RepeatValues := by
  intro α x n
  by_cases h : InSsize n
  · rw [ite_eq_left h]
    have eq : (if n < 0 then 0 else n) = (n.toNat : Int) := by split <;> omega
    have hn : (ssizeMin ≤ n ∧ n ≤ ssizeMax) := h
    simp only [repeatStream, cRepeatNew, asSsize, ite_eq_left hn, bind, Except.bind, eq,
      cRepeatHint, ite_eq_right (show (n.toNat : Int) ≠ -1 by omega), Int.toNat_natCast,
      collectRepeat_spec, pure, Except.pure, show max 0 n = (n.toNat : Int) by omega]
  · rw [ite_eq_right h, repeatStream, cRepeatNew, asSsize, ite_eq_right (show ¬(ssizeMin ≤ n ∧ n ≤ ssizeMax) from h)]; rfl

theorem drainRoom (xs : List α) (o : LObj α)
    (room : (o.items.length : Int) + xs.length ≤ o.allocated) :
    extendDrain o xs = .ok {o with items := o.items ++ xs} := by
  induction xs generalizing o with
  | nil => simp [extendDrain]
  | cons x xs ih =>
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at room
    rw [extendDrain, ite_eq_left (by omega), ih]
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- The expected outcome uses the overflow check on the rounded pointer count. -/
def expected (f : List α → List α) (xs : List α) : Py (List α) :=
  if (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8 then .ok (f xs)
  else .error BytesObj.Seq.memoryError

def ListValues : Prop :=
  ∀ (α : Type) (xs : List α), (xs.length : Int) ≤ ssizeMax →
    materialize (xs.length, xs) = expected id xs

theorem listValues_proven : ListValues := by
  intro α xs h
  by_cases zero : xs.length = 0
  · rw [List.length_eq_zero_iff.mp zero]; unfold materialize listExtendIter listExtendIterFx; simp [IterSrc.fx, extendRoom, LObj.empty, drainFx, extendCutBack, expected, ssizeMax]
  let src : IterSrc α := {hint := .ok xs.length, items := xs}
  let a := (((xs.length : Int) + 1) / 2) * 2
  let start : LObj α := {items := [], allocated := a, hasItems := true}
  have room : extendRoom (LObj.empty : LObj α) xs.length =
      if a ≤ ssizeMax / 8 then .ok start else .error BytesObj.Seq.memoryError := by
    simp [extendRoom, LObj.empty, show ¬ (0 > ssizeMax - (xs.length : Int)) by omega,
      zero, listPreallocateExact, a, start]
    by_cases ok : a ≤ ssizeMax / 8 <;> unfold a at ok <;> simp only [ok, ↓reduceIte]
  have drain := drainFx_pure src (xs.length + 1) 0 start _
    (by simp [src]) (drainRoom xs start (by simp only [start, a, List.length_nil]; omega))
  change (match listExtendIter LObj.empty src with
    | (o, none) => Except.ok o.items
    | (_, some e) => Except.error e) = _
  have ext : listExtendIter LObj.empty src =
      if a ≤ ssizeMax / 8 then drainFx src.fx (xs.length+1) 0 start
      else (LObj.empty, some BytesObj.Seq.memoryError) := by
    unfold listExtendIter listExtendIterFx
    change (match extendRoom LObj.empty (xs.length : Int) with
      | .error e => (LObj.empty, some e)
      | .ok o => drainFx src.fx (xs.length+1) 0 o) = _
    rw [room]; by_cases ok : a ≤ ssizeMax / 8 <;> simp only [ok, ↓reduceIte]
  rw [ext, expected]
  by_cases fits : a ≤ ssizeMax / 8
  · rw [ite_eq_left fits, ite_eq_left fits, drain]
    simp only [src, start, List.nil_append, extendCutBack, listResize, id]
    by_cases extra : (xs.length : Int) < a
    · have kept : a ≥ (xs.length : Int) ∧ ((xs.length : Int) ≥ a / 2 ∨ a ≤ listSmallAllocated) := by unfold a; omega
      simp only [ite_eq_left extra, ite_eq_left kept]
    · rw [ite_eq_right extra]
  · rw [ite_eq_right fits, ite_eq_right fits]

def SortValues : Prop :=
  (∀ xs : List Str, sortedText xs = expected textSort xs) ∧
  (∀ xs : List Int, BuiltinSeq.builtinSorted xs = expected intSort xs) ∧
  ∀ (α : Type) (f : List α → List α) (xs : List α), (xs.length : Int) ≤ ssizeMax →
    sortedStream f (xs.length, xs) = expected f xs

theorem sortValues_proven : SortValues := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [sortedText, listExtendFast, ite_eq_right (by simp), ite_eq_left (by rfl),
        listPreallocateExact, expected]
      by_cases ok : ((((x :: xs).length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8 <;> simp only [ok, ↓reduceIte] <;> rfl
  · intro xs
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [BuiltinSeq.builtinSorted, BuiltinSeq.sequenceList, listExtendFast,
        ite_eq_right (by simp), ite_eq_left (by rfl), listPreallocateExact, expected]
      by_cases ok : ((((x :: xs).length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8 <;> simp only [ok, ↓reduceIte] <;> rfl
  · intro α f xs h
    rw [sortedStream, listValues_proven α xs h, expected, expected]
    split <;> rfl
end PyLean.TypedSort
