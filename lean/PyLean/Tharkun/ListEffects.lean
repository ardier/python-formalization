import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- list-effects:double-reverse. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ListEffectsDoubleReverse : Prop :=
  ∀ {α : Type} (xs : List α) (h_xs0 : (xs.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do pure (id (← (BuiltinSeq.collectReverse (id (← (BuiltinSeq.collectReverse xs))))))) (pure (xs) : Py _)

theorem listEffectsDoubleReverse_proven : ListEffectsDoubleReverse := by
  intro α xs h_xs0
  have h := BuiltinSeq.reversedExact_proven α xs (by omega)
  have hr := BuiltinSeq.reversedExact_proven α xs.reverse (by rw [List.length_reverse]; omega)
  left; exact ⟨xs, by simp [h, hr, bind, Except.bind, pure, Except.pure], rfl⟩

/-- list-effects:sorted-idempotent-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ListEffectsSortedIdempotentInt : Prop :=
  ∀ (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do BuiltinSeq.builtinSorted (← BuiltinSeq.builtinSorted xs)) (do BuiltinSeq.builtinSorted xs)

theorem listEffectsSortedIdempotentInt_proven : ListEffectsSortedIdempotentInt := by
  intro xs h_xs0
  by_cases fit : (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8
  · obtain ⟨hp1, perm, _⟩ := ListSort.intSortStable_proven xs
    obtain ⟨hp2, perm2, _⟩ := ListSort.intSortStable_proven (ListSort.listSort (fun a b : Int => decide (a < b)) xs)
    have h := (BuiltinSeq.sortedExact_proven xs fit).1
    have h2 := (BuiltinSeq.sortedExact_proven _ (by rw [perm.length_eq]; exact fit)).1
    left; refine ⟨_, ?_, h⟩
    simp only [h, bind, Except.bind, h2, Except.ok.injEq]
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hp2 hp1 perm2
  · have ne : xs.length ≠ 0 := by unfold ssizeMax at fit; omega
    have fail : BuiltinSeq.builtinSorted xs = .error BytesObj.Seq.memoryError := by
      unfold BuiltinSeq.builtinSorted BuiltinSeq.sequenceList BytesObj.Seq.listExtendFast
      rw [ite_eq_right ne, ite_eq_left (by rfl), BytesObj.Seq.listPreallocateExact, ite_eq_right fit]
      rfl
    right; refine ⟨_, ?_, ?_, fail⟩
    · intro h; cases h
    · rw [fail]; rfl

/-- list-effects:sorted-idempotent-str. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ListEffectsSortedIdempotentStr : Prop :=
  ∀ (xs : List Seq) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF),
    Tharkun.Adapter.Agree (do TypedSort.sortedText (← TypedSort.sortedText xs)) (do TypedSort.sortedText xs)

theorem listEffectsSortedIdempotentStr_proven : ListEffectsSortedIdempotentStr := by
  intro xs h_xs0 h_xs1
  obtain ⟨hp, perm⟩ := TypedSort.textOrder_proven xs
  obtain ⟨hp2, perm2⟩ := TypedSort.textOrder_proven (TypedSort.textSort xs)
  have antisym : ∀ a b, UnicodeObj.unicodeCompare a b ≤ 0 → UnicodeObj.unicodeCompare b a ≤ 0 → a = b := by
    intro a b ab ba
    obtain ⟨eq, zero⟩ := UnicodeObj.compareOrder_proven a b
    exact zero.mp (by omega)
  have idem := List.Perm.eq_of_pairwise (fun a b _ _ => antisym a b) hp2 hp perm2
  by_cases fit : (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8 <;>
    simp only [TypedSort.sortValues_proven.1, TypedSort.expected, fit, ↓reduceIte,
      bind, Except.bind, perm.length_eq, idem]
  · left; exact ⟨_, rfl, rfl⟩
  · right; exact ⟨BytesObj.Seq.memoryError, (by intro h; cases h), rfl, rfl⟩

/-- list-effects:sorted-of-reversed-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ListEffectsSortedOfReversedInt : Prop :=
  ∀ (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do BuiltinSeq.builtinSorted xs) (do TypedSort.sortedStream TypedSort.intSort (← TypedSort.reverseStream xs))

theorem listEffectsSortedOfReversedInt_proven : ListEffectsSortedOfReversedInt := by
  intro xs h_xs0
  obtain ⟨hp, perm, _⟩ := ListSort.intSortStable_proven xs
  obtain ⟨hp2, perm2, _⟩ := ListSort.intSortStable_proven xs.reverse
  have same : TypedSort.intSort xs.reverse = TypedSort.intSort xs :=
    List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hp2 hp
      (perm2.trans ((List.reverse_perm xs).trans perm.symm))
  have hs := TypedSort.sortValues_proven.2.2 _ TypedSort.intSort xs.reverse
    (by rw [List.length_reverse]; omega)
  rw [List.length_reverse] at hs
  simp only [TypedSort.sortValues_proven.2.1, TypedSort.reverseValues_proven _ xs (by omega),
    bind, Except.bind, hs, TypedSort.expected, List.length_reverse, same]
  split
  · left; exact ⟨_, rfl, rfl⟩
  · right; exact ⟨BytesObj.Seq.memoryError, (by intro h; cases h), rfl, rfl⟩

/-- list-effects:sorted-of-reversed-str. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ListEffectsSortedOfReversedStr : Prop :=
  ∀ (xs : List Seq) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF),
    Tharkun.Adapter.Agree (do TypedSort.sortedText xs) (do TypedSort.sortedStream TypedSort.textSort (← TypedSort.reverseStream xs))

theorem listEffectsSortedOfReversedStr_proven : ListEffectsSortedOfReversedStr := by
  intro xs h_xs0 h_xs1
  obtain ⟨hp, perm⟩ := TypedSort.textOrder_proven xs
  obtain ⟨hp2, perm2⟩ := TypedSort.textOrder_proven xs.reverse
  have antisym : ∀ a b, UnicodeObj.unicodeCompare a b ≤ 0 → UnicodeObj.unicodeCompare b a ≤ 0 → a = b := by
    intro a b ab ba
    obtain ⟨eq, zero⟩ := UnicodeObj.compareOrder_proven a b
    exact zero.mp (by omega)
  have same := List.Perm.eq_of_pairwise (fun a b _ _ => antisym a b) hp2 hp
    (perm2.trans ((List.reverse_perm xs).trans perm.symm))
  have hs := TypedSort.sortValues_proven.2.2 _ TypedSort.textSort xs.reverse
    (by rw [List.length_reverse]; omega)
  rw [List.length_reverse] at hs
  simp only [TypedSort.sortValues_proven.1, TypedSort.reverseValues_proven _ xs (by omega),
    bind, Except.bind, hs, TypedSort.expected, List.length_reverse, same]
  split
  · left; exact ⟨_, rfl, rfl⟩
  · right; exact ⟨BytesObj.Seq.memoryError, (by intro h; cases h), rfl, rfl⟩

end PyLean.Tharkun
