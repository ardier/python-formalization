import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-builtins-range:count-at-most-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsRangeCountAtMostLength : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (n : Int) (g0 : c ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some c)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do pure ((RangeSlice.rangeCount (← RangeSlice.rangeNew a b (some c)) n))) (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some c)))

theorem contractBuiltinsRangeCountAtMostLength_proven : ContractBuiltinsRangeCountAtMostLength := by
  intro a b c n g0 g1
  obtain ⟨r, hr, _, _, _, hl⟩ := (RangeSlice.rangeNewLength_proven a b (some c)).2 (by simp [g0])
  have hw := RangeSlice.rangeNew_wf hr
  simp only [hr, bind, Except.bind, pure, Except.pure]
  rw [RangeSlice.rangeLength, ite_eq_left (g1 r hr)]
  left; refine ⟨_, _, rfl, rfl, ?_⟩
  rw [RangeSlice.rangeCount]
  split
  · next h =>
    obtain ⟨k, hk, hlt, _⟩ := (RangeSlice.containsMem_proven r _ n hw hl).mp h
    omega
  · exact hl.1

/-- contract-builtins-range:count-at-most-one. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsRangeCountAtMostOne : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (n : Int) (g0 : c ≠ 0),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do pure ((RangeSlice.rangeCount (← RangeSlice.rangeNew a b (some c)) n))) (pure ((1 : Int)) : Py _)

theorem contractBuiltinsRangeCountAtMostOne_proven : ContractBuiltinsRangeCountAtMostOne := by
  intro a b c n g0
  obtain ⟨r, hr, _, _, _, hl⟩ := (RangeSlice.rangeNewLength_proven a b (some c)).2 (by simp [g0])
  simp only [hr, bind, Except.bind, pure, Except.pure]
  left; refine ⟨_, _, rfl, rfl, ?_⟩
  rw [RangeSlice.rangeCount]
  split <;> omega

/-- contract-builtins-range:count-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsRangeCountNonneg : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (n : Int) (g0 : c ≠ 0),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do pure ((RangeSlice.rangeCount (← RangeSlice.rangeNew a b (some c)) n))) (pure ((0 : Int)) : Py _)

theorem contractBuiltinsRangeCountNonneg_proven : ContractBuiltinsRangeCountNonneg := by
  intro a b c n g0
  obtain ⟨r, hr, _, _, _, hl⟩ := (RangeSlice.rangeNewLength_proven a b (some c)).2 (by simp [g0])
  simp only [hr, bind, Except.bind, pure, Except.pure]
  left; refine ⟨_, _, rfl, rfl, ?_⟩
  rw [RangeSlice.rangeCount]
  split <;> omega

/-- contract-builtins-range:index-below-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsRangeIndexBelowLength : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (n : Int) (g0 : c ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some c)) = Except.ok result0 → RangeSlice.rangeContainsLong result0 n = true) (g2 : ∀ result0, (do RangeSlice.rangeNew a b (some c)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.RelAgree (· < ·) (do RangeSlice.rangeIndex (← RangeSlice.rangeNew a b (some c)) n) (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some c)))

theorem contractBuiltinsRangeIndexBelowLength_proven : ContractBuiltinsRangeIndexBelowLength := by
  intro a b c n g0 g1 g2
  obtain ⟨r, hr, _, _, _, hl⟩ := (RangeSlice.rangeNewLength_proven a b (some c)).2 (by simp [g0])
  have hw := RangeSlice.rangeNew_wf hr
  simp only [hr, bind, Except.bind, pure, Except.pure]
  obtain ⟨k, hk, hlt, he⟩ := (RangeSlice.containsMem_proven r _ n hw hl).mp (g1 r hr)
  have hi := ((RangeSlice.indexCount_proven r _ n hw hl).1 k).mpr ⟨hk, hlt, he.symm⟩
  rw [RangeSlice.rangeLength, ite_eq_left (g2 r hr)]
  exact Or.inl ⟨_, _, hi, rfl, hlt⟩

/-- contract-builtins-range:index-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsRangeIndexNonneg : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (n : Int) (g0 : c ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some c)) = Except.ok result0 → RangeSlice.rangeContainsLong result0 n = true),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do RangeSlice.rangeIndex (← RangeSlice.rangeNew a b (some c)) n) (pure ((0 : Int)) : Py _)

theorem contractBuiltinsRangeIndexNonneg_proven : ContractBuiltinsRangeIndexNonneg := by
  intro a b c n g0 g1
  obtain ⟨r, hr, _, _, _, hl⟩ := (RangeSlice.rangeNewLength_proven a b (some c)).2 (by simp [g0])
  have hw := RangeSlice.rangeNew_wf hr
  simp only [hr, bind, Except.bind, pure, Except.pure]
  obtain ⟨k, hk, hlt, he⟩ := (RangeSlice.containsMem_proven r _ n hw hl).mp (g1 r hr)
  have hi := ((RangeSlice.indexCount_proven r _ n hw hl).1 k).mpr ⟨hk, hlt, he.symm⟩
  exact Or.inl ⟨_, _, hi, rfl, hk⟩

end PyLean.Tharkun
