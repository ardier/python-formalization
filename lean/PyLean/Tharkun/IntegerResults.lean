import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open Adapter LongObj MathInt
set_option maxRecDepth 8192

/-- int-bounds:pow2-lower -/
def IntBoundsPow2Lower : Prop :=
  ∀ (k : Int) (w0 : (k ≥ (0 : Int))) (w1 : (k ≤ (100 : Int))),
    Tharkun.Adapter.intPow (2 : Int) k.toNat ≥ (1 : Int)

theorem intBoundsPow2Lower_proven : IntBoundsPow2Lower := by
  intro k _ _
  rw [intPow_eq]
  exact Int.pow_pos (by decide : (0 : Int) < 2)

/-- int-bounds:pow4-nonneg -/
def IntBoundsPow4Nonneg : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intPow x 4 ≥ (0 : Int)

theorem intBoundsPow4Nonneg_proven : IntBoundsPow4Nonneg := by
  intro x
  rw [intPow_eq, show 4 = 2 + 2 from rfl, Int.pow_add]
  by_cases hx : 0 ≤ x ^ 2
  · exact Int.mul_nonneg hx hx
  · simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg (show 0 ≤ -(x ^ 2) by omega) (show 0 ≤ -(x ^ 2) by omega)

/-- int-bounds:pow6-nonneg -/
def IntBoundsPow6Nonneg : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intPow x 6 ≥ (0 : Int)

theorem intBoundsPow6Nonneg_proven : IntBoundsPow6Nonneg := by
  intro x
  rw [intPow_eq, show 6 = 3 + 3 from rfl, Int.pow_add]
  by_cases hx : 0 ≤ x ^ 3
  · exact Int.mul_nonneg hx hx
  · simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg (show 0 ≤ -(x ^ 3) by omega) (show 0 ≤ -(x ^ 3) by omega)

/-- int-builtins:int-pow-0 -/
def IntBuiltinsIntPow0 : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intPow x 0 = (1 : Int)

theorem intBuiltinsIntPow0_proven : IntBuiltinsIntPow0 := by
  intro x
  simp only [intPow_eq]
  grind

/-- int-builtins:int-pow-1 -/
def IntBuiltinsIntPow1 : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intPow x 1 = x

theorem intBuiltinsIntPow1_proven : IntBuiltinsIntPow1 := by
  intro x
  simp only [intPow_eq]
  grind

/-- int-builtins:int-pow-2 -/
def IntBuiltinsIntPow2 : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intPow x 2 = Tharkun.Adapter.intMul x x

theorem intBuiltinsIntPow2_proven : IntBuiltinsIntPow2 := by
  intro x
  simp only [intPow_eq, intMul_eq]
  grind

/-- int-builtins:int-pow-3 -/
def IntBuiltinsIntPow3 : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intPow x 3 = Tharkun.Adapter.intMul (Tharkun.Adapter.intMul x x) x

theorem intBuiltinsIntPow3_proven : IntBuiltinsIntPow3 := by
  intro x
  simp only [intPow_eq, intMul_eq]
  grind

/-- int-builtins:pow-diff-square -/
def IntBuiltinsPowDiffSquare : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intMul (Tharkun.Adapter.intSub x y) (Tharkun.Adapter.intAdd x y) = Tharkun.Adapter.intSub (Tharkun.Adapter.intPow x 2) (Tharkun.Adapter.intPow y 2)

theorem intBuiltinsPowDiffSquare_proven : IntBuiltinsPowDiffSquare := by
  intro x y
  simp only [intPow_eq, intMul_eq, intSub_eq, intAdd_eq]
  grind

/-- int-builtins:pow-neg-even -/
def IntBuiltinsPowNegEven : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intPow (Tharkun.Adapter.intNeg x) 2 = Tharkun.Adapter.intPow x 2

theorem intBuiltinsPowNegEven_proven : IntBuiltinsPowNegEven := by
  intro x
  simp only [intPow_eq, intNeg_eq]
  grind

/-- int-builtins:pow-neg-odd -/
def IntBuiltinsPowNegOdd : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intPow (Tharkun.Adapter.intNeg x) 3 = Tharkun.Adapter.intNeg (Tharkun.Adapter.intPow x 3)

theorem intBuiltinsPowNegOdd_proven : IntBuiltinsPowNegOdd := by
  intro x
  simp only [intPow_eq, intNeg_eq]
  grind

/-- int-ops:pow-mul -/
def IntOpsPowMul : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intPow (Tharkun.Adapter.intMul x y) 2 = Tharkun.Adapter.intMul (Tharkun.Adapter.intPow x 2) (Tharkun.Adapter.intPow y 2)

theorem intOpsPowMul_proven : IntOpsPowMul := by
  intro x y
  simp only [intPow_eq, intMul_eq]
  grind

/-- iter-builtins:sum-empty -/
def IterBuiltinsSumEmpty : Prop :=
  ∀ (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.list xs)) = (0 : Int))),
    Tharkun.Adapter.Agree (do Tharkun.Adapter.intSum xs) (pure ((0 : Int)) : Py _)

theorem iterBuiltinsSumEmpty_proven : IterBuiltinsSumEmpty := by
  intro xs _ h
  simp [BuiltinSeq.objectSize, BytesObj.Seq.listLength] at h
  subst xs
  exact Or.inl ⟨0, intSum_eq [], rfl⟩

end PyLean.Tharkun
