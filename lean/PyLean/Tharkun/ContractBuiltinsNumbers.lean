import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-builtins-numbers:bit-count-abs. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersBitCountAbs : Prop :=
  ∀ (n : Int),
    (LongObj.bitCount (LongObj.Long.ofInt n) : Int) = (LongObj.bitCount (LongObj.Long.ofInt (-n)) : Int)

theorem contractBuiltinsNumbersBitCountAbs_proven : ContractBuiltinsNumbersBitCountAbs := by
  intro n
  rw [LongObj.bitCountExact_proven n, LongObj.bitCountExact_proven (-n), Int.natAbs_neg]

/-- contract-builtins-numbers:bit-count-at-most-bit-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersBitCountAtMostBitLength : Prop :=
  ∀ (n : Int),
    (LongObj.bitCount (LongObj.Long.ofInt n) : Int) ≤ ((PyLean.LongObj.numBits (PyLean.LongObj.Long.ofInt n) : Nat) : Int)

theorem contractBuiltinsNumbersBitCountAtMostBitLength_proven : ContractBuiltinsNumbersBitCountAtMostBitLength := by
  intro n
  rw [LongObj.bitCountExact_proven n, LongObj.numBitsExact_proven n]
  have h : ∀ k : Nat, LongObj.popK k n.natAbs ≤ k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [LongObj.popK_succ]
      cases n.natAbs.testBit k <;> simp [Bool.toNat] <;> omega
  exact Int.ofNat_le.mpr (h _)

/-- contract-builtins-numbers:bit-count-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersBitCountNonneg : Prop :=
  ∀ (n : Int),
    (LongObj.bitCount (LongObj.Long.ofInt n) : Int) ≥ (0 : Int)

theorem contractBuiltinsNumbersBitCountNonneg_proven : ContractBuiltinsNumbersBitCountNonneg := by
  intro n
  omega

/-- contract-builtins-numbers:bit-count-zero-iff-zero. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersBitCountZeroIffZero : Prop :=
  ∀ (n : Int),
    decide ((LongObj.bitCount (LongObj.Long.ofInt n) : Int) = (0 : Int)) = decide (n = (0 : Int))

theorem contractBuiltinsNumbersBitCountZeroIffZero_proven : ContractBuiltinsNumbersBitCountZeroIffZero := by
  intro n
  rw [LongObj.bitCountExact_proven]
  by_cases h : n = 0
  · subst n; rfl
  have hn : n.natAbs ≠ 0 := by omega
  simp [bitLength, hn, LongObj.popK_succ, Nat.testBit_log2 hn, h]
  omega

/-- contract-builtins-numbers:bit-length-abs. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersBitLengthAbs : Prop :=
  ∀ (n : Int),
    ((PyLean.LongObj.numBits (PyLean.LongObj.Long.ofInt n) : Nat) : Int) = ((PyLean.LongObj.numBits (PyLean.LongObj.Long.ofInt (BuiltinSeq.builtinAbs n)) : Nat) : Int)

theorem contractBuiltinsNumbersBitLengthAbs_proven : ContractBuiltinsNumbersBitLengthAbs := by
  intro n
  rw [BuiltinSeq.absExact_proven]
  rw [PyLean.LongObj.numBitsExact_proven n, PyLean.LongObj.numBitsExact_proven]
  simp

/-- contract-builtins-numbers:bit-length-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersBitLengthNonneg : Prop :=
  ∀ (n : Int),
    ((PyLean.LongObj.numBits (PyLean.LongObj.Long.ofInt n) : Nat) : Int) ≥ (0 : Int)

theorem contractBuiltinsNumbersBitLengthNonneg_proven : ContractBuiltinsNumbersBitLengthNonneg := by
  intro n
  omega

/-- contract-builtins-numbers:bit-length-upper. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersBitLengthUpper : Prop :=
  ∀ (n : Int),
    (BuiltinSeq.builtinAbs n) < ((2 : Int) ^ ((PyLean.LongObj.numBits (PyLean.LongObj.Long.ofInt n) : Nat) : Int).toNat)

theorem contractBuiltinsNumbersBitLengthUpper_proven : ContractBuiltinsNumbersBitLengthUpper := by
  intro n
  rw [LongObj.numBitsExact_proven n, BuiltinSeq.absExact_proven n]
  have h := Int.ofNat_lt.mpr (LongObj.bitLength_lt_pow (A := n.natAbs) (Nat.le_refl _))
  simpa [Int.natCast_pow] using h

/-- contract-builtins-numbers:bit-length-zero-iff-zero. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersBitLengthZeroIffZero : Prop :=
  ∀ (n : Int),
    decide (((PyLean.LongObj.numBits (PyLean.LongObj.Long.ofInt n) : Nat) : Int) = (0 : Int)) = decide (n = (0 : Int))

theorem contractBuiltinsNumbersBitLengthZeroIffZero_proven : ContractBuiltinsNumbersBitLengthZeroIffZero := by
  intro n
  rw [LongObj.numBitsExact_proven n]
  by_cases h : n = 0 <;> simp [bitLength, h] <;> omega

/-- contract-builtins-numbers:int-conjugate-identity. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersIntConjugateIdentity : Prop :=
  ∀ (n : Int),
    (LongObj.longLong (LongObj.Long.ofInt n)).toInt = n

theorem contractBuiltinsNumbersIntConjugateIdentity_proven : ContractBuiltinsNumbersIntConjugateIdentity := by
  intro n
  simp [LongObj.longLong, LongObj.Long.toInt_ofInt]

/-- contract-builtins-numbers:int-floordiv-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersIntFloordivIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.DivSized a b),
    Tharkun.Adapter.Agree (do ExactSlots.direct .div a b) (do (LongObj.Long.toInt <$> (LongObj.longDiv (LongObj.Long.ofInt a) (LongObj.Long.ofInt b))))

theorem contractBuiltinsNumbersIntFloordivIsTheOperator_proven : ContractBuiltinsNumbersIntFloordivIsTheOperator := by
  intro a b g0
  rw [ExactSlots.direct_eq]
  simp only [ExactSlots.binary, ExactSlots.dispatch_eq, ExactSlots.slot]
  by_cases hb : b = 0
  · subst b
    rw [(ExactSlots.zero_divisor a).1]
    exact Or.inr ⟨.zeroDivisionError "division by zero", by decide, rfl, rfl⟩
  obtain ⟨q, r, hr, _⟩ := (LongObj.divisionFloor_proven a b g0 hb).2.1
  rw [hr]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- contract-builtins-numbers:int-is-integer-true. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersIntIsIntegerTrue : Prop :=
  ∀ (n : Int),
    LongObj.isInteger (LongObj.Long.ofInt n) = true

theorem contractBuiltinsNumbersIntIsIntegerTrue_proven : ContractBuiltinsNumbersIntIsIntegerTrue := by
  intro n
  rfl

/-- contract-builtins-numbers:int-mod-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsNumbersIntModIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.DivSized a b),
    Tharkun.Adapter.Agree (do ExactSlots.direct .mod a b) (do (LongObj.Long.toInt <$> (LongObj.longMod (LongObj.Long.ofInt a) (LongObj.Long.ofInt b))))

theorem contractBuiltinsNumbersIntModIsTheOperator_proven : ContractBuiltinsNumbersIntModIsTheOperator := by
  intro a b g0
  rw [ExactSlots.direct_eq]
  simp only [ExactSlots.binary, ExactSlots.dispatch_eq, ExactSlots.slot]
  by_cases hb : b = 0
  · subst b
    rw [(ExactSlots.zero_divisor a).2]
    exact Or.inr ⟨.zeroDivisionError "division by zero", by decide, rfl, rfl⟩
  obtain ⟨q, r, hr, _⟩ := (LongObj.divisionFloor_proven a b g0 hb).2.2
  rw [hr]
  exact Or.inl ⟨_, rfl, rfl⟩

end PyLean.Tharkun
