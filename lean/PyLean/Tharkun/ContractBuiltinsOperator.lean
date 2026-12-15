import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-builtins-operator:abs-is-the-builtin. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorAbsIsTheBuiltin : Prop :=
  ∀ (n : Int),
    Tharkun.Adapter.Agree (do ExactSlots.unary .abs n) (pure ((BuiltinSeq.builtinAbs n)) : Py _)

theorem contractBuiltinsOperatorAbsIsTheBuiltin_proven : ContractBuiltinsOperatorAbsIsTheBuiltin := by
  intro n
  rw [BuiltinSeq.absExact_proven n]
  exact Or.inl ⟨_, (ExactSlots.unary_proven n).2.2.2.1, rfl⟩

/-- contract-builtins-operator:add-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorAddIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.Sized a ∧ LongObj.Sized b),
    Tharkun.Adapter.Agree (do ExactSlots.binary .add a b) (pure ((a + b)) : Py _)

theorem contractBuiltinsOperatorAddIsTheOperator_proven : ContractBuiltinsOperatorAddIsTheOperator := by
  intro a b g0
  exact Or.inl ⟨_, ((ExactSlots.binary_proven a b).2.1 g0.1 g0.2).1, rfl⟩

/-- contract-builtins-operator:and_-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorAndIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.Sized a ∧ LongObj.Sized b),
    Tharkun.Adapter.Agree (do ExactSlots.binary (.bit .and) a b) (do (LongObj.Long.toInt <$> (LongObj.longBit .and (LongObj.Long.ofInt a) (LongObj.Long.ofInt b))))

theorem contractBuiltinsOperatorAndIsTheOperator_proven : ContractBuiltinsOperatorAndIsTheOperator := by
  intro a b g0
  obtain ⟨r, hr, _⟩ := ((ExactSlots.binary_proven a b).2.1 g0.1 g0.2).2.2 .and
  refine Or.inl ⟨r, hr, ?_⟩
  simpa only [ExactSlots.binary, ExactSlots.dispatch_eq, ExactSlots.slot] using hr

/-- contract-builtins-operator:concat-is-add. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorConcatIsAdd : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax) (g0 : ResultSize.strGuard s t = .ok ()),
    Tharkun.Adapter.Agree (do ExactSlots.concat s t) (do ResultSize.strConcat s t)

theorem contractBuiltinsOperatorConcatIsAdd_proven : ContractBuiltinsOperatorConcatIsAdd := by
  intro s t h_s0 h_s1 h_t0 h_t1 g0
  exact Or.inl ⟨_, ExactSlots.sequence_proven.2 s t g0, ResultSize.str_ok s t g0⟩

/-- contract-builtins-operator:floordiv-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorFloordivIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.DivSized a b),
    Tharkun.Adapter.Agree (do ExactSlots.binary .div a b) (do (LongObj.Long.toInt <$> (LongObj.longDiv (LongObj.Long.ofInt a) (LongObj.Long.ofInt b))))

theorem contractBuiltinsOperatorFloordivIsTheOperator_proven : ContractBuiltinsOperatorFloordivIsTheOperator := by
  intro a b g0
  simp only [ExactSlots.binary, ExactSlots.dispatch_eq, ExactSlots.slot]
  by_cases hb : b = 0
  · subst b
    rw [(ExactSlots.zero_divisor a).1]
    exact Or.inr ⟨.zeroDivisionError "division by zero", by decide, rfl, rfl⟩
  obtain ⟨q, r, hr, _⟩ := (LongObj.divisionFloor_proven a b g0 hb).2.1
  rw [hr]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- contract-builtins-operator:index-is-identity. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorIndexIsIdentity : Prop :=
  ∀ (n : Int),
    Tharkun.Adapter.Agree (do ExactSlots.index n) (pure (n) : Py _)

theorem contractBuiltinsOperatorIndexIsIdentity_proven : ContractBuiltinsOperatorIndexIsIdentity := by
  intro n
  exact Or.inl ⟨_, (ExactSlots.unary_proven n).2.2.2.2.1, rfl⟩

/-- contract-builtins-operator:invert-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorInvertIsTheOperator : Prop :=
  ∀ (n : Int) (g0 : LongObj.Sized n),
    Tharkun.Adapter.Agree (do ExactSlots.unary .inv n) (do (LongObj.Long.toInt <$> (LongObj.longBit .xor (LongObj.Long.ofInt n) (LongObj.Long.ofInt (-1 : Int)))))

theorem contractBuiltinsOperatorInvertIsTheOperator_proven : ContractBuiltinsOperatorInvertIsTheOperator := by
  intro n g0
  obtain ⟨r, hr, hb⟩ := LongObj.bitwiseBits_proven .xor n (-1) g0 (by decide)
  have parity (i : Nat) : (r / 2^i) % 2 + (n / 2^i) % 2 = 1 := by
    have h := hb i
    have hp : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
    simp only [LongObj.bitZ, LongObj.BitOp.bool,
      Int.ediv_eq_neg_one_of_neg_of_le (a := -1) (b := 2^i) (by decide) (by omega)] at h
    by_cases h1 : (n / 2^i) % 2 = 1 <;> simp [h1] at h <;> omega
  have down : ∀ i : Nat, r / 2^i + n / 2^i = -1 → r + n = -1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hp : (0 : Int) ≤ 2 ^ i := Int.pow_nonneg (by decide)
      rw [Int.pow_succ, ← Int.ediv_ediv_of_nonneg hp, ← Int.ediv_ediv_of_nonneg hp]
      intro h
      apply ih
      have := parity i
      omega
  let k := r.natAbs + n.natAbs
  have hk : (k : Int) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have small (x : Int) (h : x.natAbs ≤ k) : x / 2^k = -1 ∨ x / 2^k = 0 := by
    by_cases neg : x < 0
    · exact Or.inl (Int.ediv_eq_neg_one_of_neg_of_le neg (by omega))
    · exact Or.inr (Int.ediv_eq_zero_of_lt (by omega) (by omega))
  have h := parity k
  have h1 := small r (by unfold k; omega)
  have h2 := small n (by unfold k; omega)
  have eq := down k (by omega)
  refine Or.inl ⟨-n - 1, (ExactSlots.unary_proven n).2.2.2.2.2 g0, ?_⟩
  simp [hr, Functor.map, Except.map, LongObj.Long.toInt_ofInt, show r = -n - 1 by omega]

/-- contract-builtins-operator:length-hint-is-len. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorLengthHintIsLen : Prop :=
  ∀ {α : Type} (xs : List α) (h_xs0 : (xs.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do ExactSlots.hint xs) (pure ((BytesObj.Seq.listLength xs)) : Py _)

theorem contractBuiltinsOperatorLengthHintIsLen_proven : ContractBuiltinsOperatorLengthHintIsLen := by
  intro α xs h_xs0
  exact Or.inl ⟨_, (ExactSlots.sequence_proven.1 α xs (by omega)), rfl⟩

/-- contract-builtins-operator:mod-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorModIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.DivSized a b),
    Tharkun.Adapter.Agree (do ExactSlots.binary .mod a b) (do (LongObj.Long.toInt <$> (LongObj.longMod (LongObj.Long.ofInt a) (LongObj.Long.ofInt b))))

theorem contractBuiltinsOperatorModIsTheOperator_proven : ContractBuiltinsOperatorModIsTheOperator := by
  intro a b g0
  simp only [ExactSlots.binary, ExactSlots.dispatch_eq, ExactSlots.slot]
  by_cases hb : b = 0
  · subst b
    rw [(ExactSlots.zero_divisor a).2]
    exact Or.inr ⟨.zeroDivisionError "division by zero", by decide, rfl, rfl⟩
  obtain ⟨q, r, hr, _⟩ := (LongObj.divisionFloor_proven a b g0 hb).2.2
  rw [hr]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- contract-builtins-operator:mul-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorMulIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : MathInt.digitCount a.natAbs + MathInt.digitCount b.natAbs + 2 ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do ExactSlots.binary .mul a b) (pure ((a * b)) : Py _)

theorem contractBuiltinsOperatorMulIsTheOperator_proven : ContractBuiltinsOperatorMulIsTheOperator := by
  intro a b g0
  exact Or.inl ⟨_, (ExactSlots.binary_proven a b).2.2.1 g0, rfl⟩

/-- contract-builtins-operator:neg-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorNegIsTheOperator : Prop :=
  ∀ (n : Int),
    Tharkun.Adapter.Agree (do ExactSlots.unary .neg n) (pure ((-n)) : Py _)

theorem contractBuiltinsOperatorNegIsTheOperator_proven : ContractBuiltinsOperatorNegIsTheOperator := by
  intro n
  exact Or.inl ⟨_, (ExactSlots.unary_proven n).2.2.1, rfl⟩

/-- contract-builtins-operator:not-is-zero. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorNotIsZero : Prop :=
  ∀ (n : Int),
    Tharkun.Adapter.Agree (do ExactSlots.logicalNot n) (pure (decide (n = (0 : Int))) : Py _)

theorem contractBuiltinsOperatorNotIsZero_proven : ContractBuiltinsOperatorNotIsZero := by
  intro n
  exact Or.inl ⟨_, (ExactSlots.unary_proven n).2.1, rfl⟩

/-- contract-builtins-operator:or_-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorOrIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.Sized a ∧ LongObj.Sized b),
    Tharkun.Adapter.Agree (do ExactSlots.binary (.bit .or) a b) (do (LongObj.Long.toInt <$> (LongObj.longBit .or (LongObj.Long.ofInt a) (LongObj.Long.ofInt b))))

theorem contractBuiltinsOperatorOrIsTheOperator_proven : ContractBuiltinsOperatorOrIsTheOperator := by
  intro a b g0
  obtain ⟨r, hr, _⟩ := ((ExactSlots.binary_proven a b).2.1 g0.1 g0.2).2.2 .or
  refine Or.inl ⟨r, hr, ?_⟩
  simpa only [ExactSlots.binary, ExactSlots.dispatch_eq, ExactSlots.slot] using hr

/-- contract-builtins-operator:sub-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorSubIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.Sized a ∧ LongObj.Sized b),
    Tharkun.Adapter.Agree (do ExactSlots.binary .sub a b) (pure ((a - b)) : Py _)

theorem contractBuiltinsOperatorSubIsTheOperator_proven : ContractBuiltinsOperatorSubIsTheOperator := by
  intro a b g0
  exact Or.inl ⟨_, ((ExactSlots.binary_proven a b).2.1 g0.1 g0.2).2.1, rfl⟩

/-- contract-builtins-operator:truth-is-nonzero. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorTruthIsNonzero : Prop :=
  ∀ (n : Int),
    Tharkun.Adapter.Agree (do ExactSlots.truth n) (pure (decide (n ≠ (0 : Int))) : Py _)

theorem contractBuiltinsOperatorTruthIsNonzero_proven : ContractBuiltinsOperatorTruthIsNonzero := by
  intro n
  exact Or.inl ⟨_, (ExactSlots.unary_proven n).1, rfl⟩

/-- contract-builtins-operator:xor-is-the-operator. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsOperatorXorIsTheOperator : Prop :=
  ∀ (a : Int) (b : Int) (g0 : LongObj.Sized a ∧ LongObj.Sized b),
    Tharkun.Adapter.Agree (do ExactSlots.binary (.bit .xor) a b) (do (LongObj.Long.toInt <$> (LongObj.longBit .xor (LongObj.Long.ofInt a) (LongObj.Long.ofInt b))))

theorem contractBuiltinsOperatorXorIsTheOperator_proven : ContractBuiltinsOperatorXorIsTheOperator := by
  intro a b g0
  obtain ⟨r, hr, _⟩ := ((ExactSlots.binary_proven a b).2.1 g0.1 g0.2).2.2 .xor
  refine Or.inl ⟨r, hr, ?_⟩
  simpa only [ExactSlots.binary, ExactSlots.dispatch_eq, ExactSlots.slot] using hr

end PyLean.Tharkun
