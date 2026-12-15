import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-builtins-math:comb-self. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathCombSelf : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (0 : Int))),
    Tharkun.Adapter.Agree (do ((fun r : Nat => (r : Int)) <$> PyLean.MathInt.comb n n)) (pure ((1 : Int)) : Py _)

theorem contractBuiltinsMathCombSelf_proven : ContractBuiltinsMathCombSelf := by
  intro n w0
  have hm : min n (n - n) ≤ ((PyLean.MathInt.llongMax : Nat) : Int) := by
    have : min n (n - n) ≤ 0 := by omega
    have : (0 : Int) ≤ ((PyLean.MathInt.llongMax : Nat) : Int) := by omega
    omega
  have h := (PyLean.MathInt.combFormula_proven n n w0 (Int.le_refl n)).1 hm
  left
  refine ⟨1, ?_, rfl⟩
  rw [h]
  have hf := PyLean.MathInt.fact_pos n.toNat
  simp [Functor.map, Except.map, PyLean.MathInt.fact, Nat.div_self hf]

/-- contract-builtins-math:comb-zero-k. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathCombZeroK : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (0 : Int))),
    Tharkun.Adapter.Agree (do ((fun r : Nat => (r : Int)) <$> PyLean.MathInt.comb n (0 : Int))) (pure ((1 : Int)) : Py _)

theorem contractBuiltinsMathCombZeroK_proven : ContractBuiltinsMathCombZeroK := by
  intro n w0
  have h := (MathInt.combFormula_proven n 0 (by decide) w0).1 (by omega)
  left
  refine ⟨1, ?_, rfl⟩
  rw [h]
  have hf := MathInt.fact_pos n.toNat
  simp [Functor.map, Except.map, MathInt.fact, Nat.div_self hf]

/-- contract-builtins-math:gcd-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathGcdNonneg : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do PyLean.MathInt.gcd [a, b]) (pure ((0 : Int)) : Py _)

theorem contractBuiltinsMathGcdNonneg_proven : ContractBuiltinsMathGcdNonneg := by
  intro a b
  left
  exact ⟨_, 0, PyLean.MathInt.gcdGeneral_proven [a, b], rfl, by omega⟩

/-- contract-builtins-math:gcd-symmetric. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathGcdSymmetric : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.Agree (do PyLean.MathInt.gcd [a, b]) (do PyLean.MathInt.gcd [b, a])

theorem contractBuiltinsMathGcdSymmetric_proven : ContractBuiltinsMathGcdSymmetric := by
  intro a b
  left
  refine ⟨_, PyLean.MathInt.gcdGeneral_proven [a, b], ?_⟩
  rw [PyLean.MathInt.gcdGeneral_proven [b, a]]
  simp [PyLean.MathInt.listGcd, Nat.gcd_comm]

/-- contract-builtins-math:isfinite-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathIsfiniteInt : Prop :=
  ∀ (n : Int) (g0 : ∃ x, Binary64.PyLong_AsDouble n = .ok x),
    Tharkun.Adapter.Agree (do MathInt.math_isfinite (.int n)) (pure (true) : Py _)

theorem contractBuiltinsMathIsfiniteInt_proven : ContractBuiltinsMathIsfiniteInt := by
  intro n g0
  obtain ⟨x, hx⟩ := g0
  have hf := (MathInt.longAsDouble_ok hx).2
  simp only [MathInt.math_isfinite, MathInt.convDouble, MathInt.asDouble, hx, bind, Except.bind,
    pure, Except.pure, hf]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- contract-builtins-math:isinf-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathIsinfInt : Prop :=
  ∀ (n : Int) (g0 : ∃ x, Binary64.PyLong_AsDouble n = .ok x),
    Tharkun.Adapter.Agree (do MathInt.math_isinf (.int n)) (pure (false) : Py _)

theorem contractBuiltinsMathIsinfInt_proven : ContractBuiltinsMathIsinfInt := by
  intro n g0
  obtain ⟨x, hx⟩ := g0
  have hf := (MathInt.longAsDouble_ok hx).2
  simp only [MathInt.math_isinf, MathInt.convDouble, MathInt.asDouble, hx, bind, Except.bind,
    pure, Except.pure, Binary64.F64.isInf_false_of_finite hf]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- contract-builtins-math:isnan-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathIsnanInt : Prop :=
  ∀ (n : Int) (g0 : ∃ x, Binary64.PyLong_AsDouble n = .ok x),
    Tharkun.Adapter.Agree (do MathInt.math_isnan (.int n)) (pure (false) : Py _)

theorem contractBuiltinsMathIsnanInt_proven : ContractBuiltinsMathIsnanInt := by
  intro n g0
  obtain ⟨x, hx⟩ := g0
  have hf := (MathInt.longAsDouble_ok hx).2
  simp only [MathInt.math_isnan, MathInt.convDouble, MathInt.asDouble, hx, bind, Except.bind,
    pure, Except.pure, Binary64.F64.isNaN_false_of_finite hf]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- contract-builtins-math:isqrt-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathIsqrtNonneg : Prop :=
  ∀ (n : Int) (g0 : (n ≥ (0 : Int))),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do ((fun r : Nat => (r : Int)) <$> PyLean.MathInt.isqrt n)) (pure ((0 : Int)) : Py _)

theorem contractBuiltinsMathIsqrtNonneg_proven : ContractBuiltinsMathIsqrtNonneg := by
  intro n g0
  obtain ⟨r, hr, _⟩ := MathInt.isqrtFloorSqrt_proven n.toNat
  rw [Int.toNat_of_nonneg g0] at hr
  rw [hr]
  exact Or.inl ⟨(r : Int), 0, rfl, rfl, by omega⟩

/-- contract-builtins-math:isqrt-square-lower. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathIsqrtSquareLower : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (0 : Int))),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do pure (((← ((fun r : Nat => (r : Int)) <$> PyLean.MathInt.isqrt n)) ^ (2 : Nat)))) (pure (n) : Py _)

theorem contractBuiltinsMathIsqrtSquareLower_proven : ContractBuiltinsMathIsqrtSquareLower := by
  intro n w0
  obtain ⟨r, hr, h1, _⟩ := PyLean.MathInt.isqrtFloorSqrt_proven n.toNat
  have hn : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg w0
  rw [hn] at hr
  left
  refine ⟨(r : Int) ^ 2, n, by simp [hr, bind, Except.bind, pure, Except.pure, Functor.map, Except.map], rfl, ?_⟩
  have : ((r * r : Nat) : Int) ≤ ((n.toNat : Nat) : Int) := by exact_mod_cast h1
  rw [hn] at this; push_cast at this; simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using this

/-- contract-builtins-math:isqrt-square-upper. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathIsqrtSquareUpper : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (0 : Int))),
    Tharkun.Adapter.RelAgree (· < ·) (pure (n) : Py _) (do pure ((((← ((fun r : Nat => (r : Int)) <$> PyLean.MathInt.isqrt n)) + (1 : Int)) ^ (2 : Nat))))

theorem contractBuiltinsMathIsqrtSquareUpper_proven : ContractBuiltinsMathIsqrtSquareUpper := by
  intro n w0
  obtain ⟨r, hr, _, h2⟩ := PyLean.MathInt.isqrtFloorSqrt_proven n.toNat
  have hn : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg w0
  rw [hn] at hr
  left
  refine ⟨n, ((r : Int) + 1) ^ 2, rfl, by simp [hr, bind, Except.bind, pure, Except.pure, Functor.map, Except.map], ?_⟩
  have : ((n.toNat : Nat) : Int) < (((r + 1) * (r + 1) : Nat) : Int) := by exact_mod_cast h2
  rw [hn] at this; push_cast at this; simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using this

/-- contract-builtins-math:lcm-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathLcmNonneg : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do MathInt.lcm [a, b]) (pure ((0 : Int)) : Py _)

theorem contractBuiltinsMathLcmNonneg_proven : ContractBuiltinsMathLcmNonneg := by
  intro a b
  exact Or.inl ⟨_, 0, MathInt.lcmGeneral_proven [a,b], rfl, by omega⟩

/-- contract-builtins-math:lcm-zero. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathLcmZero : Prop :=
  ∀ (a : Int),
    Tharkun.Adapter.Agree (do MathInt.lcm [a, (0 : Int)]) (pure ((0 : Int)) : Py _)

theorem contractBuiltinsMathLcmZero_proven : ContractBuiltinsMathLcmZero := by
  intro a
  left
  refine ⟨0, ?_, rfl⟩
  rw [MathInt.lcmGeneral_proven [a,0]]
  simp

/-- contract-builtins-math:perm-one-k. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathPermOneK : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (0 : Int))),
    Tharkun.Adapter.Agree (do ((fun r : Nat => (r : Int)) <$> MathInt.perm n (some (1 : Int)))) (pure (n) : Py _)

theorem contractBuiltinsMathPermOneK_proven : ContractBuiltinsMathPermOneK := by
  intro n w0
  by_cases hn : n = 0
  · subst n; exact Or.inl ⟨0, rfl, rfl⟩
  have h := (MathInt.permFormula_proven n 1 (by decide) (by omega)).1 (by decide)
  rw [show (n - 1).toNat = n.toNat - 1 by omega, ← MathInt.descFact_eq_div _ _ (by omega)] at h
  left; refine ⟨n, ?_, rfl⟩
  simp [h, Functor.map, Except.map, MathInt.descFact, Int.toNat_of_nonneg w0]

/-- contract-builtins-math:perm-zero-k. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathPermZeroK : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (0 : Int))),
    Tharkun.Adapter.Agree (do ((fun r : Nat => (r : Int)) <$> MathInt.perm n (some (0 : Int)))) (pure ((1 : Int)) : Py _)

theorem contractBuiltinsMathPermZeroK_proven : ContractBuiltinsMathPermZeroK := by
  intro n w0
  have h := (MathInt.permFormula_proven n 0 (by decide) w0).1 (by omega)
  left
  refine ⟨1, ?_, rfl⟩
  rw [h]
  have hf := MathInt.fact_pos n.toNat
  simp [Functor.map, Except.map, MathInt.fact, Nat.div_self hf]

/-- contract-builtins-math:trunc-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMathTruncInt : Prop :=
  ∀ (n : Int),
    Tharkun.Adapter.Agree (do (do match ← MathInt.math_trunc (.int n) with | .int n => pure n | _ => throw PyExc.modelFuel)) (pure (n) : Py _)

theorem contractBuiltinsMathTruncInt_proven : ContractBuiltinsMathTruncInt := by
  intro n
  exact Or.inl ⟨n, rfl, rfl⟩

end PyLean.Tharkun
