import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- list:list-repeat-length-negative. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ListListRepeatLengthNegative : Prop :=
  ∀ {α : Type} (xs : List α) (n : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (n < (0 : Int))) (g0 : Sequences.repeatCount n = .ok n ∧ (0 < n → (xs.length : Int) ≤ ssizeMax / n ∧ (xs.length : Int) * n ≤ ssizeMax / 8)),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← Sequences.listRepeat xs n)))) (pure ((0 : Int)) : Py _)

theorem listListRepeatLengthNegative_proven : ListListRepeatLengthNegative := by
  intro α xs n h_xs0 w0 g0
  left; refine ⟨0, ?_, rfl⟩
  simp [Sequences.listRepeat, g0.1, show n ≤ 0 by omega, bind, Except.bind, pure, Except.pure,
    BytesObj.Seq.listLength]

/-- list:list-repeat-length-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ListListRepeatLengthNonneg : Prop :=
  ∀ {α : Type} (xs : List α) (n : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (n ≥ (0 : Int))) (g0 : Sequences.repeatCount n = .ok n ∧ (0 < n → (xs.length : Int) ≤ ssizeMax / n ∧ (xs.length : Int) * n ≤ ssizeMax / 8)),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← Sequences.listRepeat xs n)))) (pure (((BytesObj.Seq.listLength xs) * n)) : Py _)

theorem listListRepeatLengthNonneg_proven : ListListRepeatLengthNonneg := by
  intro α xs n h_xs0 w0 g0
  have hlen : ∀ k : Nat, (List.replicate k xs).flatten.length = k * xs.length := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih,
        Nat.succ_mul, Nat.add_comm]
  left; refine ⟨(xs.length : Int) * n, ?_, rfl⟩
  simp only [Sequences.listRepeat, g0.1, bind, Except.bind, pure, Except.pure, BytesObj.Seq.listLength]
  by_cases h : (xs.length : Int) = 0 ∨ n ≤ 0
  · rw [ite_eq_left h]; rcases h with h | h
    · simp [h]
    · simp [show n = 0 by omega]
  · have hf := g0.2 (by omega)
    simp only [h, show ¬ ((xs.length : Int) > ssizeMax / n) by omega,
      show ¬ ((xs.length : Int) * n > ssizeMax / 8) by omega, ite_false, Except.bind,
      hlen, Int.natCast_mul, Int.toNat_of_nonneg w0]
    rw [Int.mul_comm]

end PyLean.Tharkun
