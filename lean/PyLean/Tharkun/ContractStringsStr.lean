import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-strings-str:join-length-lower. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractStringsStrJoinLengthLower : Prop :=
  ∀ (sep : Seq) (xs : List Seq) (h_sep0 : ∀ _cp ∈ sep, _cp ≤ 0x10FFFF) (h_sep1 : (sep.length : Int) < ssizeMax) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF) (g0 : (UnicodeObj.joinSize sep.length 0 (xs.map UnicodeObj.JItem.exact) : Int) ≤ ssizeMax),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do pure ((BuiltinSeq.objectSize (.str (← BuiltinSeq.builtinJoin sep xs))))) (pure (((BuiltinSeq.objectSize (.str sep)) * ((BytesObj.Seq.listLength xs) - (1 : Int)))) : Py _)

theorem contractStringsStrJoinLengthLower_proven : ContractStringsStrJoinLengthLower := by
  intro sep xs h_sep0 h_sep1 h_xs0 h_xs1 g0
  rw [BuiltinSeq.joinExact_proven sep xs g0]
  simp only [bind, Except.bind, pure, Except.pure, BuiltinSeq.objectSize, BytesObj.Seq.listLength]
  left; refine ⟨_, _, rfl, rfl, ?_⟩
  cases xs with
  | nil => simp
  | cons x xs =>
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_sub_cancel]
    clear h_xs0 h_xs1 g0
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih =>
      rw [List.intercalate_cons_cons, List.length_append, List.length_append, List.length_cons]
      simp only [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      have := ih y
      omega

/-- contract-strings-str:str-index-lower. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractStringsStrStrIndexLower : Prop :=
  ∀ (s : Seq) (sub : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_sub0 : ∀ _cp ∈ sub, _cp ≤ 0x10FFFF) (h_sub1 : (sub.length : Int) < ssizeMax) (w0 : (BuiltinCmp.contains s sub) = true),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do strIndex s sub none none true) (pure ((0 : Int)) : Py _)

theorem contractStringsStrStrIndexLower_proven : ContractStringsStrStrIndexLower := by
  intro s sub h_s0 h_s1 h_sub0 h_sub1 w0
  rw [(BuiltinCmp.textMembership_proven s sub (by omega)).1, decide_eq_true_eq] at w0
  have he := (findExtreme_proven s sub none none).1
  rw [adjust_default _ (by omega)] at he
  rcases he with ⟨hf, _⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · omega
  rw [strIndex, ← strFind_eq_any, hi, ite_eq_right (by omega)]
  left; refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [BuiltinSeq.objectSize]
  omega

/-- contract-strings-str:str-index-upper. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractStringsStrStrIndexUpper : Prop :=
  ∀ (s : Seq) (sub : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_sub0 : ∀ _cp ∈ sub, _cp ≤ 0x10FFFF) (h_sub1 : (sub.length : Int) < ssizeMax) (w0 : (BuiltinCmp.contains s sub) = true),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do strIndex s sub none none true) (pure (((BuiltinSeq.objectSize (.str s)) - (BuiltinSeq.objectSize (.str sub)))) : Py _)

theorem contractStringsStrStrIndexUpper_proven : ContractStringsStrStrIndexUpper := by
  intro s sub h_s0 h_s1 h_sub0 h_sub1 w0
  rw [(BuiltinCmp.textMembership_proven s sub (by omega)).1, decide_eq_true_eq] at w0
  have he := (findExtreme_proven s sub none none).1
  rw [adjust_default _ (by omega)] at he
  rcases he with ⟨hf, _⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · omega
  rw [strIndex, ← strFind_eq_any, hi, ite_eq_right (by omega)]
  left; refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [BuiltinSeq.objectSize]
  omega

end PyLean.Tharkun
