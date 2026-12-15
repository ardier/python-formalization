import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-builtins-builtins:len-nonneg-bytes. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsBuiltinsLenNonnegBytes : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp < 256) (h_s1 : (s.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.bytes s)) ≥ (0 : Int)

theorem contractBuiltinsBuiltinsLenNonnegBytes_proven : ContractBuiltinsBuiltinsLenNonnegBytes := by
  intro s h_s0 h_s1
  simp [BuiltinSeq.objectSize]

/-- contract-builtins-builtins:len-nonneg-plain-dict. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsBuiltinsLenNonnegPlainDict : Prop :=
  ∀ (d : DictSet.PyDict Int Int) (h_d0 : (d.used : Int) ≤ ssizeMax),
    (d.used : Int) ≥ (0 : Int)

theorem contractBuiltinsBuiltinsLenNonnegPlainDict_proven : ContractBuiltinsBuiltinsLenNonnegPlainDict := by
  intro d h_d0
  exact Int.ofNat_nonneg d.used

/-- contract-builtins-builtins:len-nonneg-set. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsBuiltinsLenNonnegSet : Prop :=
  ∀ (s : DictSet.SetObj Int) (h_s0 : (s.used : Int) ≤ ssizeMax),
    (DictSet.setLen s : Int) ≥ (0 : Int)

theorem contractBuiltinsBuiltinsLenNonnegSet_proven : ContractBuiltinsBuiltinsLenNonnegSet := by
  intro s h_s0
  exact Int.ofNat_nonneg s.used

/-- contract-builtins-builtins:len-nonneg-str. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsBuiltinsLenNonnegStr : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.str s)) ≥ (0 : Int)

theorem contractBuiltinsBuiltinsLenNonnegStr_proven : ContractBuiltinsBuiltinsLenNonnegStr := by
  intro s h_s0 h_s1
  simp [BuiltinSeq.objectSize]

/-- contract-builtins-builtins:min-at-most-max. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsBuiltinsMinAtMostMax : Prop :=
  ∀ (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.list xs)) > (0 : Int))),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do BuiltinCmp.extreme false xs) (do BuiltinCmp.extreme true xs)

theorem contractBuiltinsBuiltinsMinAtMostMax_proven : ContractBuiltinsBuiltinsMinAtMostMax := by
  intro xs h_xs0 w0
  cases xs with
  | nil => simp [BuiltinSeq.objectSize, BytesObj.Seq.listLength] at w0
  | cons x xs =>
    obtain ⟨lo, hlo, hm, _⟩ := BuiltinCmp.extrema_proven.2.2 false x xs
    obtain ⟨hi, hhi, _, bound⟩ := BuiltinCmp.extrema_proven.2.2 true x xs
    exact Or.inl ⟨lo, hi, hlo, hhi, bound lo hm⟩

/-- contract-builtins-builtins:round-int-identity. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsBuiltinsRoundIntIdentity : Prop :=
  ∀ (n : Int),
    Tharkun.Adapter.Agree (do LongObj.intRound (fun n : Int => .ok (LongObj.Long.ofInt n)) n none) (pure (n) : Py _)

theorem contractBuiltinsBuiltinsRoundIntIdentity_proven : ContractBuiltinsBuiltinsRoundIntIdentity := by
  intro n
  exact Or.inl ⟨n, rfl, rfl⟩

end PyLean.Tharkun
