import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-builtins-missing:bin-length-at-least-three. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMissingBinLengthAtLeastThree : Prop :=
  ∀ (n : Int) (g0 : BytesObj.Bytes.mallocFails (UnicodeObj.asciiStructSize + (Nat.toDigits 2 n.natAbs).length + (if n < 0 then 4 else 3)) = false ∧ LongObj.sizeOf' n ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do pure ((BuiltinSeq.objectSize (.str (← ((List.map Char.toNat) <$> LongObj.longFormatBinary (.ofInt n) 2 true)))))) (pure ((3 : Int)) : Py _)

theorem contractBuiltinsMissingBinLengthAtLeastThree_proven : ContractBuiltinsMissingBinLengthAtLeastThree := by
  intro n g0
  have hf := LongObj.longFormatBinary_spec (.ofInt n) 2 true (by decide)
    (LongObj.digitsOf_digits _) (LongObj.normal_digitsOf _) (by
      intro hn
      have : n < 0 := by simpa [LongObj.ofInt_neg_flag] using hn
      rw [LongObj.ofInt_ds, Ne, LongObj.digitsOf_eq_nil]
      omega) (by rw [LongObj.length_ofInt]; exact g0.2)
  rw [hf]
  simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  left; refine ⟨_, _, rfl, rfl, ?_⟩
  have hn := List.length_pos_iff.mpr (Nat.toDigits_ne_nil (b := 2) (n := LongObj.val (LongObj.Long.ofInt n).ds))
  simp only [BuiltinSeq.objectSize, List.length_map, List.length_append, ↓reduceIte, List.length_cons, List.length_nil]
  omega

/-- contract-builtins-missing:bool-is-nonzero. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMissingBoolIsNonzero : Prop :=
  ∀ (n : Int),
    LongObj.longBool (LongObj.Long.ofInt n) = decide (n ≠ (0 : Int))

theorem contractBuiltinsMissingBoolIsNonzero_proven : ContractBuiltinsMissingBoolIsNonzero := by
  intro n
  exact LongObj.longBool_spec n

/-- contract-builtins-missing:chr-length-one. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMissingChrLengthOne : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (0 : Int))) (w1 : (n ≤ (1114111 : Int))),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← Ordinal.builtinChr (.ok n)))))) (pure ((1 : Int)) : Py _)

theorem contractBuiltinsMissingChrLengthOne_proven : ContractBuiltinsMissingChrLengthOne := by
  intro n w0 w1
  have first := Ordinal.character_proven.1 n
  rw [ite_eq_left (And.intro w0 w1)] at first
  left
  exact ⟨1, by rw [first]; rfl, rfl⟩

/-- contract-builtins-missing:ord-of-chr-is-the-codepoint. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsMissingOrdOfChrIsTheCodepoint : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (0 : Int))) (w1 : (n ≤ (1114111 : Int))),
    Tharkun.Adapter.Agree (do Ordinal.builtinOrd (.str (← Ordinal.builtinChr (.ok n)))) (pure (n) : Py _)

theorem contractBuiltinsMissingOrdOfChrIsTheCodepoint_proven : ContractBuiltinsMissingOrdOfChrIsTheCodepoint := by
  intro n w0 w1
  have first := Ordinal.character_proven.1 n
  rw [ite_eq_left (And.intro w0 w1)] at first
  have valid : UnicodeObj.Str.Valid [n.toNat] := by
    intro x hx
    simp only [List.mem_singleton] at hx
    unfold UnicodeObj.maxUnicode
    omega
  left; refine ⟨n, ?_, rfl⟩
  simp only [first, bind, Except.bind, Ordinal.readCode_proven.1 _ valid, Int.toNat_of_nonneg w0]

end PyLean.Tharkun
