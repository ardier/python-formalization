import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-itertools-more:repeat-length-str. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractItertoolsMoreRepeatLengthStr : Prop :=
  ∀ (x : Seq) (n : Int) (h_x0 : ∀ _cp ∈ x, _cp ≤ 0x10FFFF) (h_x1 : (x.length : Int) < ssizeMax) (g0 : ssizeMin ≤ n ∧ n ≤ ssizeMax ∧ ((max 0 n + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← TypedSort.materialize (← TypedSort.repeatStream x n))))) (pure ((BuiltinCmp.maximum (0 : Int) n [])) : Py _)

theorem contractItertoolsMoreRepeatLengthStr_proven : ContractItertoolsMoreRepeatLengthStr := by
  intro x n h_x0 h_x1 g0
  have len : ((List.replicate n.toNat x).length : Int) = max 0 n := by
    rw [List.length_replicate]; omega
  have count : Itertools.InSsize n := ⟨g0.1, g0.2.1⟩
  have hs := TypedSort.listValues_proven _ (List.replicate n.toNat x)
    (by rw [len]; unfold ssizeMax at *; omega)
  rw [TypedSort.expected, len, ite_eq_left g0.2.2] at hs
  left; refine ⟨max 0 n, ?_, by rw [BuiltinCmp.extrema_proven.1]; rfl⟩
  simp only [(TypedSort.repeatValues_proven _ x n), ite_eq_left count, hs, id, bind, Except.bind,
    pure, Except.pure, BytesObj.Seq.listLength, len]

end PyLean.Tharkun
