import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- set:set-copy-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SetSetCopyLength : Prop :=
  ∀ {K : Type} [DecidableEq K] (P : DictSet.Proto K (DictSet.SetObj K)) (hf : K → Int) (eqv : K → K → Bool) (honest : DictSet.HonestSet P hf eqv) (s : DictSet.SetObj K) (h_s0 : s.frozen = false) (h_s1 : DictSet.SetWF hf eqv s) (h_s2 : s.peers = []) (g0 : s.used * 2 < 2^58),
    Tharkun.Adapter.Agree (do pure ((DictSet.setLen (← (DictSet.setCopy P (s.ident + 1) s).1) : Int))) (pure ((DictSet.setLen s : Int)) : Py _)

theorem setSetCopyLength_proven : SetSetCopyLength := by
  intro K _ P hf eqv honest s h_s0 h_s1 h_s2 g0
  obtain ⟨r, hr, size, _⟩ :=
    CollectionLengths.setCopyLength_proven K P hf eqv honest s h_s1 h_s2 g0
  left; refine ⟨(s.used : Int), ?_, rfl⟩
  simp only [hr, bind, Except.bind, pure, Except.pure, DictSet.setLen, size]

end PyLean.Tharkun
