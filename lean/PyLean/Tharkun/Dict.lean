import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- dict:dict-copy-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def DictDictCopyLength : Prop :=
  ∀ {K V : Type} [DecidableEq K] (P : DictSet.Proto K (DictSet.PyDict K V)) (hf : K → Int) (eqv : K → K → Bool) (honest : DictSet.Honest P hf eqv) (d : DictSet.PyDict K V) (h_d0 : d.frozen = false) (h_d1 : DictSet.DictInv hf eqv P.isStr d) (g0 : d.used * 3 ≤ 2^63),
    Tharkun.Adapter.Agree (do pure (((← DictSet.dictCopyImpl P d (d.ident + 1) true (.dict d)).used : Int))) (pure ((d.used : Int)) : Py _)

theorem dictDictCopyLength_proven : DictDictCopyLength := by
  intro K V _ P hf eqv honest d h_d0 h_d1 g0
  obtain ⟨c, hc, size, _⟩ :=
    CollectionLengths.dictCopyLength_proven K V P hf eqv honest d h_d1 h_d0 g0
  left; refine ⟨(d.used : Int), ?_, rfl⟩
  simp only [hc, bind, Except.bind, pure, Except.pure, size]

end PyLean.Tharkun
