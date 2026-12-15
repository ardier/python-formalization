import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- dict-effects:or-length-bound. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def DictEffectsOrLengthBound : Prop :=
  ∀ {K V : Type} [DecidableEq K] (P : DictSet.Proto K (DictSet.PyDict K V)) (hf : K → Int) (eqv : K → K → Bool) (honest : DictSet.Honest P hf eqv) (d : DictSet.PyDict K V) (e : DictSet.PyDict K V) (h_d0 : d.frozen = false) (h_d1 : DictSet.DictInv hf eqv P.isStr d) (h_e0 : e.frozen = false) (h_e1 : DictSet.DictInv hf eqv P.isStr e) (g0 : (d.used + e.used) * 3 ≤ 2^63),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do pure (((← CollectionLengths.union P d e).used : Int))) (pure (((d.used : Int) + (e.used : Int))) : Py _)

theorem dictEffectsOrLengthBound_proven : DictEffectsOrLengthBound := by
  intro K V _ P hf eqv honest d e h_d0 h_d1 h_e0 h_e1 g0
  obtain ⟨r, hr, size, _⟩ :=
    CollectionLengths.unionLength_proven K V P hf eqv honest d e h_d1 h_e1 h_d0 g0
  left; refine ⟨(r.used : Int), (d.used : Int) + e.used, ?_, rfl, by omega⟩
  simp only [hr, bind, Except.bind, pure, Except.pure]

end PyLean.Tharkun
