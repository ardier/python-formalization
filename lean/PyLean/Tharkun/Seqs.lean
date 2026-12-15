import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- seqs:sorted-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqsSortedLength : Prop :=
  ∀ {α : Type} (lt : ListSort.PLt α) (xs : List α) (h_xs0 : (xs.length : Int) < ssizeMax) (g0 : (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8 ∧ (ListSort.listSortImplF lt xs false).2 = none),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← CollectionLengths.sorted lt xs)))) (pure ((BytesObj.Seq.listLength xs)) : Py _)

theorem seqsSortedLength_proven : SeqsSortedLength := by
  intro α lt xs h_xs0 g0
  obtain ⟨perm, result⟩ := CollectionLengths.sortedResult_proven α lt xs g0.1
  have ok := g0.2
  generalize ListSort.listSortImplF lt xs false = pair at perm result ok
  obtain ⟨ys, ex⟩ := pair
  change ex = none at ok
  subst ex
  change ys.Perm xs at perm
  left; refine ⟨(xs.length : Int), ?_, rfl⟩
  simp only [result, bind, Except.bind, pure, Except.pure, BytesObj.Seq.listLength, perm.length_eq]

end PyLean.Tharkun
