import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-containers-collections:deque-rotate-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractContainersCollectionsDequeRotateLength : Prop :=
  ∀ (dq : Sequences.Deque Int) (n : Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax) (g0 : Sequences.asSsize n = .ok n),
    Tharkun.Adapter.Agree (do pure (Sequences.Deque.len (← Sequences.Deque.rotate dq n))) (pure (Sequences.Deque.len dq) : Py _)

theorem contractContainersCollectionsDequeRotateLength_proven : ContractContainersCollectionsDequeRotateLength := by
  intro dq n h_dq0 h_dq1 g0
  obtain ⟨d, h, _, eq, _⟩ := Sequences.Deque.rotateC_wf dq n h_dq0
  left; refine ⟨dq.len, ?_, rfl⟩
  simp [Sequences.Deque.rotate, g0, h, Sequences.Deque.len, Sequences.Deque.size, eq,
    Sequences.length_rotLi, bind, Except.bind, pure, Except.pure]

end PyLean.Tharkun
