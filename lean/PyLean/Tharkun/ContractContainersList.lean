import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-containers-list:copy-element-is-shared. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractContainersListCopyElementIsShared : Prop :=
  ∀ (xs : List Int) (i : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (i ≥ (0 : Int))) (w1 : (i < (BytesObj.Seq.listLength xs))),
    Tharkun.Adapter.Agree (do pure (decide ((← Sequences.listGetItem ((BytesObj.Seq.listSliceLH xs 0 xs.length).items) i) = (← Sequences.listGetItem xs i)))) (pure (true) : Py _)

theorem contractContainersListCopyElementIsShared_proven : ContractContainersListCopyElementIsShared := by
  intro xs i h_xs0 w0 w1
  unfold BytesObj.Seq.listLength at w1
  have hc : (BytesObj.Seq.listSliceLH xs 0 xs.length).items = xs := by
    simp [BytesObj.Seq.listSliceLH, BytesObj.Seq.LObj.prealloc, show xs.length ≠ 0 by omega]
  have hs : Sequences.subIndex i = .ok i := by
    unfold Sequences.subIndex Sequences.asSsizeExc
    rw [ite_eq_left ⟨Int.le_trans (by decide : ssizeMin ≤ 0) w0, by omega⟩]
  left; refine ⟨true, ?_, rfl⟩
  simp [hc, Sequences.listGetItem, hs, Sequences.validIndex, w0, w1, show ¬i < 0 by omega,
    bind, Except.bind, pure, Except.pure]

/-- contract-containers-list:count-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractContainersListCountNonneg : Prop :=
  ∀ (xs : List Int) (x : Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    Sequences.listCountBy (· == ·) xs x ≥ (0 : Int)

theorem contractContainersListCountNonneg_proven : ContractContainersListCountNonneg := by
  intro xs x h_xs0
  unfold Sequences.listCountBy
  omega

/-- contract-containers-list:index-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractContainersListIndexNonneg : Prop :=
  ∀ (xs : List Int) (x : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (do BuiltinCmp.member xs x) = Except.ok true),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do Sequences.listIndexBy (· == ·) xs x none none) (pure ((0 : Int)) : Py _)

theorem contractContainersListIndexNonneg_proven : ContractContainersListIndexNonneg := by
  intro xs x h_xs0 w0
  rw [(BuiltinCmp.membership_proven _ xs x).1] at w0
  have hm : x ∈ xs := by simpa only [Except.ok.injEq, decide_eq_true_eq] using w0
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hm
  have hs := Sequences.listIndexLoop_spec (· == ·) xs x ssizeMax (xs.length + 1) 0 (by omega) (by omega)
  have h0 : Sequences.sliceIndex 0 = 0 := by decide
  have hmax : Sequences.sliceIndex ssizeMax = ssizeMax := by decide
  simp only [Sequences.listIndexBy, Option.getD, h0, hmax, show ¬ (ssizeMax < 0) by decide,
    show ¬ ((0 : Int) < 0) by decide, ite_false]
  generalize Sequences.listIndexLoop _ xs x ssizeMax 0 (xs.length + 1) = r at *
  cases r with
  | none =>
    have bad := hs i (by omega) (by omega) (by omega) (by omega)
    simp [Sequences.ix, List.getD, List.getElem?_eq_getElem hi, hx] at bad
  | some j =>
    left; refine ⟨j, _, rfl, rfl, ?_⟩
    exact hs.2.2.1

end PyLean.Tharkun
