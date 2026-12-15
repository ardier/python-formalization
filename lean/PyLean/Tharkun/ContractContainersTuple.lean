import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-containers-tuple:count-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractContainersTupleCountNonneg : Prop :=
  ∀ (t : List Int) (x : Int) (h_t0 : (t.length : Int) < ssizeMax),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do BytesObj.Seq.tupleCount (⟨fun _ _ => false, fun _ a b => .ok (decide (a = b)), Except.ok, id⟩ : BytesObj.Seq.ElemOps Int Bool) x t 0) (pure ((0 : Int)) : Py _)

theorem contractContainersTupleCountNonneg_proven : ContractContainersTupleCountNonneg := by
  intro t x h_t0
  let E : BytesObj.Seq.ElemOps Int Bool := ⟨fun _ _ => false, fun _ a b => .ok (decide (a = b)), Except.ok, id⟩
  have aux : ∀ (xs : List Int) (c : Int), 0 ≤ c → ∃ k, BytesObj.Seq.tupleCount E x xs c = .ok k ∧ 0 ≤ k := by
    intro xs
    induction xs with
    | nil => exact fun c hc => ⟨c, rfl, hc⟩
    | cons y ys ih =>
      intro c hc
      rw [BytesObj.Seq.tupleCount]
      by_cases h : y = x
      · simpa [E, BytesObj.Seq.richBool, h] using ih (c + 1) (by omega)
      · simpa [E, BytesObj.Seq.richBool, h] using ih c hc
  obtain ⟨k, hk, hn⟩ := aux t 0 (by decide)
  exact Or.inl ⟨k, 0, hk, rfl, hn⟩

/-- contract-containers-tuple:index-below-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractContainersTupleIndexBelowLength : Prop :=
  ∀ (t : List Int) (x : Int) (h_t0 : (t.length : Int) < ssizeMax) (w0 : (do BytesObj.Seq.tupleContains (⟨fun _ _ => false, fun _ a b => .ok (decide (a = b)), Except.ok, id⟩ : BytesObj.Seq.ElemOps Int Bool) x t) = Except.ok true),
    Tharkun.Adapter.RelAgree (· < ·) (do BytesObj.Seq.tupleIndex (⟨fun _ _ => false, fun _ a b => .ok (decide (a = b)), Except.ok, id⟩ : BytesObj.Seq.ElemOps Int Bool) t x none none) (pure ((BytesObj.Seq.tupleLength t)) : Py _)

theorem contractContainersTupleIndexBelowLength_proven : ContractContainersTupleIndexBelowLength := by
  intro t x h_t0 w0
  let E : BytesObj.Seq.ElemOps Int Bool := ⟨fun _ _ => false, fun _ a b => .ok (decide (a = b)), Except.ok, id⟩
  have aux : ∀ (xs : List Int) (i : Int), BytesObj.Seq.tupleContains E x xs = .ok true →
      ∃ j, BytesObj.Seq.tupleIndexLoop E x (i + xs.length) xs i = .ok (some j) ∧ i ≤ j ∧ j < i + xs.length := by
    intro xs
    induction xs with
    | nil => intro i h; cases h
    | cons y ys ih =>
      intro i hm
      by_cases he : y = x
      · refine ⟨i, ?_, by omega, by simp; omega⟩
        simp [BytesObj.Seq.tupleIndexLoop, E, BytesObj.Seq.richBool, he]; omega
      · have ht : BytesObj.Seq.tupleContains E x ys = .ok true := by
          simpa [BytesObj.Seq.tupleContains, E, BytesObj.Seq.richBool, he] using hm
        obtain ⟨j, hj, lo, hi⟩ := ih (i + 1) ht
        refine ⟨j, ?_, by omega, by simp; omega⟩
        rw [BytesObj.Seq.tupleIndexLoop, ite_eq_left (by simp; omega)]
        rw [show i + ((y :: ys).length : Int) = i + 1 + ys.length by simp; omega]
        simpa [E, BytesObj.Seq.richBool, he] using hj
  obtain ⟨j, hj, lo, hi⟩ := aux t 0 w0
  rw [Int.zero_add] at hj hi
  have hb : BytesObj.Seq.tupleIndexBounds t.length none none = (0, (t.length : Int)) := by
    simp [BytesObj.Seq.tupleIndexBounds, show Sequences.sliceIndex 0 = 0 by decide,
      show Sequences.sliceIndex ssizeMax = ssizeMax by decide, show ¬ ssizeMax < 0 by decide, h_t0]
  have hidx : BytesObj.Seq.tupleIndex E t x none none = .ok j := by
    simp [BytesObj.Seq.tupleIndex, hb, hj]
  exact Or.inl ⟨j, (t.length : Int), hidx, rfl, hi⟩

/-- contract-containers-tuple:index-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractContainersTupleIndexNonneg : Prop :=
  ∀ (t : List Int) (x : Int) (h_t0 : (t.length : Int) < ssizeMax) (w0 : (do BytesObj.Seq.tupleContains (⟨fun _ _ => false, fun _ a b => .ok (decide (a = b)), Except.ok, id⟩ : BytesObj.Seq.ElemOps Int Bool) x t) = Except.ok true),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do BytesObj.Seq.tupleIndex (⟨fun _ _ => false, fun _ a b => .ok (decide (a = b)), Except.ok, id⟩ : BytesObj.Seq.ElemOps Int Bool) t x none none) (pure ((0 : Int)) : Py _)

theorem contractContainersTupleIndexNonneg_proven : ContractContainersTupleIndexNonneg := by
  intro t x h_t0 w0
  let E : BytesObj.Seq.ElemOps Int Bool := ⟨fun _ _ => false, fun _ a b => .ok (decide (a = b)), Except.ok, id⟩
  have aux : ∀ (xs : List Int) (i : Int), BytesObj.Seq.tupleContains E x xs = .ok true →
      ∃ j, BytesObj.Seq.tupleIndexLoop E x (i + xs.length) xs i = .ok (some j) ∧ i ≤ j ∧ j < i + xs.length := by
    intro xs
    induction xs with
    | nil => intro i h; cases h
    | cons y ys ih =>
      intro i hm
      by_cases he : y = x
      · refine ⟨i, ?_, by omega, by simp; omega⟩
        simp [BytesObj.Seq.tupleIndexLoop, E, BytesObj.Seq.richBool, he]; omega
      · have ht : BytesObj.Seq.tupleContains E x ys = .ok true := by
          simpa [BytesObj.Seq.tupleContains, E, BytesObj.Seq.richBool, he] using hm
        obtain ⟨j, hj, lo, hi⟩ := ih (i + 1) ht
        refine ⟨j, ?_, by omega, by simp; omega⟩
        rw [BytesObj.Seq.tupleIndexLoop, ite_eq_left (by simp; omega)]
        rw [show i + ((y :: ys).length : Int) = i + 1 + ys.length by simp; omega]
        simpa [E, BytesObj.Seq.richBool, he] using hj
  obtain ⟨j, hj, lo, hi⟩ := aux t 0 w0
  rw [Int.zero_add] at hj hi
  have hb : BytesObj.Seq.tupleIndexBounds t.length none none = (0, (t.length : Int)) := by
    simp [BytesObj.Seq.tupleIndexBounds, show Sequences.sliceIndex 0 = 0 by decide,
      show Sequences.sliceIndex ssizeMax = ssizeMax by decide, show ¬ ssizeMax < 0 by decide, h_t0]
  have hidx : BytesObj.Seq.tupleIndex E t x none none = .ok j := by
    simp [BytesObj.Seq.tupleIndex, hb, hj]
  exact Or.inl ⟨j, 0, hidx, rfl, lo⟩

end PyLean.Tharkun
