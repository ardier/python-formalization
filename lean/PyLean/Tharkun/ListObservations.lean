import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open Adapter RangeSlice BytesObj.Seq
open PyLean.StrSearch (Seq)
set_option maxRecDepth 8192

private theorem slotRead {α : Type} [Inhabited α] (xs : List α) (i : Int)
    (bound : (xs.length : Int) < ssizeMax) (lo : 0 ≤ i) (hi : i < xs.length) :
    Sequences.listGetItem xs i = .ok (xs[i.toNat]'(by omega)) := by
  have hs : Sequences.subIndex i = .ok i := by
    unfold Sequences.subIndex Sequences.asSsizeExc
    rw [ite_eq_left ⟨Int.le_trans (by decide : ssizeMin ≤ 0) lo, by omega⟩]
  simp [Sequences.listGetItem, hs, Sequences.validIndex, lo, hi, show ¬i < 0 by omega,
    bind, Except.bind, pure, Except.pure]
  exact (show Sequences.ix xs i = xs[i.toNat]'(by omega) from by
    simpa [Int.toNat_of_nonneg lo] using Sequences.ix_getElem xs i.toNat (by omega))

private theorem reversedSlots (xs : List Int) :
    (listReverse (.prealloc xs)).items = xs.reverse := by
  unfold listReverse
  simp only [prealloc_items]
  split
  · exact (reverseLoop_eq xs.length [] xs [] (by omega)).trans (by simp)
  · cases xs with
    | nil => rfl
    | cons x tail =>
      cases tail with
      | nil => rfl
      | cons => simp at *

private def clip (n x : Int) : Int := if x < 0 then max (n + x) 0 else min x n

private theorem adjust (n x : Int) (hn : 0 ≤ n) (hn' : n < ssizeMax) :
    adjustOne (clampSsize x) n 1 = clip n x := by
  unfold clampSsize clip adjustOne
  have : ssizeMin < -ssizeMax := by decide
  grind

private theorem sliceSize {α : Type} (xs : List α) (a b : Int) (h : (xs.length : Int) < ssizeMax) :
    ∃ ys, (LObj.items <$> listGetSlice xs ⟨some a, some b, none⟩) = .ok ys ∧
      (ys.length : Int) = max 0 (clip xs.length b - clip xs.length a) := by
  have bounds (x : Int) : 0 ≤ clip xs.length x ∧ clip xs.length x ≤ xs.length := by
    unfold clip
    split <;> omega
  have := bounds a
  have := bounds b
  simp only [listGetSlice, sliceUnpack, bind, Except.bind, pure, Except.pure, listSliceWrap,
    adjustIndices, adjust _ _ (by omega) h, show ¬(1 : Int) < 0 by decide, ↓reduceIte,
    Int.tdiv_one, Functor.map, Except.map]
  by_cases hab : clip xs.length a < clip xs.length b
  · simp [hab, listSliceLH, show ¬clip xs.length b - clip xs.length a ≤ 0 by omega, prealloc_items]
    omega
  · simp [hab, LObj.empty]
    omega

private theorem smaller (a b : Int) : BuiltinCmp.scan false a [b] = min a b := by
  simp only [BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> omega

/-- list-effects:reverse-mirror-reference -/
def ListEffectsReverseMirrorReference : Prop :=
  ∀ (xs : List Int) (k : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (k ≥ (0 : Int))) (w1 : (k < (BytesObj.Seq.listLength xs))),
    Tharkun.Adapter.Agree (do pure (decide ((← Sequences.listGetItem ((BytesObj.Seq.listReverse (.prealloc xs)).items) k) = (← Sequences.listGetItem xs (((BytesObj.Seq.listLength xs) - (1 : Int)) - k))))) (pure (true) : Py _)

theorem listEffectsReverseMirrorReference_proven : ListEffectsReverseMirrorReference := by
  intro xs k h lo hi
  unfold listLength at hi ⊢
  rw [reversedSlots, slotRead xs.reverse k (by rw [List.length_reverse]; exact h) lo (by rw [List.length_reverse]; exact hi),
    slotRead xs _ h (by omega) (by omega)]
  simp only [bind, Except.bind, pure, Except.pure, List.getElem_reverse]
  left
  refine ⟨true, ?_, rfl⟩
  simp [show (xs.length - 1 - k.toNat) = ((xs.length : Int) - 1 - k).toNat by omega]

/-- list:list-getitem-slice-empty -/
def ListListGetitemSliceEmpty : Prop :=
  ∀ {α : Type} (xs : List α) (k : Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (k, k).1, some (k, k).2, none⟩))))) (pure ((0 : Int)) : Py _)

theorem listListGetitemSliceEmpty_proven : ListListGetitemSliceEmpty := by
  intro α xs k h
  obtain ⟨ys, eq, size⟩ := sliceSize xs k k h
  rw [eq]
  refine Or.inl ⟨0, ?_, rfl⟩
  simp [listLength, size]

/-- list:list-getitem-slice-length-bound -/
def ListListGetitemSliceLengthBound : Prop :=
  ∀ {α : Type} (xs : List α) (a : Int) (b : Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do pure ((BytesObj.Seq.listLength (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (a, b).1, some (a, b).2, none⟩))))) (pure ((BytesObj.Seq.listLength xs)) : Py _)

theorem listListGetitemSliceLengthBound_proven : ListListGetitemSliceLengthBound := by
  intro α xs a b h
  obtain ⟨ys, eq, size⟩ := sliceSize xs a b h
  rw [eq]
  refine Or.inl ⟨_, _, rfl, rfl, ?_⟩
  unfold listLength
  rw [size]
  unfold clip
  split <;> split <;> omega

/-- seq-cardinality:slice-length-q1-list -/
def SeqCardinalitySliceLengthQ1List : Prop :=
  ∀ {α : Type} (xs : List α) (a : Int) (b : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (a ≥ (0 : Int))) (w1 : (b ≥ (0 : Int))),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (a, b).1, some (a, b).2, none⟩))))) (pure ((BuiltinCmp.maximum (0 : Int) ((BuiltinCmp.scan false b [(BytesObj.Seq.listLength xs)]) - (BuiltinCmp.scan false a [(BytesObj.Seq.listLength xs)])) [])) : Py _)

theorem seqCardinalitySliceLengthQ1List_proven : SeqCardinalitySliceLengthQ1List := by
  intro α xs a b h ha hb
  obtain ⟨ys, eq, size⟩ := sliceSize xs a b h
  rw [eq]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp only [BuiltinCmp.extrema_proven.1, smaller, BuiltinSeq.objectSize, listLength, pure,
    Except.pure, Except.ok.injEq] at *
  unfold clip at size
  repeat' split at size
  all_goals omega

/-- seq-cardinality:slice-length-q2-list -/
def SeqCardinalitySliceLengthQ2List : Prop :=
  ∀ {α : Type} (xs : List α) (a : Int) (b : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (a ≥ (0 : Int))) (w1 : (b < (0 : Int))),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (a, b).1, some (a, b).2, none⟩))))) (pure ((BuiltinCmp.maximum (0 : Int) ((BuiltinCmp.scan false (BuiltinCmp.maximum ((BytesObj.Seq.listLength xs) + b) (0 : Int) []) [(BytesObj.Seq.listLength xs)]) - (BuiltinCmp.scan false a [(BytesObj.Seq.listLength xs)])) [])) : Py _)

theorem seqCardinalitySliceLengthQ2List_proven : SeqCardinalitySliceLengthQ2List := by
  intro α xs a b h ha hb
  obtain ⟨ys, eq, size⟩ := sliceSize xs a b h
  rw [eq]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp only [BuiltinCmp.extrema_proven.1, smaller, BuiltinSeq.objectSize, listLength, pure,
    Except.pure, Except.ok.injEq] at *
  unfold clip at size
  repeat' split at size
  all_goals omega

/-- seq-cardinality:slice-length-q3-list -/
def SeqCardinalitySliceLengthQ3List : Prop :=
  ∀ {α : Type} (xs : List α) (a : Int) (b : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (a < (0 : Int))) (w1 : (b ≥ (0 : Int))),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (a, b).1, some (a, b).2, none⟩))))) (pure ((BuiltinCmp.maximum (0 : Int) ((BuiltinCmp.scan false b [(BytesObj.Seq.listLength xs)]) - (BuiltinCmp.scan false (BuiltinCmp.maximum ((BytesObj.Seq.listLength xs) + a) (0 : Int) []) [(BytesObj.Seq.listLength xs)])) [])) : Py _)

theorem seqCardinalitySliceLengthQ3List_proven : SeqCardinalitySliceLengthQ3List := by
  intro α xs a b h ha hb
  obtain ⟨ys, eq, size⟩ := sliceSize xs a b h
  rw [eq]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp only [BuiltinCmp.extrema_proven.1, smaller, BuiltinSeq.objectSize, listLength, pure,
    Except.pure, Except.ok.injEq] at *
  unfold clip at size
  repeat' split at size
  all_goals omega

/-- seq-cardinality:slice-length-q4-list -/
def SeqCardinalitySliceLengthQ4List : Prop :=
  ∀ {α : Type} (xs : List α) (a : Int) (b : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (a < (0 : Int))) (w1 : (b < (0 : Int))),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (a, b).1, some (a, b).2, none⟩))))) (pure ((BuiltinCmp.maximum (0 : Int) ((BuiltinCmp.scan false (BuiltinCmp.maximum ((BytesObj.Seq.listLength xs) + b) (0 : Int) []) [(BytesObj.Seq.listLength xs)]) - (BuiltinCmp.scan false (BuiltinCmp.maximum ((BytesObj.Seq.listLength xs) + a) (0 : Int) []) [(BytesObj.Seq.listLength xs)])) [])) : Py _)

theorem seqCardinalitySliceLengthQ4List_proven : SeqCardinalitySliceLengthQ4List := by
  intro α xs a b h ha hb
  obtain ⟨ys, eq, size⟩ := sliceSize xs a b h
  rw [eq]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp only [BuiltinCmp.extrema_proven.1, smaller, BuiltinSeq.objectSize, listLength, pure,
    Except.pure, Except.ok.injEq] at *
  unfold clip at size
  repeat' split at size
  all_goals omega

/-- seq-terms:copy-eq -/
def SeqTermsCopyEq : Prop :=
  ∀ {α : Type} (xs : List α) (h_xs0 : (xs.length : Int) < ssizeMax),
    (BytesObj.Seq.listSliceLH xs 0 xs.length).items = xs

theorem seqTermsCopyEq_proven : SeqTermsCopyEq := by
  intro α xs _
  rw [listSliceLH_all]

/-- seq-terms:copy-eq-int -/
def SeqTermsCopyEqInt : Prop :=
  ∀ (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    (BytesObj.Seq.listSliceLH xs 0 xs.length).items = xs

theorem seqTermsCopyEqInt_proven : SeqTermsCopyEqInt := by
  intro xs _
  rw [listSliceLH_all]

/-- seq-terms:copy-eq-str -/
def SeqTermsCopyEqStr : Prop :=
  ∀ (xs : List Seq) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF),
    (BytesObj.Seq.listSliceLH xs 0 xs.length).items = xs

theorem seqTermsCopyEqStr_proven : SeqTermsCopyEqStr := by
  intro xs _ _
  rw [listSliceLH_all]

/-- seq-terms:copy-get-int -/
def SeqTermsCopyGetInt : Prop :=
  ∀ (i : Int) (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (i ≥ (0 : Int))) (w1 : (i < (BuiltinSeq.objectSize (.list xs)))),
    Tharkun.Adapter.Agree (do Sequences.listGetItem ((BytesObj.Seq.listSliceLH xs 0 xs.length).items) i) (do Sequences.listGetItem xs i)

theorem seqTermsCopyGetInt_proven : SeqTermsCopyGetInt := by
  intro i xs h lo hi
  simp only [BuiltinSeq.objectSize, listLength] at hi
  rw [listSliceLH_all, slotRead xs i h lo hi]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- seq-terms:copy-get-str -/
def SeqTermsCopyGetStr : Prop :=
  ∀ (i : Int) (xs : List Seq) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF) (w0 : (i ≥ (0 : Int))) (w1 : (i < (BytesObj.Seq.listLength xs))),
    Tharkun.Adapter.Agree (do Sequences.listGetItem ((BytesObj.Seq.listSliceLH xs 0 xs.length).items) i) (do Sequences.listGetItem xs i)

theorem seqTermsCopyGetStr_proven : SeqTermsCopyGetStr := by
  intro i xs h _ lo hi
  simp only [BuiltinSeq.objectSize, listLength] at hi
  rw [listSliceLH_all, slotRead xs i h lo hi]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- seq-terms:copy-length-int -/
def SeqTermsCopyLengthInt : Prop :=
  ∀ (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.list ((BytesObj.Seq.listSliceLH xs 0 xs.length).items))) = (BuiltinSeq.objectSize (.list xs))

theorem seqTermsCopyLengthInt_proven : SeqTermsCopyLengthInt := by
  intro xs _
  rw [listSliceLH_all]

/-- seq-terms:copy-length-str -/
def SeqTermsCopyLengthStr : Prop :=
  ∀ (xs : List Seq) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF),
    (BytesObj.Seq.listLength ((BytesObj.Seq.listSliceLH xs 0 xs.length).items)) = (BytesObj.Seq.listLength xs)

theorem seqTermsCopyLengthStr_proven : SeqTermsCopyLengthStr := by
  intro xs _ _
  rw [listSliceLH_all]

/-- seq-terms:slice-length-int -/
def SeqTermsSliceLengthInt : Prop :=
  ∀ (hi : Int) (lo : Int) (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (lo ≥ (0 : Int))) (w1 : (lo ≤ hi)) (w2 : (hi ≤ (BuiltinSeq.objectSize (.list xs)))),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.list (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (lo, hi).1, some (lo, hi).2, none⟩)))))) (pure ((hi - lo)) : Py _)

theorem seqTermsSliceLengthInt_proven : SeqTermsSliceLengthInt := by
  intro b a xs h ha hb hc
  obtain ⟨ys, eq, size⟩ := sliceSize xs a b h
  rw [eq]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp only [BuiltinCmp.extrema_proven.1, smaller, BuiltinSeq.objectSize, listLength, pure,
    Except.pure, Except.ok.injEq] at *
  unfold clip at size
  repeat' split at size
  all_goals omega

/-- seq-terms:slice-length-str -/
def SeqTermsSliceLengthStr : Prop :=
  ∀ (hi : Int) (lo : Int) (xs : List Seq) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF) (w0 : (lo ≥ (0 : Int))) (w1 : (lo ≤ hi)) (w2 : (hi ≤ (BytesObj.Seq.listLength xs))),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (lo, hi).1, some (lo, hi).2, none⟩))))) (pure ((hi - lo)) : Py _)

theorem seqTermsSliceLengthStr_proven : SeqTermsSliceLengthStr := by
  intro b a xs h _ ha hb hc
  obtain ⟨ys, eq, size⟩ := sliceSize xs a b h
  rw [eq]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp only [BuiltinCmp.extrema_proven.1, smaller, BuiltinSeq.objectSize, listLength, pure,
    Except.pure, Except.ok.injEq] at *
  unfold clip at size
  repeat' split at size
  all_goals omega

end PyLean.Tharkun
