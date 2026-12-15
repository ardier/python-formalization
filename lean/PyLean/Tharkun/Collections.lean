import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- collections:deque-append-length-lower. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequeAppendLengthLower : Prop :=
  ∀ (dq : Sequences.Deque Int) (x : Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax),
    Sequences.Deque.len (Sequences.Deque.append dq x) ≥ Sequences.Deque.len dq

theorem collectionsDequeAppendLengthLower_proven : CollectionsDequeAppendLengthLower := by
  intro dq x h_dq0 h_dq1
  have h := (Sequences.Deque.append_spec dq x h_dq0).2.1
  have hm := h_dq0.2
  unfold Sequences.Deque.MaxOk Sequences.Deque.size at hm
  simp only [Sequences.Deque.len, Sequences.Deque.size, h, Sequences.keepLast]
  split <;> simp only [List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil] <;> omega

/-- collections:deque-append-length-upper. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequeAppendLengthUpper : Prop :=
  ∀ (dq : Sequences.Deque Int) (x : Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax),
    Sequences.Deque.len (Sequences.Deque.append dq x) ≤ ((Sequences.Deque.len dq) + (1 : Int))

theorem collectionsDequeAppendLengthUpper_proven : CollectionsDequeAppendLengthUpper := by
  intro dq x h_dq0 h_dq1
  have h := (Sequences.Deque.append_spec dq x h_dq0).2.1
  have hm := h_dq0.2
  unfold Sequences.Deque.MaxOk Sequences.Deque.size at hm
  simp only [Sequences.Deque.len, Sequences.Deque.size, h, Sequences.keepLast]
  split <;> simp only [List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil] <;> omega

/-- collections:deque-append-right-end. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequeAppendRightEnd : Prop :=
  ∀ (dq : Sequences.Deque Int) (x : Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax) (w0 : ((Sequences.Deque.getMaxlen dq) ≠ some (0 : Int))),
    Tharkun.Adapter.Agree (do pure (decide ((← Sequences.Deque.getitem (Sequences.Deque.append dq x) (-1 : Int)) = x))) (pure (true) : Py _)

theorem collectionsDequeAppendRightEnd_proven : CollectionsDequeAppendRightEnd := by
  intro dq x h_dq0 h_dq1 w0
  obtain ⟨hw, he, _⟩ := Sequences.Deque.append_spec dq x h_dq0
  have hn : dq.maxlen ≠ 0 := by intro h; simp [Sequences.Deque.getMaxlen, h] at w0
  left; refine ⟨true, ?_, rfl⟩
  simp only [Sequences.Deque.getitem, show Sequences.subIndex (-1) = .ok (-1) by decide,
    bind, Except.bind, pure, Except.pure, ite_eq_left (by decide : (-1 : Int) < 0)]
  rw [Sequences.Deque.itemC_spec _ hw.1]
  have hl : ∃ ys, (dq.append x).items = ys ++ [x] := by
    rw [he, Sequences.keepLast]
    split
    · exact ⟨_, rfl⟩
    · refine ⟨dq.items.drop ((dq.items ++ [x]).length - dq.maxlen.toNat), ?_⟩
      rw [List.drop_append_of_le_length (by simp; omega)]
  obtain ⟨ys, hy⟩ := hl
  simp only [Sequences.Deque.size, hy, List.length_append, List.length_singleton]
  rw [ite_eq_left (by omega)]
  simp [Sequences.ix, show ((-1 : Int) + (↑ys.length + 1)).toNat = ys.length by omega, List.getD]

/-- collections:deque-appendleft-left-end. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequeAppendleftLeftEnd : Prop :=
  ∀ (dq : Sequences.Deque Int) (x : Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax) (w0 : ((Sequences.Deque.getMaxlen dq) ≠ some (0 : Int))),
    Tharkun.Adapter.Agree (do pure (decide ((← Sequences.Deque.getitem (Sequences.Deque.appendleft dq x) (0 : Int)) = x))) (pure (true) : Py _)

theorem collectionsDequeAppendleftLeftEnd_proven : CollectionsDequeAppendleftLeftEnd := by
  intro dq x h_dq0 h_dq1 w0
  obtain ⟨hw, he, _⟩ := Sequences.Deque.appendleft_spec dq x h_dq0
  have hn : dq.maxlen ≠ 0 := by intro h; simp [Sequences.Deque.getMaxlen, h] at w0
  left; refine ⟨true, ?_, rfl⟩
  simp only [Sequences.Deque.getitem, show Sequences.subIndex 0 = .ok 0 by decide,
    bind, Except.bind, pure, Except.pure, ite_eq_right (by decide : ¬(0 : Int) < 0)]
  rw [Sequences.Deque.itemC_spec _ hw.1]
  have hl : ∃ ys, (dq.appendleft x).items = x :: ys := by
    rw [he, Sequences.keepFirst]
    split
    · exact ⟨_, rfl⟩
    · have h : 0 < dq.maxlen.toNat := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
      rw [hk]; exact ⟨_, rfl⟩
  obtain ⟨ys, hy⟩ := hl
  simp [Sequences.Deque.size, hy, Sequences.ix]

/-- collections:deque-appendleft-length-lower. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequeAppendleftLengthLower : Prop :=
  ∀ (dq : Sequences.Deque Int) (x : Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax),
    Sequences.Deque.len (Sequences.Deque.appendleft dq x) ≥ Sequences.Deque.len dq

theorem collectionsDequeAppendleftLengthLower_proven : CollectionsDequeAppendleftLengthLower := by
  intro dq x h_dq0 h_dq1
  have h := (Sequences.Deque.appendleft_spec dq x h_dq0).2.1
  have hm := h_dq0.2
  unfold Sequences.Deque.MaxOk Sequences.Deque.size at hm
  simp only [Sequences.Deque.len, Sequences.Deque.size, h, Sequences.keepFirst]
  split <;> simp only [List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil] <;> omega

/-- collections:deque-appendleft-length-upper. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequeAppendleftLengthUpper : Prop :=
  ∀ (dq : Sequences.Deque Int) (x : Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax),
    Sequences.Deque.len (Sequences.Deque.appendleft dq x) ≤ ((Sequences.Deque.len dq) + (1 : Int))

theorem collectionsDequeAppendleftLengthUpper_proven : CollectionsDequeAppendleftLengthUpper := by
  intro dq x h_dq0 h_dq1
  have h := (Sequences.Deque.appendleft_spec dq x h_dq0).2.1
  have hm := h_dq0.2
  unfold Sequences.Deque.MaxOk Sequences.Deque.size at hm
  simp only [Sequences.Deque.len, Sequences.Deque.size, h, Sequences.keepFirst]
  split <;> simp only [List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil] <;> omega

/-- collections:deque-pop-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequePopLength : Prop :=
  ∀ (dq : Sequences.Deque Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax) (w0 : ((Sequences.Deque.len dq) > (0 : Int))),
    Tharkun.Adapter.Agree (do pure (Sequences.Deque.len (← (Prod.snd <$> Sequences.Deque.pop dq)))) (pure (((Sequences.Deque.len dq) - (1 : Int))) : Py _)

theorem collectionsDequePopLength_proven : CollectionsDequePopLength := by
  intro dq h_dq0 h_dq1 w0
  have hn : dq.items ≠ [] := by
    intro h; simp [Sequences.Deque.len, Sequences.Deque.size, h] at w0
  obtain ⟨d, h, _, eq, _⟩ := Sequences.Deque.pop_wf dq h_dq0 hn
  left; refine ⟨dq.len - 1, ?_, rfl⟩
  simp [h, Sequences.Deque.len, Sequences.Deque.size, eq, Functor.map, Except.map,
    bind, Except.bind, pure, Except.pure] at w0 ⊢
  omega

/-- collections:deque-pop-new-right. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequePopNewRight : Prop :=
  ∀ (dq : Sequences.Deque Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax) (w0 : ((Sequences.Deque.len dq) > (1 : Int))),
    Tharkun.Adapter.Agree (do pure (decide ((← Sequences.Deque.getitem (← (Prod.snd <$> Sequences.Deque.pop dq)) (-1 : Int)) = (← Sequences.Deque.getitem dq (-2 : Int))))) (pure (true) : Py _)

theorem collectionsDequePopNewRight_proven : CollectionsDequePopNewRight := by
  intro dq h_dq0 h_dq1 w0
  simp only [Sequences.Deque.len, Sequences.Deque.size] at w0
  have hn : dq.items ≠ [] := by intro h; simp [h] at w0
  obtain ⟨d, h, hw, he, _⟩ := Sequences.Deque.pop_wf dq h_dq0 hn
  left; refine ⟨true, ?_, rfl⟩
  simp only [h, Functor.map, Except.map, Sequences.Deque.getitem,
    show Sequences.subIndex (-1) = .ok (-1) by decide, show Sequences.subIndex (-2) = .ok (-2) by decide,
    bind, Except.bind, pure, Except.pure, ite_eq_left (by decide : (-1 : Int) < 0), ite_eq_left (by decide : (-2 : Int) < 0)]
  rw [Sequences.Deque.itemC_spec _ hw.1, Sequences.Deque.itemC_spec _ h_dq0.1]
  have hd : d.size = dq.size - 1 := by simp only [Sequences.Deque.size, he, List.length_dropLast]; omega
  have ht : 1 < dq.size := w0
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have heq : -1 + d.size = -2 + dq.size := by omega
  have hi : (-2 + dq.size).toNat < dq.items.length - 1 := by unfold Sequences.Deque.size; omega
  simp [heq, he, Sequences.ix, List.getD, hi, show (-2 + dq.size).toNat < dq.items.length by omega]

/-- collections:deque-popleft-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequePopleftLength : Prop :=
  ∀ (dq : Sequences.Deque Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax) (w0 : ((Sequences.Deque.len dq) > (0 : Int))),
    Tharkun.Adapter.Agree (do pure (Sequences.Deque.len (← (Prod.snd <$> Sequences.Deque.popleft dq)))) (pure (((Sequences.Deque.len dq) - (1 : Int))) : Py _)

theorem collectionsDequePopleftLength_proven : CollectionsDequePopleftLength := by
  intro dq h_dq0 h_dq1 w0
  have hn : dq.items ≠ [] := by
    intro h; simp [Sequences.Deque.len, Sequences.Deque.size, h] at w0
  obtain ⟨d, h, _, eq, _⟩ := Sequences.Deque.popleft_wf dq h_dq0 hn
  left; refine ⟨dq.len - 1, ?_, rfl⟩
  simp [h, Sequences.Deque.len, Sequences.Deque.size, eq, Functor.map, Except.map,
    bind, Except.bind, pure, Except.pure] at w0 ⊢
  omega

/-- collections:deque-popleft-new-left. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def CollectionsDequePopleftNewLeft : Prop :=
  ∀ (dq : Sequences.Deque Int) (h_dq0 : dq.WF) (h_dq1 : (dq.items.length : Int) < ssizeMax) (w0 : ((Sequences.Deque.len dq) > (1 : Int))),
    Tharkun.Adapter.Agree (do pure (decide ((← Sequences.Deque.getitem (← (Prod.snd <$> Sequences.Deque.popleft dq)) (0 : Int)) = (← Sequences.Deque.getitem dq (1 : Int))))) (pure (true) : Py _)

theorem collectionsDequePopleftNewLeft_proven : CollectionsDequePopleftNewLeft := by
  intro dq h_dq0 h_dq1 w0
  simp only [Sequences.Deque.len, Sequences.Deque.size] at w0
  have hn : dq.items ≠ [] := by intro h; simp [h] at w0
  obtain ⟨d, h, hw, he, _⟩ := Sequences.Deque.popleft_wf dq h_dq0 hn
  left; refine ⟨true, ?_, rfl⟩
  simp only [h, Functor.map, Except.map, Sequences.Deque.getitem,
    show Sequences.subIndex 0 = .ok 0 by decide, show Sequences.subIndex 1 = .ok 1 by decide,
    bind, Except.bind, pure, Except.pure]
  rw [Sequences.Deque.itemC_spec _ hw.1, Sequences.Deque.itemC_spec _ h_dq0.1]
  have hd : 0 < d.size := by simp only [Sequences.Deque.size, he, List.length_drop]; omega
  have ht : 1 < dq.size := w0
  simp [hd, ht, he, Sequences.ix, List.getD, show 1 < dq.items.length by omega]

end PyLean.Tharkun
