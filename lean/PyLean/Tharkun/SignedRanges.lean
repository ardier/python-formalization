import PyLean.Tharkun.Model
namespace PyLean.Tharkun
open Adapter RangeSlice
set_option maxRecDepth 8192

private theorem lengthIfFits (a b s : Int) (hs : s ≠ 0)
    (room : ∀ r, rangeNew a b (some s) = Except.ok r → r.length ≤ ssizeMax) :
    (do rangeLength (← rangeNew a b (some s))) = Except.ok (computeRangeLength a b s) := by
  have hr : rangeNew a b (some s) = .ok (makeRangeObject a b s) := by
    simp [rangeNew, validateStep, hs]
  rw [hr]
  simp only [bind, Except.bind, rangeLength, ite_eq_left (room _ hr)]
  rfl

/-- Characterise the first excluded index, including empty ranges. -/
private theorem signedLength (a b s q r : Int) (hs : s ≠ 0)
    (e : MathInt.IsFloorDivmod (a - b) s q r) : computeRangeLength a b s = max (-q) 0 := by
  apply isLen_unique (computeRangeLength_isLen a b s hs)
  obtain ⟨eq, hp, hn⟩ := e
  refine ⟨by omega, fun k hk => ?_⟩
  unfold InSeq
  by_cases pos : 0 < s
  · rw [ite_eq_left pos]
    have := hp pos
    by_cases h : k < -q
    · have hmul := Int.mul_le_mul_of_nonneg_right (show k + q ≤ -1 by omega) (Int.le_of_lt pos)
      rw [Int.add_mul, Int.neg_one_mul] at hmul
      omega
    · have hmul := Int.mul_nonneg (show 0 ≤ k + q by omega) (Int.le_of_lt pos)
      rw [Int.add_mul] at hmul
      omega
  · rw [ite_eq_right pos]
    have := hn (by omega)
    by_cases h : k < -q
    · have hmul := Int.mul_le_mul_of_nonpos_right (show k + q ≤ -1 by omega) (Int.not_lt.mp pos)
      rw [Int.add_mul, Int.neg_one_mul] at hmul
      omega
    · have hmul := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k + q by omega) (Int.not_lt.mp pos)
      rw [Int.add_mul] at hmul
      omega

private theorem roundedLength (a b s q r : Int) (hs : 0 < s)
    (e : MathInt.IsFloorDivmod (b - a + (s - 1)) s q r) :
    computeRangeLength a b s = max q 0 ∧ (a < b → 0 < q) := by
  obtain ⟨eq, hp, _⟩ := e
  have := hp hs
  have h : MathInt.IsFloorDivmod (a - b) s (-q) (s - 1 - r) := by
    refine ⟨?_, fun _ => by omega, fun _ => by omega⟩
    rw [Int.neg_mul]
    omega
  constructor
  · simpa using signedLength a b s (-q) (s - 1 - r) (by omega) h
  · intro hab
    apply Classical.byContradiction
    intro hq
    have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hq) (Int.le_of_lt hs)
    omega

private theorem descending (a b s : Int) (hs : s < 0) :
    computeRangeLength a b s = computeRangeLength b a (-s) := by
  rw [computeRangeLength_eq_slow _ _ _ (by omega), computeRangeLength_eq_slow _ _ _ (by omega)]
  simp [computeRangeLengthSlow, show ¬s > 0 by omega, hs]

private theorem cmpExact (op : LongObj.RichOp) (x y : Int) :
    richCmp op x y = LongObj.intCmp op x y := by
  unfold richCmp
  rw [LongObj.longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  cases LongObj.intCmp op x y <;> rfl

/-- iter-builtins:range-contains-any-sign -/
def IterBuiltinsRangeContainsAnySign : Prop :=
  ∀ (x : Int) (a : Int) (b : Int) (s : Int) (w0 : (s ≠ (0 : Int))) (g0 : s ≠ 0),
    Tharkun.Adapter.Agree (do pure (RangeSlice.rangeContainsLong (← RangeSlice.rangeNew a b (some s)) x)) (do (do if (← (do (do if (← (do pure (Tharkun.Adapter.choose (Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .gt s (0 : Int)) (Tharkun.Adapter.richCmp .ge x a) (Tharkun.Adapter.richCmp .gt s (0 : Int))) (Tharkun.Adapter.richCmp .lt x b) (Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .gt s (0 : Int)) (Tharkun.Adapter.richCmp .ge x a) (Tharkun.Adapter.richCmp .gt s (0 : Int)))))) then (do pure (Tharkun.Adapter.richCmp .eq (← (Prod.snd <$> MathInt.divmod (Tharkun.Adapter.intSub x a) s)) (0 : Int))) else pure false))) then pure true else (do (do if (← (do pure (Tharkun.Adapter.choose (Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .lt s (0 : Int)) (Tharkun.Adapter.richCmp .le x a) (Tharkun.Adapter.richCmp .lt s (0 : Int))) (Tharkun.Adapter.richCmp .gt x b) (Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .lt s (0 : Int)) (Tharkun.Adapter.richCmp .le x a) (Tharkun.Adapter.richCmp .lt s (0 : Int)))))) then (do pure (Tharkun.Adapter.richCmp .eq (← (Prod.snd <$> MathInt.divmod (Tharkun.Adapter.intSub x a) s)) (0 : Int))) else pure false))))

theorem iterBuiltinsRangeContainsAnySign_proven : IterBuiltinsRangeContainsAnySign := by
  intro x a b s hs _
  obtain ⟨q, r, hd, eq, hp, hn⟩ := (MathInt.divmod_floor_proven (x - a) s).2 hs
  have hz : (x - a) % s = 0 ↔ r = 0 := by
    constructor
    · intro h
      obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h
      have mul : s * (m - q) = r := by rw [Int.mul_sub, Int.mul_comm s q]; omega
      by_cases hlt : m < q
      · rcases Int.lt_or_gt_of_ne hs with neg | pos
        · have := hn neg
          have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt neg) (show m - q ≤ -1 by omega)
          rw [Int.mul_neg_one] at this
          omega
        · have := hp pos
          have := Int.mul_neg_of_pos_of_neg pos (show m - q < 0 by omega)
          omega
      · by_cases he : m = q
        · subst m; simp at mul; omega
        rcases Int.lt_or_gt_of_ne hs with neg | pos
        · have := hn neg
          have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt neg) (show 1 ≤ m - q by omega)
          rw [Int.mul_one] at this
          omega
        · have := hp pos
          have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m - q by omega) (Int.le_of_lt pos)
          rw [Int.mul_one] at this
          omega
    · intro h
      exact Int.emod_eq_zero_of_dvd ⟨q, by rw [Int.mul_comm]; omega⟩
  have hr : rangeNew a b (some s) = .ok (makeRangeObject a b s) := by
    simp [rangeNew, validateStep, hs]
  rw [hr]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [rangeContainsLong, makeRangeObject, choose_eq, cmpExact, LongObj.intCmp, intSub_eq, hd,
    bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  grind

/-- iter-builtins:range-len-any-sign -/
def IterBuiltinsRangeLenAnySign : Prop :=
  ∀ (a : Int) (b : Int) (s : Int) (w0 : (s ≠ (0 : Int))) (g0 : s ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some s)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some s))) (do pure ((BuiltinCmp.maximum (Tharkun.Adapter.intNeg (← (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intSub a b) s))) (0 : Int) [])))

theorem iterBuiltinsRangeLenAnySign_proven : IterBuiltinsRangeLenAnySign := by
  intro a b s hs _ room
  obtain ⟨q, r, hd, he⟩ := (MathInt.divmod_floor_proven (a - b) s).2 hs
  rw [lengthIfFits a b s hs room, signedLength _ _ _ _ _ hs he, intSub_eq, hd]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [Functor.map, Except.map, intNeg_eq, BuiltinCmp.extrema_proven.1]

/-- iter-builtins:range-len-step-neg -/
def IterBuiltinsRangeLenStepNeg : Prop :=
  ∀ (a : Int) (b : Int) (s : Int) (w0 : (s < (0 : Int))) (g0 : s ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some s)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some s))) (do pure ((BuiltinCmp.maximum (← (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intAdd (Tharkun.Adapter.intSub a b) (Tharkun.Adapter.intSub (Tharkun.Adapter.intNeg s) (1 : Int))) (Tharkun.Adapter.intNeg s))) (0 : Int) [])))

theorem iterBuiltinsRangeLenStepNeg_proven : IterBuiltinsRangeLenStepNeg := by
  intro a b s hs hn room
  obtain ⟨q, r, hd, he⟩ := (MathInt.divmod_floor_proven (a - b + ((-s) - 1)) (-s)).2 (by omega)
  obtain ⟨hl, hp⟩ := roundedLength _ _ _ _ _ (by omega) he
  rw [lengthIfFits a b s hn room, descending a b s hs, hl]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [intAdd_eq, intSub_eq, intNeg_eq, hd, Functor.map, Except.map, BuiltinCmp.extrema_proven.1]

/-- iter-builtins:range-len-step-pos -/
def IterBuiltinsRangeLenStepPos : Prop :=
  ∀ (a : Int) (b : Int) (s : Int) (w0 : (s > (0 : Int))) (g0 : s ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some s)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some s))) (do pure ((BuiltinCmp.maximum (← (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intAdd (Tharkun.Adapter.intSub b a) (Tharkun.Adapter.intSub s (1 : Int))) s)) (0 : Int) [])))

theorem iterBuiltinsRangeLenStepPos_proven : IterBuiltinsRangeLenStepPos := by
  intro a b s hs hn room
  obtain ⟨q, r, hd, he⟩ := (MathInt.divmod_floor_proven (b - a + (s - 1)) s).2 (by omega)
  obtain ⟨hl, hp⟩ := roundedLength _ _ _ _ _ (by omega) he
  rw [lengthIfFits a b s hn room, hl]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [intAdd_eq, intSub_eq, intNeg_eq, hd, Functor.map, Except.map, BuiltinCmp.extrema_proven.1]

/-- seqs:range-len-neg -/
def SeqsRangeLenNeg : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (w0 : (c < (0 : Int))) (w1 : (a > b)) (g0 : c ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some c)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some c))) (do (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intAdd (Tharkun.Adapter.intSub a b) (Tharkun.Adapter.intSub (Tharkun.Adapter.intNeg c) (1 : Int))) (Tharkun.Adapter.intNeg c)))

theorem seqsRangeLenNeg_proven : SeqsRangeLenNeg := by
  intro a b s hs ordered hn room
  obtain ⟨q, r, hd, he⟩ := (MathInt.divmod_floor_proven (a - b + ((-s) - 1)) (-s)).2 (by omega)
  obtain ⟨hl, hp⟩ := roundedLength _ _ _ _ _ (by omega) he
  rw [lengthIfFits a b s hn room, descending a b s hs, hl]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [intAdd_eq, intSub_eq, intNeg_eq, hd, Functor.map, Except.map, BuiltinCmp.extrema_proven.1]
  have := hp ordered
  omega

/-- seqs:range-len-pos -/
def SeqsRangeLenPos : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (w0 : (c > (0 : Int))) (w1 : (a < b)) (g0 : c ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some c)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some c))) (do (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intAdd (Tharkun.Adapter.intSub b a) (Tharkun.Adapter.intSub c (1 : Int))) c))

theorem seqsRangeLenPos_proven : SeqsRangeLenPos := by
  intro a b s hs ordered hn room
  obtain ⟨q, r, hd, he⟩ := (MathInt.divmod_floor_proven (b - a + (s - 1)) s).2 (by omega)
  obtain ⟨hl, hp⟩ := roundedLength _ _ _ _ _ (by omega) he
  rw [lengthIfFits a b s hn room, hl]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [intAdd_eq, intSub_eq, intNeg_eq, hd, Functor.map, Except.map, BuiltinCmp.extrema_proven.1]
  have := hp ordered
  omega

end PyLean.Tharkun
