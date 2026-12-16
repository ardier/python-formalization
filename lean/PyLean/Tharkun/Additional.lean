import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open StrSearch MathInt Adapter
set_option maxRecDepth 8192

private theorem floorUnique {x y q r : Int} (hy : y ≠ 0) (h : IsFloorDivmod x y q r) :
    MathInt.divmod x y = .ok (q, r) := by
  obtain ⟨u, v, he, hu, hp, hn⟩ := (divmod_floor_proven x y).2 hy
  obtain ⟨hq, hpos, hneg⟩ := h
  have same : u = q := by
    rcases Int.lt_trichotomy u q with hlt | h | hgt
    · by_cases s : 0 < y
      · have hb := Int.mul_le_mul_of_nonneg_right (show u + 1 ≤ q by omega) (by omega : 0 ≤ y)
        rw [Int.add_mul, Int.one_mul] at hb
        omega
      · have hb := Int.mul_le_mul_of_nonpos_right (show u + 1 ≤ q by omega) (by omega : y ≤ 0)
        rw [Int.add_mul, Int.one_mul] at hb
        omega
    · exact h
    · by_cases s : 0 < y
      · have hb := Int.mul_le_mul_of_nonneg_right (show q + 1 ≤ u by omega) (by omega : 0 ≤ y)
        rw [Int.add_mul, Int.one_mul] at hb
        omega
      · have hb := Int.mul_le_mul_of_nonpos_right (show q + 1 ≤ u by omega) (by omega : y ≤ 0)
        rw [Int.add_mul, Int.one_mul] at hb
        omega
  subst u
  rwa [show v = r by omega] at he

private theorem floorNeg {x y q r : Int} (hy : y ≠ 0) (h : IsFloorDivmod x y q r) :
    MathInt.divmod (-x) (-y) = .ok (q, -r) := by
  obtain ⟨he, hp, hn⟩ := h
  apply floorUnique (by omega)
  rw [IsFloorDivmod, Int.mul_neg]
  omega

/-- strwindows:find-below-rfind -/
def StrwindowsFindBelowRfind : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    strFind s t none none true ≤ strFind s t none none false

theorem strwindowsFindBelowRfind_proven : StrwindowsFindBelowRfind := by
  intro s t _ _ _ _
  obtain ⟨hl, hr⟩ := findExtreme_proven s t none none
  rcases hl with ⟨h, _⟩ | ⟨i, h, hi, first⟩ <;>
    rcases hr with ⟨k, miss⟩ | ⟨j, k, hj, _⟩
  · omega
  · omega
  · exact (miss i hi).elim
  · have := first j hj
    omega

/-- strwindows:split-rsplit-agree -/
def StrwindowsSplitRsplitAgree : Prop :=
  ∀ (s : Seq) (sep : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_sep0 : ∀ _cp ∈ sep, _cp ≤ 0x10FFFF) (h_sep1 : (sep.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.str sep)) = (1 : Int))),
    Tharkun.Adapter.Agree (do strSplit s (some sep) (-1)) (do strRSplit s (some sep) (-1))

theorem strwindowsSplitRsplitAgree_proven : StrwindowsSplitRsplitAgree := by
  intro s sep _ hs _ _ hc
  simp only [BuiltinSeq.objectSize] at hc
  match sep with
  | [] => simp at hc
  | [c] =>
    have h := strSplit_some (s := s) (sep := [c]) (k := -1) (by simp) hs (by decide) (by decide)
    exact Or.inl ⟨_, h, (splitRsplitAgree_proven s c hs).1.symm.trans h⟩
  | _ :: _ :: _ => simp at hc; omega

/-- contract-builtins-builtins:len-nonneg-plain-list -/
def ContractBuiltinsBuiltinsLenNonnegPlainList : Prop :=
  ∀ {α : Type} (xs : List α) (h_xs0 : (xs.length : Int) < ssizeMax),
    (BytesObj.Seq.listLength xs) ≥ (0 : Int)

theorem contractBuiltinsBuiltinsLenNonnegPlainList_proven : ContractBuiltinsBuiltinsLenNonnegPlainList := by
  repeat intro
  exact Int.natCast_nonneg _

/-- seq-terms:len-nonneg-int -/
def SeqTermsLenNonnegInt : Prop :=
  ∀ (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.list xs)) ≥ (0 : Int)

theorem seqTermsLenNonnegInt_proven : SeqTermsLenNonnegInt := by
  repeat intro
  exact Int.natCast_nonneg _

/-- seq-terms:len-nonneg-str -/
def SeqTermsLenNonnegStr : Prop :=
  ∀ (xs : List Seq) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF),
    (BytesObj.Seq.listLength xs) ≥ (0 : Int)

theorem seqTermsLenNonnegStr_proven : SeqTermsLenNonnegStr := by
  repeat intro
  exact Int.natCast_nonneg _

/-- seq-terms:tuple-len-nonneg-int -/
def SeqTermsTupleLenNonnegInt : Prop :=
  ∀ (t : List Int) (h_t0 : (t.length : Int) < ssizeMax),
    (BytesObj.Seq.tupleLength t) ≥ (0 : Int)

theorem seqTermsTupleLenNonnegInt_proven : SeqTermsTupleLenNonnegInt := by
  repeat intro
  exact Int.natCast_nonneg _

/-- seq-terms:tuple-len-nonneg-str -/
def SeqTermsTupleLenNonnegStr : Prop :=
  ∀ (t : List Seq) (h_t0 : (t.length : Int) < ssizeMax) (h_t1 : ∀ s ∈ t, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF),
    (BytesObj.Seq.tupleLength t) ≥ (0 : Int)

theorem seqTermsTupleLenNonnegStr_proven : SeqTermsTupleLenNonnegStr := by
  repeat intro
  exact Int.natCast_nonneg _

/-- iter-builtins:reversed-list-length -/
def IterBuiltinsReversedListLength : Prop :=
  ∀ {α : Type} (xs : List α) (h_xs0 : (xs.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (id (← (BuiltinSeq.collectReverse xs)))))) (pure ((BytesObj.Seq.listLength xs)) : Py _)

theorem iterBuiltinsReversedListLength_proven : IterBuiltinsReversedListLength := by
  intro α xs hs
  have h := BuiltinSeq.reversedExact_proven α xs (by omega)
  exact Or.inl ⟨_, by simp [h, BytesObj.Seq.listLength, bind, Except.bind, pure, Except.pure], rfl⟩

/-- math:gcd-zero -/
def MathGcdZero : Prop :=
  ∀ (a : Int),
    Tharkun.Adapter.Agree (do PyLean.MathInt.gcd [a, (0 : Int)]) (pure ((BuiltinSeq.builtinAbs a)) : Py _)

theorem mathGcdZero_proven : MathGcdZero := by
  intro a
  refine Or.inl ⟨_, MathInt.gcdGeneral_proven [a, 0], ?_⟩
  simp [MathInt.listGcd, BuiltinSeq.absExact_proven _, pure, Except.pure]

/-- int-bounds:square-nonneg -/
def IntBoundsSquareNonneg : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intMul x x ≥ (0 : Int)

theorem intBoundsSquareNonneg_proven : IntBoundsSquareNonneg := by
  intro x
  rw [intMul_eq]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)

/-- int-bounds:floordiv-le-self -/
def IntBoundsFloordivLeSelf : Prop :=
  ∀ (x : Int) (m : Int) (w0 : (x ≥ (0 : Int))) (w1 : (m ≥ (1 : Int))),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do (Prod.fst <$> MathInt.divmod x m)) (pure (x) : Py _)

theorem intBoundsFloordivLeSelf_proven : IntBoundsFloordivLeSelf := by
  intro x m hx hm
  obtain ⟨q, r, he, hq, hp, _⟩ := (divmod_floor_proven x m).2 (by omega)
  refine Or.inl ⟨q, x, by rw [he]; rfl, rfl, ?_⟩
  by_cases hs : 0 ≤ q
  · have := Int.mul_le_mul_of_nonneg_left hm hs
    omega
  · omega

/-- int-bounds:floordiv-mono -/
def IntBoundsFloordivMono : Prop :=
  ∀ (a : Int) (b : Int) (m : Int) (w0 : (a ≤ b)) (w1 : (m ≥ (1 : Int))),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do (Prod.fst <$> MathInt.divmod a m)) (do (Prod.fst <$> MathInt.divmod b m))

theorem intBoundsFloordivMono_proven : IntBoundsFloordivMono := by
  intro a b m hab hm
  obtain ⟨q, r, he, hq, hp, _⟩ := (divmod_floor_proven a m).2 (by omega)
  obtain ⟨u, v, hu, hv, hw, _⟩ := (divmod_floor_proven b m).2 (by omega)
  refine Or.inl ⟨q, u, by rw [he]; rfl, by rw [hu]; rfl, ?_⟩
  apply Classical.byContradiction
  intro h
  have := Int.mul_le_mul_of_nonneg_right (show u + 1 ≤ q by omega) (by omega : 0 ≤ m)
  rw [Int.add_mul, Int.one_mul] at this
  omega

/-- int-ops:div-self -/
def IntOpsDivSelf : Prop :=
  ∀ (x : Int) (w0 : (x ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do (Prod.fst <$> MathInt.divmod x x)) (pure ((1 : Int)) : Py _)

theorem intOpsDivSelf_proven : IntOpsDivSelf := by
  intro x hx
  have h := floorUnique (x := x) (q := 1) (r := 0) hx (by simp [IsFloorDivmod])
  refine Or.inl ⟨_, ?_, rfl⟩
  rw [h]
  rfl

/-- int-ops:mod-self -/
def IntOpsModSelf : Prop :=
  ∀ (x : Int) (w0 : (x ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do (Prod.snd <$> MathInt.divmod x x)) (pure ((0 : Int)) : Py _)

theorem intOpsModSelf_proven : IntOpsModSelf := by
  intro x hx
  have h := floorUnique (x := x) (q := 1) (r := 0) hx (by simp [IsFloorDivmod])
  refine Or.inl ⟨_, ?_, rfl⟩
  rw [h]
  rfl

/-- int-ops:mul-div-cancel -/
def IntOpsMulDivCancel : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intMul x y) y)) (pure (x) : Py _)

theorem intOpsMulDivCancel_proven : IntOpsMulDivCancel := by
  intro x y hy
  have h := floorUnique (x := x * y) (q := x) (r := 0) hy (by simp [IsFloorDivmod])
  refine Or.inl ⟨_, ?_, rfl⟩
  rw [intMul_eq, h]
  rfl

/-- int-ops:mul-mod-zero -/
def IntOpsMulModZero : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do (Prod.snd <$> MathInt.divmod (Tharkun.Adapter.intMul x y) y)) (pure ((0 : Int)) : Py _)

theorem intOpsMulModZero_proven : IntOpsMulModZero := by
  intro x y hy
  have h := floorUnique (x := x * y) (q := x) (r := 0) hy (by simp [IsFloorDivmod])
  refine Or.inl ⟨_, ?_, rfl⟩
  rw [intMul_eq, h]
  rfl

/-- int-ops:floordiv-double-neg -/
def IntOpsFloordivDoubleNeg : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intNeg x) (Tharkun.Adapter.intNeg y))) (do (Prod.fst <$> MathInt.divmod x y))

theorem intOpsFloordivDoubleNeg_proven : IntOpsFloordivDoubleNeg := by
  intro x y hy
  obtain ⟨q, r, he, h⟩ := (divmod_floor_proven x y).2 hy
  have hn := floorNeg hy h
  refine Or.inl ⟨q, ?_, ?_⟩ <;>
    simp [intNeg_eq, he, hn, Functor.map, Except.map, pure, Except.pure, bind, Except.bind]

/-- int-ops:mod-double-neg -/
def IntOpsModDoubleNeg : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do (Prod.snd <$> MathInt.divmod (Tharkun.Adapter.intNeg x) (Tharkun.Adapter.intNeg y))) (do pure (Tharkun.Adapter.intNeg (← (Prod.snd <$> MathInt.divmod x y))))

theorem intOpsModDoubleNeg_proven : IntOpsModDoubleNeg := by
  intro x y hy
  obtain ⟨q, r, he, h⟩ := (divmod_floor_proven x y).2 hy
  have hn := floorNeg hy h
  refine Or.inl ⟨-r, ?_, ?_⟩ <;>
    simp [intNeg_eq, he, hn, Functor.map, Except.map, pure, Except.pure, bind, Except.bind]

/-- int-bounds:floordiv-lower -/
def IntBoundsFloordivLower : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y > (0 : Int))),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do pure (Tharkun.Adapter.intMul (← (Prod.fst <$> MathInt.divmod x y)) y)) (pure (x) : Py _)

theorem intBoundsFloordivLower_proven : IntBoundsFloordivLower := by
  intro x y h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (MathInt.divmod_floor_proven x y).2 (by omega)
  left
  refine ⟨Tharkun.Adapter.intMul q y, x, ?_, rfl, ?_⟩
  · rw [he]
    simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  · simp only [Tharkun.Adapter.intMul_eq]
    omega

/-- int-bounds:floordiv-upper -/
def IntBoundsFloordivUpper : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y > (0 : Int))),
    Tharkun.Adapter.RelAgree (· < ·) (pure (x) : Py _) (do pure (Tharkun.Adapter.intMul (Tharkun.Adapter.intAdd (← (Prod.fst <$> MathInt.divmod x y)) (1 : Int)) y))

theorem intBoundsFloordivUpper_proven : IntBoundsFloordivUpper := by
  intro x y h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (PyLean.MathInt.divmod_floor_proven x y).2 (by omega)
  left
  refine ⟨x, Tharkun.Adapter.intMul (Tharkun.Adapter.intAdd q (1 : Int)) y, rfl, ?_, ?_⟩
  · rw [he]
    rfl
  · simp only [Tharkun.Adapter.intAdd_eq, Tharkun.Adapter.intMul_eq]
    rw [Int.add_mul, Int.one_mul]
    omega

/-- int-bounds:half-lt-self -/
def IntBoundsHalfLtSelf : Prop :=
  ∀ (n : Int) (w0 : (n ≥ (1 : Int))),
    Tharkun.Adapter.RelAgree (· < ·) (do (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intSub n (1 : Int)) (2 : Int))) (pure (n) : Py _)

theorem intBoundsHalfLtSelf_proven : IntBoundsHalfLtSelf := by
  intro n hw
  have hd := (MathInt.divmod_floor_proven (Tharkun.Adapter.intSub n (1 : Int)) (2 : Int)).2 (by omega)
  obtain ⟨q, r, heq, hmul, hpos, -⟩ := hd
  have hr : 0 ≤ r := (hpos (by omega)).1
  have hs : Tharkun.Adapter.intSub n (1 : Int) = n - 1 := Tharkun.Adapter.intSub_eq n 1
  left
  refine ⟨q, n, ?_, rfl, ?_⟩
  · rw [heq]
    rfl
  · omega

/-- int-builtins:abs-max-min -/
def IntBuiltinsAbsMaxMin : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinSeq.builtinAbs (x - y)) = ((BuiltinCmp.maximum x y []) - (BuiltinCmp.scan false x [y]))

theorem intBuiltinsAbsMaxMin_proven : IntBuiltinsAbsMaxMin := by
  intro x y
  have h1 := PyLean.BuiltinSeq.absExact_proven (x - y)
  have h2 : BuiltinCmp.scan false x [y] = min x y := by
    simp only [BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq, Int.min_def]
    split <;> omega
  rw [h1, PyLean.BuiltinCmp.extrema_proven.1 x y, h2, Int.max_def, Int.min_def]
  split <;> omega

/-- int-builtins:abs-max-neg -/
def IntBuiltinsAbsMaxNeg : Prop :=
  ∀ (x : Int),
    (BuiltinCmp.maximum (-x) x []) = (BuiltinSeq.builtinAbs x)

theorem intBuiltinsAbsMaxNeg_proven : IntBuiltinsAbsMaxNeg := by
  intro x
  rw [BuiltinCmp.extrema_proven.1, BuiltinSeq.absExact_proven]
  omega

/-- int-builtins:abs-min-neg -/
def IntBuiltinsAbsMinNeg : Prop :=
  ∀ (x : Int),
    BuiltinCmp.scan false (-x) [x] = (-(BuiltinSeq.builtinAbs x))

theorem intBuiltinsAbsMinNeg_proven : IntBuiltinsAbsMinNeg := by
  intro x
  rw [BuiltinSeq.absExact_proven]
  simp only [BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    rw [decide_eq_true_eq] at h
    exact Int.eq_neg_natAbs_of_nonpos (by omega)
  · rename_i h
    rw [decide_eq_true_eq] at h
    rw [Int.natAbs_of_nonneg (by omega)]

/-- int-builtins:abs-square -/
def IntBuiltinsAbsSquare : Prop :=
  ∀ (x : Int),
    ((BuiltinSeq.builtinAbs x) * (BuiltinSeq.builtinAbs x)) = (x * x)

theorem intBuiltinsAbsSquare_proven : IntBuiltinsAbsSquare := by
  intro x
  rw [PyLean.BuiltinSeq.absExact_proven, Int.natAbs_mul_self']

/-- int-builtins:max-assoc-absorb -/
def IntBuiltinsMaxAssocAbsorb : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinCmp.maximum (BuiltinCmp.maximum x y []) x []) = (BuiltinCmp.maximum x y [])

theorem intBuiltinsMaxAssocAbsorb_proven : IntBuiltinsMaxAssocAbsorb := by
  intro x y
  rw [BuiltinCmp.extrema_proven.1, BuiltinCmp.extrema_proven.1]
  omega

/-- int-builtins:max-min-absorb -/
def IntBuiltinsMaxMinAbsorb : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinCmp.maximum (BuiltinCmp.scan false x [y]) y []) = y

theorem intBuiltinsMaxMinAbsorb_proven : IntBuiltinsMaxMinAbsorb := by
  intro x y
  have h1 : BuiltinCmp.scan false x [y] = if y < x then y else x := by
    simp [BuiltinCmp.scan, BuiltinCmp.better_eq]
  rw [h1]
  have h2 : BuiltinCmp.maximum (if y < x then y else x) y [] =
      if (if y < x then y else x) < y then y else (if y < x then y else x) := by
    simp [BuiltinCmp.maximum, BuiltinCmp.scan, BuiltinCmp.better_eq]
  rw [h2]
  split <;> split <;> omega

/-- int-builtins:max-minus-min -/
def IntBuiltinsMaxMinusMin : Prop :=
  ∀ (x : Int) (y : Int),
    ((BuiltinCmp.maximum x y []) - (BuiltinCmp.scan false x [y])) = (BuiltinSeq.builtinAbs (x - y))

theorem intBuiltinsMaxMinusMin_proven : IntBuiltinsMaxMinusMin := by
  intro x y
  have hmax : BuiltinCmp.maximum x y [] = max x y := BuiltinCmp.extrema_proven.1 x y
  have hmin : BuiltinCmp.scan false x [y] = min x y := by
    simp only [BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte, Int.min_def]
    by_cases h : y < x
    · rw [ite_eq_left (decide_eq_true_eq.mpr h), ite_eq_right (by omega)]
    · rw [ite_eq_right (by simpa using h), ite_eq_left (by omega)]
  rw [hmax, hmin, BuiltinSeq.absExact_proven]
  by_cases h : x ≤ y
  · rw [Int.max_eq_right h, Int.min_eq_left h]
    have h' : (0 : Int) ≤ y - x := by omega
    rw [show x - y = -(y - x) by omega, Int.natAbs_neg, Int.natAbs_of_nonneg h']
  · have h' : (0 : Int) ≤ x - y := by omega
    rw [Int.max_eq_left (by omega), Int.min_eq_right (by omega), Int.natAbs_of_nonneg h']

/-- int-builtins:max-neg -/
def IntBuiltinsMaxNeg : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinCmp.maximum (-x) (-y) []) = (-(BuiltinCmp.scan false x [y]))

theorem intBuiltinsMaxNeg_proven : IntBuiltinsMaxNeg := by
  intro x y
  simp only [BuiltinCmp.maximum, BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true,
    ↓reduceIte, decide_eq_true_eq]
  split <;> omega

/-- int-builtins:min-assoc-absorb -/
def IntBuiltinsMinAssocAbsorb : Prop :=
  ∀ (x : Int) (y : Int),
    BuiltinCmp.scan false (BuiltinCmp.scan false x [y]) [x] = BuiltinCmp.scan false x [y]

theorem intBuiltinsMinAssocAbsorb_proven : IntBuiltinsMinAssocAbsorb := by
  intro x y
  simp only [PyLean.BuiltinCmp.scan, PyLean.BuiltinCmp.better_eq]
  split <;> simp_all <;> omega

/-- int-builtins:min-max-absorb -/
def IntBuiltinsMinMaxAbsorb : Prop :=
  ∀ (x : Int) (y : Int),
    BuiltinCmp.scan false (BuiltinCmp.maximum x y []) [y] = y

theorem intBuiltinsMinMaxAbsorb_proven : IntBuiltinsMinMaxAbsorb := by
  intro x y
  simp only [BuiltinCmp.extrema_proven.1, BuiltinCmp.scan, BuiltinCmp.better_eq,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> omega

/-- int-builtins:min-neg -/
def IntBuiltinsMinNeg : Prop :=
  ∀ (x : Int) (y : Int),
    BuiltinCmp.scan false (-x) [(-y)] = (-(BuiltinCmp.maximum x y []))

theorem intBuiltinsMinNeg_proven : IntBuiltinsMinNeg := by
  intro x y
  have h : BuiltinCmp.scan false (-x) [(-y)] = if x < y then -y else -x := by
    simp [BuiltinCmp.scan, BuiltinCmp.better_eq]
  rw [h, BuiltinCmp.extrema_proven.1]
  split <;> omega

/-- int-builtins:min-plus-max -/
def IntBuiltinsMinPlusMax : Prop :=
  ∀ (x : Int) (y : Int),
    ((BuiltinCmp.scan false x [y]) + (BuiltinCmp.maximum x y [])) = (x + y)

theorem intBuiltinsMinPlusMax_proven : IntBuiltinsMinPlusMax := by
  intro x y
  simp only [BuiltinCmp.maximum, BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true,
    ↓reduceIte, decide_eq_true_eq]
  split <;> split <;> omega

/-- int-relations:cdiv-lower-bound -/
def IntRelationsCdivLowerBound : Prop :=
  ∀ (a : Int) (b : Int) (w0 : (b > (0 : Int))),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do pure (Tharkun.Adapter.intMul (Tharkun.Adapter.intNeg (← (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intNeg a) b))) b)) (pure (a) : Py _)

theorem intRelationsCdivLowerBound_proven : IntRelationsCdivLowerBound := by
  intro a b h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (MathInt.divmod_floor_proven (Tharkun.Adapter.intNeg a) b).2 (by omega)
  rw [Tharkun.Adapter.intNeg_eq] at hq
  left
  refine ⟨Tharkun.Adapter.intMul (Tharkun.Adapter.intNeg q) b, a, ?_, rfl, ?_⟩
  · rw [he]
    simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  · rw [Tharkun.Adapter.intMul_eq, Tharkun.Adapter.intNeg_eq]
    have hr : 0 ≤ r := (hp (by omega)).1
    have hqb : q * b = -a - r := by omega
    have hval : (-q) * b = a + r := by
      rw [Int.neg_mul, hqb]
      omega
    omega

/-- int-relations:max-absorb -/
def IntRelationsMaxAbsorb : Prop :=
  ∀ (a : Int) (b : Int),
    (BuiltinCmp.maximum a (BuiltinCmp.scan false a [b]) []) = a

theorem intRelationsMaxAbsorb_proven : IntRelationsMaxAbsorb := by
  intro a b
  have hmin : BuiltinCmp.scan false a [b] = min a b := by
    simp only [BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte, Int.min_def]
    by_cases h : b < a
    · rw [ite_eq_left (decide_eq_true_eq.mpr h), ite_eq_right (by omega)]
    · rw [ite_eq_right (by simpa using h), ite_eq_left (by omega)]
  rw [hmin, BuiltinCmp.extrema_proven.1 a (min a b)]
  omega

/-- int-relations:min-absorb -/
def IntRelationsMinAbsorb : Prop :=
  ∀ (a : Int) (b : Int),
    BuiltinCmp.scan false a [(BuiltinCmp.maximum a b [])] = a

theorem intRelationsMinAbsorb_proven : IntRelationsMinAbsorb := by
  intro a b
  simp only [BuiltinCmp.extrema_proven.1, BuiltinCmp.scan, BuiltinCmp.better_eq,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> omega

/-- int-relations:min-down -/
def IntRelationsMinDown : Prop :=
  ∀ (a : Int) (b : Int) (w0 : (a ≤ b)),
    BuiltinCmp.scan false a [b] = a

theorem intRelationsMinDown_proven : IntRelationsMinDown := by
  intro a b _w0
  have h : BuiltinCmp.better false b a = false := by
    rw [BuiltinCmp.better_eq]
    simp [show ¬ b < a by omega]
  simp [BuiltinCmp.scan, h]

/-- int-relations:parity-complement -/
def IntRelationsParityComplement : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (do pure (Tharkun.Adapter.intAdd (← (Prod.snd <$> MathInt.divmod x (2 : Int))) (← (Prod.snd <$> MathInt.divmod (Tharkun.Adapter.intAdd x (1 : Int)) (2 : Int))))) (pure ((1 : Int)) : Py _)

theorem intRelationsParityComplement_proven : IntRelationsParityComplement := by
  intro x
  obtain ⟨q, r, he, hq, hp, hn⟩ := (MathInt.divmod_floor_proven x (2 : Int)).2 (by decide)
  obtain ⟨q', r', he', hq', hp', hn'⟩ :=
    (MathInt.divmod_floor_proven (Tharkun.Adapter.intAdd x (1 : Int)) (2 : Int)).2 (by decide)
  left
  refine ⟨(1 : Int), ?_, rfl⟩
  rw [he, he']
  simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Tharkun.Adapter.intAdd_eq]
  congr 1
  have hq2 : q' * 2 + r' = x + 1 := by
    rw [hq', Tharkun.Adapter.intAdd_eq]
  have h1 : 0 ≤ r ∧ r < 2 := hp (by omega)
  have h2 : 0 ≤ r' ∧ r' < 2 := hp' (by omega)
  omega

/-- int-relations:parity-idempotent -/
def IntRelationsParityIdempotent : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (do pure (Tharkun.Adapter.intMul (← (Prod.snd <$> MathInt.divmod x (2 : Int))) (← (Prod.snd <$> MathInt.divmod x (2 : Int))))) (do (Prod.snd <$> MathInt.divmod x (2 : Int)))

theorem intRelationsParityIdempotent_proven : IntRelationsParityIdempotent := by
  intro x
  obtain ⟨q, r, he, hq, hp, hn⟩ := (MathInt.divmod_floor_proven x (2 : Int)).2 (by omega)
  have hr : 0 ≤ r ∧ r < 2 := hp (by omega)
  have hcases : r = 0 ∨ r = 1 := by omega
  left
  rcases hcases with h0 | h1
  · refine ⟨r, ?_, ?_⟩
    · rw [he, h0]
      simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Adapter.intMul_eq]
      simp
    · rw [he, h0]
      rfl
  · refine ⟨r, ?_, ?_⟩
    · rw [he, h1]
      simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Adapter.intMul_eq]
      simp
    · rw [he, h1]
      rfl

end PyLean.Tharkun
