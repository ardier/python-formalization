import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open LongObj MathInt Adapter
set_option maxRecDepth 8192

/-- int-bounds:max-ge-left -/
def IntBoundsMaxGeLeft : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinCmp.maximum x y []) ≥ x

theorem intBoundsMaxGeLeft_proven : IntBoundsMaxGeLeft := by
  intro x y
  simp only [BuiltinCmp.extrema_proven.1] <;> omega

/-- int-bounds:min-le-left -/
def IntBoundsMinLeLeft : Prop :=
  ∀ (x : Int) (y : Int),
    BuiltinCmp.scan false x [y] ≤ x

theorem intBoundsMinLeLeft_proven : IntBoundsMinLeLeft := by
  intro x y
  simp only [BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> grind

/-- int-bounds:abs-ge-self -/
def IntBoundsAbsGeSelf : Prop :=
  ∀ (x : Int),
    (BuiltinSeq.builtinAbs x) ≥ x

theorem intBoundsAbsGeSelf_proven : IntBoundsAbsGeSelf := by
  intro x
  simp only [BuiltinSeq.absExact_proven _] <;> omega

/-- int-bounds:abs-ge-neg -/
def IntBoundsAbsGeNeg : Prop :=
  ∀ (x : Int),
    (BuiltinSeq.builtinAbs x) ≥ (-x)

theorem intBoundsAbsGeNeg_proven : IntBoundsAbsGeNeg := by
  intro x
  simp only [BuiltinSeq.absExact_proven _] <;> omega

/-- int-builtins:abs-idempotent -/
def IntBuiltinsAbsIdempotent : Prop :=
  ∀ (x : Int),
    (BuiltinSeq.builtinAbs (BuiltinSeq.builtinAbs x)) = (BuiltinSeq.builtinAbs x)

theorem intBuiltinsAbsIdempotent_proven : IntBuiltinsAbsIdempotent := by
  intro x
  simp only [BuiltinSeq.absExact_proven _] <;> omega

/-- int-builtins:abs-negate -/
def IntBuiltinsAbsNegate : Prop :=
  ∀ (x : Int),
    (BuiltinSeq.builtinAbs (-x)) = (BuiltinSeq.builtinAbs x)

theorem intBuiltinsAbsNegate_proven : IntBuiltinsAbsNegate := by
  intro x
  simp only [BuiltinSeq.absExact_proven _] <;> omega

/-- int-builtins:abs-nonnegative -/
def IntBuiltinsAbsNonnegative : Prop :=
  ∀ (x : Int),
    (BuiltinSeq.builtinAbs x) ≥ (0 : Int)

theorem intBuiltinsAbsNonnegative_proven : IntBuiltinsAbsNonnegative := by
  intro x
  simp only [BuiltinSeq.absExact_proven _] <;> omega

/-- int-builtins:min-commute -/
def IntBuiltinsMinCommute : Prop :=
  ∀ (x : Int) (y : Int),
    BuiltinCmp.scan false x [y] = BuiltinCmp.scan false y [x]

theorem intBuiltinsMinCommute_proven : IntBuiltinsMinCommute := by
  intro x y
  simp only [BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> grind

/-- int-builtins:max-commute -/
def IntBuiltinsMaxCommute : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinCmp.maximum x y []) = (BuiltinCmp.maximum y x [])

theorem intBuiltinsMaxCommute_proven : IntBuiltinsMaxCommute := by
  intro x y
  simp only [BuiltinCmp.extrema_proven.1] <;> omega

/-- int-builtins:min-idempotent -/
def IntBuiltinsMinIdempotent : Prop :=
  ∀ (x : Int),
    BuiltinCmp.scan false x [x] = x

theorem intBuiltinsMinIdempotent_proven : IntBuiltinsMinIdempotent := by
  intro x
  simp only [BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> grind

/-- int-builtins:max-idempotent -/
def IntBuiltinsMaxIdempotent : Prop :=
  ∀ (x : Int),
    (BuiltinCmp.maximum x x []) = x

theorem intBuiltinsMaxIdempotent_proven : IntBuiltinsMaxIdempotent := by
  intro x
  simp only [BuiltinCmp.extrema_proven.1] <;> omega

/-- int-builtins:min-below-max -/
def IntBuiltinsMinBelowMax : Prop :=
  ∀ (x : Int) (y : Int),
    BuiltinCmp.scan false x [y] ≤ (BuiltinCmp.maximum x y [])

theorem intBuiltinsMinBelowMax_proven : IntBuiltinsMinBelowMax := by
  intro x y
  simp only [BuiltinCmp.extrema_proven.1, BuiltinCmp.scan, BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> grind

/-- int-builtins:floordiv-mod-reconstruct -/
def IntBuiltinsFloordivModReconstruct : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do pure (Tharkun.Adapter.intAdd (Tharkun.Adapter.intMul (← (Prod.fst <$> MathInt.divmod x y)) y) (← (Prod.snd <$> MathInt.divmod x y)))) (pure (x) : Py _)

theorem intBuiltinsFloordivModReconstruct_proven : IntBuiltinsFloordivModReconstruct := by
  intro x y h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x y).2 (by omega)
  left
  refine ⟨_, ?_, rfl⟩
  rw [he]
  simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, intAdd_eq, intMul_eq]
  congr 1 <;> omega

/-- int-builtins:mod-below-positive-divisor -/
def IntBuiltinsModBelowPositiveDivisor : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y > (0 : Int))),
    Tharkun.Adapter.RelAgree (· < ·) (do (Prod.snd <$> MathInt.divmod x y)) (pure (y) : Py _)

theorem intBuiltinsModBelowPositiveDivisor_proven : IntBuiltinsModBelowPositiveDivisor := by
  intro x y h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x y).2 (by omega)
  left
  refine ⟨r, y, ?_, rfl, by omega⟩
  rw [he]
  rfl

/-- int-builtins:mod-nonnegative-for-positive-divisor -/
def IntBuiltinsModNonnegativeForPositiveDivisor : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y > (0 : Int))),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do (Prod.snd <$> MathInt.divmod x y)) (pure ((0 : Int)) : Py _)

theorem intBuiltinsModNonnegativeForPositiveDivisor_proven : IntBuiltinsModNonnegativeForPositiveDivisor := by
  intro x y h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x y).2 (by omega)
  left
  refine ⟨r, 0, ?_, rfl, by omega⟩
  rw [he]
  rfl

/-- int-builtins:abs-diff -/
def IntBuiltinsAbsDiff : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinSeq.builtinAbs (x - y)) = (BuiltinSeq.builtinAbs (y - x))

theorem intBuiltinsAbsDiff_proven : IntBuiltinsAbsDiff := by
  intro x y
  simp only [BuiltinSeq.absExact_proven _] <;> omega

/-- int-ops:divmod-ident -/
def IntOpsDivmodIdent : Prop :=
  ∀ (x : Int) (k : Int) (w0 : (k ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do pure (Tharkun.Adapter.intAdd (Tharkun.Adapter.intMul (← (Prod.fst <$> MathInt.divmod x k)) k) (← (Prod.snd <$> MathInt.divmod x k)))) (pure (x) : Py _)

theorem intOpsDivmodIdent_proven : IntOpsDivmodIdent := by
  intro x k h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x k).2 (by omega)
  left
  refine ⟨_, ?_, rfl⟩
  rw [he]
  simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, intAdd_eq, intMul_eq]
  congr 1 <;> omega

/-- int-ops:mod-lower-pos -/
def IntOpsModLowerPos : Prop :=
  ∀ (x : Int) (k : Int) (w0 : (k > (0 : Int))),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do (Prod.snd <$> MathInt.divmod x k)) (pure ((0 : Int)) : Py _)

theorem intOpsModLowerPos_proven : IntOpsModLowerPos := by
  intro x k h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x k).2 (by omega)
  left
  refine ⟨r, 0, ?_, rfl, by omega⟩
  rw [he]
  rfl

/-- int-ops:mod-upper-pos -/
def IntOpsModUpperPos : Prop :=
  ∀ (x : Int) (k : Int) (w0 : (k > (0 : Int))),
    Tharkun.Adapter.RelAgree (· < ·) (do (Prod.snd <$> MathInt.divmod x k)) (pure (k) : Py _)

theorem intOpsModUpperPos_proven : IntOpsModUpperPos := by
  intro x k h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x k).2 (by omega)
  left
  refine ⟨r, k, ?_, rfl, by omega⟩
  rw [he]
  rfl

/-- int-ops:mod-lower-neg -/
def IntOpsModLowerNeg : Prop :=
  ∀ (x : Int) (k : Int) (w0 : (k < (0 : Int))),
    Tharkun.Adapter.RelAgree (· > ·) (do (Prod.snd <$> MathInt.divmod x k)) (pure (k) : Py _)

theorem intOpsModLowerNeg_proven : IntOpsModLowerNeg := by
  intro x k h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x k).2 (by omega)
  left
  refine ⟨r, k, ?_, rfl, by omega⟩
  rw [he]
  rfl

/-- int-ops:mod-upper-neg -/
def IntOpsModUpperNeg : Prop :=
  ∀ (x : Int) (k : Int) (w0 : (k < (0 : Int))),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do (Prod.snd <$> MathInt.divmod x k)) (pure ((0 : Int)) : Py _)

theorem intOpsModUpperNeg_proven : IntOpsModUpperNeg := by
  intro x k h0
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x k).2 (by omega)
  left
  refine ⟨r, 0, ?_, rfl, by omega⟩
  rw [he]
  rfl

/-- int-ops:floordiv-one -/
def IntOpsFloordivOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (do (Prod.fst <$> MathInt.divmod x (1 : Int))) (pure (x) : Py _)

theorem intOpsFloordivOne_proven : IntOpsFloordivOne := by
  intro x
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x 1).2 (by omega)
  left
  refine ⟨_, ?_, rfl⟩
  rw [he]
  simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  congr 1 <;> omega

/-- int-ops:mod-one -/
def IntOpsModOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (do (Prod.snd <$> MathInt.divmod x (1 : Int))) (pure ((0 : Int)) : Py _)

theorem intOpsModOne_proven : IntOpsModOne := by
  intro x
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x 1).2 (by omega)
  left
  refine ⟨_, ?_, rfl⟩
  rw [he]
  simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  congr 1 <;> omega

/-- int-ops:invert-neg -/
def IntOpsInvertNeg : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .xor x (-1 : Int) = Tharkun.Adapter.intNeg (Tharkun.Adapter.intAdd x (1 : Int))

theorem intOpsInvertNeg_proven : IntOpsInvertNeg := by
  intro x
  simp only [intAdd_eq, intNeg_eq, intBit_compl] <;> omega

/-- int-ops:xor-self -/
def IntOpsXorSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .xor x x = (0 : Int)

theorem intOpsXorSelf_proven : IntOpsXorSelf := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_zero]
  cases bitZ x i <;> rfl

/-- int-ops:and-zero -/
def IntOpsAndZero : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .and x (0 : Int) = (0 : Int)

theorem intOpsAndZero_proven : IntOpsAndZero := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_zero]
  cases bitZ x i <;> rfl

/-- int-ops:or-zero -/
def IntOpsOrZero : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .or x (0 : Int) = x

theorem intOpsOrZero_proven : IntOpsOrZero := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_zero]
  cases bitZ x i <;> rfl

/-- int-ops:and-comm -/
def IntOpsAndComm : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .and x y = Tharkun.Adapter.intBit .and y x

theorem intOpsAndComm_proven : IntOpsAndComm := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:or-comm -/
def IntOpsOrComm : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .or x y = Tharkun.Adapter.intBit .or y x

theorem intOpsOrComm_proven : IntOpsOrComm := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:xor-comm -/
def IntOpsXorComm : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .xor x y = Tharkun.Adapter.intBit .xor y x

theorem intOpsXorComm_proven : IntOpsXorComm := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:add-zero-right -/
def IntOpsAddZeroRight : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intAdd x (0 : Int) = x

theorem intOpsAddZeroRight_proven : IntOpsAddZeroRight := by
  intro x
  simp only [intAdd_eq] <;> omega

/-- int-ops:add-zero-left -/
def IntOpsAddZeroLeft : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intAdd (0 : Int) x = x

theorem intOpsAddZeroLeft_proven : IntOpsAddZeroLeft := by
  intro x
  simp only [intAdd_eq] <;> omega

/-- int-ops:sub-zero -/
def IntOpsSubZero : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intSub x (0 : Int) = x

theorem intOpsSubZero_proven : IntOpsSubZero := by
  intro x
  simp only [intSub_eq] <;> omega

/-- int-ops:mul-one-right -/
def IntOpsMulOneRight : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intMul x (1 : Int) = x

theorem intOpsMulOneRight_proven : IntOpsMulOneRight := by
  intro x
  simp only [intMul_eq] <;> grind

/-- int-ops:mul-one-left -/
def IntOpsMulOneLeft : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intMul (1 : Int) x = x

theorem intOpsMulOneLeft_proven : IntOpsMulOneLeft := by
  intro x
  simp only [intMul_eq] <;> grind

/-- int-ops:sub-self -/
def IntOpsSubSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intSub x x = (0 : Int)

theorem intOpsSubSelf_proven : IntOpsSubSelf := by
  intro x
  simp only [intSub_eq] <;> omega

/-- int-ops:add-comm -/
def IntOpsAddComm : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intAdd x y = Tharkun.Adapter.intAdd y x

theorem intOpsAddComm_proven : IntOpsAddComm := by
  intro x y
  simp only [intAdd_eq] <;> omega

/-- int-ops:mul-comm -/
def IntOpsMulComm : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intMul x y = Tharkun.Adapter.intMul y x

theorem intOpsMulComm_proven : IntOpsMulComm := by
  intro x y
  simp only [intMul_eq] <;> grind

/-- int-ops:neg-neg -/
def IntOpsNegNeg : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intNeg (Tharkun.Adapter.intNeg x) = x

theorem intOpsNegNeg_proven : IntOpsNegNeg := by
  intro x
  simp only [intNeg_eq] <;> omega

/-- int-ops:neg-mul-neg -/
def IntOpsNegMulNeg : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intMul (Tharkun.Adapter.intNeg x) (Tharkun.Adapter.intNeg y) = Tharkun.Adapter.intMul x y

theorem intOpsNegMulNeg_proven : IntOpsNegMulNeg := by
  intro x y
  simp only [intMul_eq, intNeg_eq] <;> grind

/-- int-ops:mul-neg-left -/
def IntOpsMulNegLeft : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intMul (Tharkun.Adapter.intNeg x) y = Tharkun.Adapter.intNeg (Tharkun.Adapter.intMul x y)

theorem intOpsMulNegLeft_proven : IntOpsMulNegLeft := by
  intro x y
  simp only [intMul_eq, intNeg_eq] <;> grind

/-- int-ops:add-neg -/
def IntOpsAddNeg : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intAdd x (Tharkun.Adapter.intNeg y) = Tharkun.Adapter.intSub x y

theorem intOpsAddNeg_proven : IntOpsAddNeg := by
  intro x y
  simp only [intAdd_eq, intSub_eq, intNeg_eq] <;> omega

/-- int-ops:sub-neg -/
def IntOpsSubNeg : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub x (Tharkun.Adapter.intNeg y) = Tharkun.Adapter.intAdd x y

theorem intOpsSubNeg_proven : IntOpsSubNeg := by
  intro x y
  simp only [intAdd_eq, intSub_eq, intNeg_eq] <;> omega

/-- int-ops:neg-sub -/
def IntOpsNegSub : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intNeg (Tharkun.Adapter.intSub x y) = Tharkun.Adapter.intSub y x

theorem intOpsNegSub_proven : IntOpsNegSub := by
  intro x y
  simp only [intSub_eq, intNeg_eq] <;> omega

/-- int-ops:mul-neg-one -/
def IntOpsMulNegOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intMul x (-1 : Int) = Tharkun.Adapter.intNeg x

theorem intOpsMulNegOne_proven : IntOpsMulNegOne := by
  intro x
  simp only [intMul_eq, intNeg_eq] <;> grind

/-- int-ops:sub-add-cancel-right -/
def IntOpsSubAddCancelRight : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intAdd x y) y = x

theorem intOpsSubAddCancelRight_proven : IntOpsSubAddCancelRight := by
  intro x y
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:sub-add-cancel-left -/
def IntOpsSubAddCancelLeft : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intAdd x y) x = y

theorem intOpsSubAddCancelLeft_proven : IntOpsSubAddCancelLeft := by
  intro x y
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:add-sub-cancel -/
def IntOpsAddSubCancel : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intAdd x (Tharkun.Adapter.intSub y x) = y

theorem intOpsAddSubCancel_proven : IntOpsAddSubCancel := by
  intro x y
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:sub-sub-cancel -/
def IntOpsSubSubCancel : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub x (Tharkun.Adapter.intSub x y) = y

theorem intOpsSubSubCancel_proven : IntOpsSubSubCancel := by
  intro x y
  simp only [intSub_eq] <;> omega

/-- int-ops:sub-add-left-cancel -/
def IntOpsSubAddLeftCancel : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intSub x y) y = x

theorem intOpsSubAddLeftCancel_proven : IntOpsSubAddLeftCancel := by
  intro x y
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:sub-neg-self -/
def IntOpsSubNegSelf : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intSub x y) x = Tharkun.Adapter.intNeg y

theorem intOpsSubNegSelf_proven : IntOpsSubNegSelf := by
  intro x y
  simp only [intSub_eq, intNeg_eq] <;> omega

/-- int-ops:sub-from-add -/
def IntOpsSubFromAdd : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub x (Tharkun.Adapter.intAdd x y) = Tharkun.Adapter.intNeg y

theorem intOpsSubFromAdd_proven : IntOpsSubFromAdd := by
  intro x y
  simp only [intAdd_eq, intSub_eq, intNeg_eq] <;> omega

/-- int-ops:sub-shared-left -/
def IntOpsSubSharedLeft : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intAdd x y) (Tharkun.Adapter.intAdd x z) = Tharkun.Adapter.intSub y z

theorem intOpsSubSharedLeft_proven : IntOpsSubSharedLeft := by
  intro x y z
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:sub-diff-shared -/
def IntOpsSubDiffShared : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intSub x z) (Tharkun.Adapter.intSub y z) = Tharkun.Adapter.intSub x y

theorem intOpsSubDiffShared_proven : IntOpsSubDiffShared := by
  intro x y z
  simp only [intSub_eq] <;> omega

/-- int-ops:add-neg-self -/
def IntOpsAddNegSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intAdd x (Tharkun.Adapter.intNeg x) = (0 : Int)

theorem intOpsAddNegSelf_proven : IntOpsAddNegSelf := by
  intro x
  simp only [intAdd_eq, intNeg_eq] <;> omega

/-- int-ops:zero-sub -/
def IntOpsZeroSub : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intSub (0 : Int) x = Tharkun.Adapter.intNeg x

theorem intOpsZeroSub_proven : IntOpsZeroSub := by
  intro x
  simp only [intSub_eq, intNeg_eq] <;> omega

/-- int-ops:div-neg-one -/
def IntOpsDivNegOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (do (Prod.fst <$> MathInt.divmod x (-1 : Int))) (pure (Tharkun.Adapter.intNeg x) : Py _)

theorem intOpsDivNegOne_proven : IntOpsDivNegOne := by
  intro x
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x (-1)).2 (by omega)
  left
  refine ⟨_, ?_, rfl⟩
  rw [he]
  simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, intNeg_eq]
  congr 1 <;> omega

/-- int-ops:mod-neg-one -/
def IntOpsModNegOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (do (Prod.snd <$> MathInt.divmod x (-1 : Int))) (pure ((0 : Int)) : Py _)

theorem intOpsModNegOne_proven : IntOpsModNegOne := by
  intro x
  obtain ⟨q, r, he, hq, hp, hn⟩ := (divmod_floor_proven x (-1)).2 (by omega)
  left
  refine ⟨_, ?_, rfl⟩
  rw [he]
  simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
  congr 1 <;> omega

/-- int-ops:mul-zero -/
def IntOpsMulZero : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intMul x (0 : Int) = (0 : Int)

theorem intOpsMulZero_proven : IntOpsMulZero := by
  intro x
  simp only [intMul_eq] <;> grind

/-- int-ops:bnot-bnot -/
def IntOpsBnotBnot : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .xor (Tharkun.Adapter.intBit .xor x (-1 : Int)) (-1 : Int) = x

theorem intOpsBnotBnot_proven : IntOpsBnotBnot := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> rfl

/-- int-ops:bnot-add-one -/
def IntOpsBnotAddOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intBit .xor x (-1 : Int)) (1 : Int) = Tharkun.Adapter.intNeg x

theorem intOpsBnotAddOne_proven : IntOpsBnotAddOne := by
  intro x
  simp only [intAdd_eq, intNeg_eq, intBit_compl] <;> omega

/-- int-ops:bnot-neg -/
def IntOpsBnotNeg : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .xor (Tharkun.Adapter.intNeg x) (-1 : Int) = Tharkun.Adapter.intSub x (1 : Int)

theorem intOpsBnotNeg_proven : IntOpsBnotNeg := by
  intro x
  simp only [intSub_eq, intNeg_eq, intBit_compl] <;> omega

/-- int-ops:neg-one-sub -/
def IntOpsNegOneSub : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intSub (-1 : Int) x = Tharkun.Adapter.intBit .xor x (-1 : Int)

theorem intOpsNegOneSub_proven : IntOpsNegOneSub := by
  intro x
  simp only [intSub_eq, intBit_compl] <;> omega

/-- int-ops:bnot-add-self -/
def IntOpsBnotAddSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intBit .xor x (-1 : Int)) x = (-1 : Int)

theorem intOpsBnotAddSelf_proven : IntOpsBnotAddSelf := by
  intro x
  simp only [intAdd_eq, intBit_compl] <;> omega

/-- int-ops:bnot-and-self -/
def IntOpsBnotAndSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .and (Tharkun.Adapter.intBit .xor x (-1 : Int)) x = (0 : Int)

theorem intOpsBnotAndSelf_proven : IntOpsBnotAndSelf := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_zero, bitZ_minus_one]
  cases bitZ x i <;> rfl

/-- int-ops:bnot-or-self -/
def IntOpsBnotOrSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .or (Tharkun.Adapter.intBit .xor x (-1 : Int)) x = (-1 : Int)

theorem intOpsBnotOrSelf_proven : IntOpsBnotOrSelf := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> rfl

/-- int-ops:bnot-xor-self -/
def IntOpsBnotXorSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .xor (Tharkun.Adapter.intBit .xor x (-1 : Int)) x = (-1 : Int)

theorem intOpsBnotXorSelf_proven : IntOpsBnotXorSelf := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> rfl

/-- int-ops:bor-same -/
def IntOpsBorSame : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .or x x = x

theorem intOpsBorSame_proven : IntOpsBorSame := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool]
  cases bitZ x i <;> rfl

/-- int-ops:bxor-zero -/
def IntOpsBxorZero : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .xor x (0 : Int) = x

theorem intOpsBxorZero_proven : IntOpsBxorZero := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_zero]
  cases bitZ x i <;> rfl

/-- int-ops:band-minus-one -/
def IntOpsBandMinusOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .and x (-1 : Int) = x

theorem intOpsBandMinusOne_proven : IntOpsBandMinusOne := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> rfl

/-- int-ops:bor-minus-one -/
def IntOpsBorMinusOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .or x (-1 : Int) = (-1 : Int)

theorem intOpsBorMinusOne_proven : IntOpsBorMinusOne := by
  intro x
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> rfl

/-- int-ops:xor-xor-cancel -/
def IntOpsXorXorCancel : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .xor (Tharkun.Adapter.intBit .xor x y) y = x

theorem intOpsXorXorCancel_proven : IntOpsXorXorCancel := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:or-and-absorb -/
def IntOpsOrAndAbsorb : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .or x (Tharkun.Adapter.intBit .and x y) = x

theorem intOpsOrAndAbsorb_proven : IntOpsOrAndAbsorb := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:and-or-absorb -/
def IntOpsAndOrAbsorb : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .and x (Tharkun.Adapter.intBit .or x y) = x

theorem intOpsAndOrAbsorb_proven : IntOpsAndOrAbsorb := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:and-xor-x -/
def IntOpsAndXorX : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .and x (Tharkun.Adapter.intBit .xor x y) = Tharkun.Adapter.intBit .and x (Tharkun.Adapter.intBit .xor y (-1 : Int))

theorem intOpsAndXorX_proven : IntOpsAndXorX := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:band-xor-or -/
def IntOpsBandXorOr : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .xor (Tharkun.Adapter.intBit .and x y) (Tharkun.Adapter.intBit .xor x y) = Tharkun.Adapter.intBit .or x y

theorem intOpsBandXorOr_proven : IntOpsBandXorOr := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:bnot-and -/
def IntOpsBnotAnd : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .and (Tharkun.Adapter.intBit .xor x (-1 : Int)) (Tharkun.Adapter.intBit .xor y (-1 : Int)) = Tharkun.Adapter.intBit .xor (Tharkun.Adapter.intBit .or x y) (-1 : Int)

theorem intOpsBnotAnd_proven : IntOpsBnotAnd := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:bnot-or -/
def IntOpsBnotOr : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .or (Tharkun.Adapter.intBit .xor x (-1 : Int)) (Tharkun.Adapter.intBit .xor y (-1 : Int)) = Tharkun.Adapter.intBit .xor (Tharkun.Adapter.intBit .and x y) (-1 : Int)

theorem intOpsBnotOr_proven : IntOpsBnotOr := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:bnot-xor -/
def IntOpsBnotXor : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intBit .xor (Tharkun.Adapter.intBit .xor x (-1 : Int)) (Tharkun.Adapter.intBit .xor y (-1 : Int)) = Tharkun.Adapter.intBit .xor x y

theorem intOpsBnotXor_proven : IntOpsBnotXor := by
  intro x y
  apply bitZ_ext
  intro i
  simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
  cases bitZ x i <;> cases bitZ y i <;> rfl

/-- int-ops:sub-shared-add -/
def IntOpsSubSharedAdd : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intAdd x z) (Tharkun.Adapter.intAdd y z) = Tharkun.Adapter.intSub x y

theorem intOpsSubSharedAdd_proven : IntOpsSubSharedAdd := by
  intro x y z
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:add-sub-shared -/
def IntOpsAddSubShared : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intSub x y) (Tharkun.Adapter.intAdd y z) = Tharkun.Adapter.intAdd x z

theorem intOpsAddSubShared_proven : IntOpsAddSubShared := by
  intro x y z
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:add-nested-sub -/
def IntOpsAddNestedSub : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intAdd x (Tharkun.Adapter.intAdd y (Tharkun.Adapter.intSub z x)) = Tharkun.Adapter.intAdd y z

theorem intOpsAddNestedSub_proven : IntOpsAddNestedSub := by
  intro x y z
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:neg-add -/
def IntOpsNegAdd : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intNeg (Tharkun.Adapter.intAdd x y) = Tharkun.Adapter.intAdd (Tharkun.Adapter.intNeg x) (Tharkun.Adapter.intNeg y)

theorem intOpsNegAdd_proven : IntOpsNegAdd := by
  intro x y
  simp only [intAdd_eq, intNeg_eq] <;> omega

/-- int-ops:bnot-def -/
def IntOpsBnotDef : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.intBit .xor x (-1 : Int) = Tharkun.Adapter.intSub (Tharkun.Adapter.intNeg x) (1 : Int)

theorem intOpsBnotDef_proven : IntOpsBnotDef := by
  intro x
  simp only [intSub_eq, intNeg_eq, intBit_compl] <;> omega

/-- int-ops:add-assoc -/
def IntOpsAddAssoc : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intAdd x y) z = Tharkun.Adapter.intAdd x (Tharkun.Adapter.intAdd y z)

theorem intOpsAddAssoc_proven : IntOpsAddAssoc := by
  intro x y z
  simp only [intAdd_eq] <;> omega

/-- int-ops:mul-assoc -/
def IntOpsMulAssoc : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intMul (Tharkun.Adapter.intMul x y) z = Tharkun.Adapter.intMul x (Tharkun.Adapter.intMul y z)

theorem intOpsMulAssoc_proven : IntOpsMulAssoc := by
  intro x y z
  simp only [intMul_eq] <;> grind

/-- int-ops:mul-distrib-add-left -/
def IntOpsMulDistribAddLeft : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intMul x (Tharkun.Adapter.intAdd y z) = Tharkun.Adapter.intAdd (Tharkun.Adapter.intMul x y) (Tharkun.Adapter.intMul x z)

theorem intOpsMulDistribAddLeft_proven : IntOpsMulDistribAddLeft := by
  intro x y z
  simp only [intAdd_eq, intMul_eq] <;> grind

/-- int-ops:mul-distrib-add-right -/
def IntOpsMulDistribAddRight : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intMul (Tharkun.Adapter.intAdd x y) z = Tharkun.Adapter.intAdd (Tharkun.Adapter.intMul x z) (Tharkun.Adapter.intMul y z)

theorem intOpsMulDistribAddRight_proven : IntOpsMulDistribAddRight := by
  intro x y z
  simp only [intAdd_eq, intMul_eq] <;> grind

/-- int-ops:mul-distrib-sub -/
def IntOpsMulDistribSub : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intMul x (Tharkun.Adapter.intSub y z) = Tharkun.Adapter.intSub (Tharkun.Adapter.intMul x y) (Tharkun.Adapter.intMul x z)

theorem intOpsMulDistribSub_proven : IntOpsMulDistribSub := by
  intro x y z
  simp only [intSub_eq, intMul_eq] <;> grind

/-- int-ops:sub-add-shift -/
def IntOpsSubAddShift : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intSub x y) z = Tharkun.Adapter.intAdd x (Tharkun.Adapter.intSub z y)

theorem intOpsSubAddShift_proven : IntOpsSubAddShift := by
  intro x y z
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:sub-add-assoc -/
def IntOpsSubAddAssoc : Prop :=
  ∀ (x : Int) (y : Int) (z : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intAdd x y) z = Tharkun.Adapter.intAdd x (Tharkun.Adapter.intSub y z)

theorem intOpsSubAddAssoc_proven : IntOpsSubAddAssoc := by
  intro x y z
  simp only [intAdd_eq, intSub_eq] <;> omega

/-- int-ops:mul-add-factor -/
def IntOpsMulAddFactor : Prop :=
  ∀ (a : Int) (x : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intMul a x) a = Tharkun.Adapter.intMul a (Tharkun.Adapter.intAdd x (1 : Int))

theorem intOpsMulAddFactor_proven : IntOpsMulAddFactor := by
  intro a x
  simp only [intAdd_eq, intMul_eq] <;> grind

/-- int-relations:lt-implies-ne -/
def IntRelationsLtImpliesNe : Prop :=
  ∀ (a : Int) (b : Int) (w0 : Tharkun.Adapter.richCmp .lt a b = true),
    a ≠ b

theorem intRelationsLtImpliesNe_proven : IntRelationsLtImpliesNe := by
  intro a b h0
  simp only [richCmp, longRichcompareExact_proven.1 0 1 _ _ _ (by simp), intCmp,
    beq_iff_eq, RichOut.bool.injEq, decide_eq_true_eq] at *
  omega

/-- int-relations:lt-lte-trans -/
def IntRelationsLtLteTrans : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (w0 : Tharkun.Adapter.richCmp .lt a b = true) (w1 : Tharkun.Adapter.richCmp .le b c = true),
    a < c

theorem intRelationsLtLteTrans_proven : IntRelationsLtLteTrans := by
  intro a b c h0 h1
  simp only [richCmp, longRichcompareExact_proven.1 0 1 _ _ _ (by simp), intCmp,
    beq_iff_eq, RichOut.bool.injEq, decide_eq_true_eq] at *
  omega

/-- int-relations:lt-trans -/
def IntRelationsLtTrans : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (w0 : Tharkun.Adapter.richCmp .lt a b = true) (w1 : Tharkun.Adapter.richCmp .lt b c = true),
    a < c

theorem intRelationsLtTrans_proven : IntRelationsLtTrans := by
  intro a b c h0 h1
  simp only [richCmp, longRichcompareExact_proven.1 0 1 _ _ _ (by simp), intCmp,
    beq_iff_eq, RichOut.bool.injEq, decide_eq_true_eq] at *
  omega

/-- int-relations:lte-lt-trans -/
def IntRelationsLteLtTrans : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (w0 : Tharkun.Adapter.richCmp .le a b = true) (w1 : Tharkun.Adapter.richCmp .lt b c = true),
    a < c

theorem intRelationsLteLtTrans_proven : IntRelationsLteLtTrans := by
  intro a b c h0 h1
  simp only [richCmp, longRichcompareExact_proven.1 0 1 _ _ _ (by simp), intCmp,
    beq_iff_eq, RichOut.bool.injEq, decide_eq_true_eq] at *
  omega

/-- int-relations:lte-trans -/
def IntRelationsLteTrans : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (w0 : Tharkun.Adapter.richCmp .le a b = true) (w1 : Tharkun.Adapter.richCmp .le b c = true),
    a ≤ c

theorem intRelationsLteTrans_proven : IntRelationsLteTrans := by
  intro a b c h0 h1
  simp only [richCmp, longRichcompareExact_proven.1 0 1 _ _ _ (by simp), intCmp,
    beq_iff_eq, RichOut.bool.injEq, decide_eq_true_eq] at *
  omega

/-- int-relations:triangle -/
def IntRelationsTriangle : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinSeq.builtinAbs (x + y)) ≤ ((BuiltinSeq.builtinAbs x) + (BuiltinSeq.builtinAbs y))

theorem intRelationsTriangle_proven : IntRelationsTriangle := by
  intro x y
  simp only [BuiltinSeq.absExact_proven _] <;> omega

/-- int-ops:floordiv-met-mod -/
def IntOpsFloordivMetMod : Prop :=
  ∀ (x : Int) (y : Int) (w0 : (y ≠ (0 : Int))),
    Tharkun.Adapter.Agree (do (Prod.fst <$> MathInt.divmod x y)) (do (Prod.fst <$> MathInt.divmod (Tharkun.Adapter.intSub x (← (Prod.snd <$> MathInt.divmod x y))) y))

theorem intOpsFloordivMetMod_proven : IntOpsFloordivMetMod := by
  intro x y hy
  obtain ⟨q, r, he, hq, _, _⟩ := (divmod_floor_proven x y).2 hy
  obtain ⟨u, v, hu, heq, hp, hn⟩ := (divmod_floor_proven (x - r) y).2 hy
  have same : u = q := by
    by_cases h : 0 < y
    · have := hp h
      by_cases hlt : u < q
      · have hb := Int.mul_le_mul_of_nonneg_right (show u + 1 ≤ q by omega) (by omega : 0 ≤ y)
        rw [Int.add_mul, Int.one_mul] at hb
        omega
      · have hb := Int.mul_le_mul_of_nonneg_right (show q ≤ u by omega) (by omega : 0 ≤ y)
        have eq : u * y = q * y := by omega
        exact Int.eq_of_mul_eq_mul_right hy eq
    · have := hn (by omega)
      by_cases hlt : u < q
      · have hb := Int.mul_le_mul_of_nonpos_right (show u + 1 ≤ q by omega) (by omega : y ≤ 0)
        rw [Int.add_mul, Int.one_mul] at hb
        omega
      · have hb := Int.mul_le_mul_of_nonpos_right (show q ≤ u by omega) (by omega : y ≤ 0)
        have eq : u * y = q * y := by omega
        exact Int.eq_of_mul_eq_mul_right hy eq
  refine Or.inl ⟨q, ?_, ?_⟩
  · rw [he]; rfl
  · simp only [he, Functor.map, Except.map, bind, Except.bind, intSub_eq, hu, same]

end PyLean.Tharkun
