import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open Adapter LongObj MathInt
set_option maxRecDepth 8192

private theorem cmp (op : RichOp) (x y : Int) :
    richCmp op x y = intCmp op x y := by
  unfold richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  cases intCmp op x y <;> rfl

/-- int-bounds:and-subsume-ge -/
def IntBoundsAndSubsumeGe : Prop :=
  ∀ (v : Int) (i : Int) (j : Int) (w0 : (i > j)),
    Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .ge v i) (Tharkun.Adapter.richCmp .ge v j) (Tharkun.Adapter.richCmp .ge v i) = Tharkun.Adapter.richCmp .ge v i

theorem intBoundsAndSubsumeGe_proven : IntBoundsAndSubsumeGe := by
  intro v i j h
  simp [choose_eq, cmp, intCmp] <;> omega

/-- int-bounds:and-subsume-gt -/
def IntBoundsAndSubsumeGt : Prop :=
  ∀ (v : Int) (i : Int) (j : Int) (w0 : (i > j)),
    Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .gt v i) (Tharkun.Adapter.richCmp .gt v j) (Tharkun.Adapter.richCmp .gt v i) = Tharkun.Adapter.richCmp .gt v i

theorem intBoundsAndSubsumeGt_proven : IntBoundsAndSubsumeGt := by
  intro v i j h
  simp [choose_eq, cmp, intCmp] <;> omega

/-- int-bounds:and-subsume-le -/
def IntBoundsAndSubsumeLe : Prop :=
  ∀ (v : Int) (i : Int) (j : Int) (w0 : (i < j)),
    Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .le v i) (Tharkun.Adapter.richCmp .le v j) (Tharkun.Adapter.richCmp .le v i) = Tharkun.Adapter.richCmp .le v i

theorem intBoundsAndSubsumeLe_proven : IntBoundsAndSubsumeLe := by
  intro v i j h
  simp [choose_eq, cmp, intCmp] <;> omega

/-- int-bounds:and-subsume-lt -/
def IntBoundsAndSubsumeLt : Prop :=
  ∀ (v : Int) (i : Int) (j : Int) (w0 : (i < j)),
    Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .lt v i) (Tharkun.Adapter.richCmp .lt v j) (Tharkun.Adapter.richCmp .lt v i) = Tharkun.Adapter.richCmp .lt v i

theorem intBoundsAndSubsumeLt_proven : IntBoundsAndSubsumeLt := by
  intro v i j h
  simp [choose_eq, cmp, intCmp] <;> omega

/-- int-ops:select-add -/
def IntOpsSelectAdd : Prop :=
  ∀ (a : Int) (b : Int) (c : Bool) (k : Int),
    Tharkun.Adapter.choose c (Tharkun.Adapter.intAdd a k) (Tharkun.Adapter.intAdd b k) = Tharkun.Adapter.intAdd (Tharkun.Adapter.choose c a b) k

theorem intOpsSelectAdd_proven : IntOpsSelectAdd := by
  intro a b c k
  cases c <;> rfl

/-- int-ops:select-false -/
def IntOpsSelectFalse : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.choose false a b = b

theorem intOpsSelectFalse_proven : IntOpsSelectFalse := by
  intro a b
  rfl

/-- int-ops:select-max -/
def IntOpsSelectMax : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .lt a b) b a = (BuiltinCmp.maximum a b [])

theorem intOpsSelectMax_proven : IntOpsSelectMax := by
  intro a b
  simp only [choose_eq, cmp, intCmp, decide_eq_true_eq, BuiltinCmp.maximum, BuiltinCmp.scan,
    BuiltinCmp.better_eq, ↓reduceIte]
  all_goals split <;> split <;> omega

/-- int-ops:select-min -/
def IntOpsSelectMin : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.choose (Tharkun.Adapter.richCmp .lt a b) a b = BuiltinCmp.scan false a [b]

theorem intOpsSelectMin_proven : IntOpsSelectMin := by
  intro a b
  simp only [choose_eq, cmp, intCmp, decide_eq_true_eq, BuiltinCmp.scan,
    BuiltinCmp.better_eq, Bool.false_eq_true, ↓reduceIte]
  all_goals split <;> split <;> omega

/-- int-ops:select-mul -/
def IntOpsSelectMul : Prop :=
  ∀ (a : Int) (b : Int) (c : Bool) (k : Int),
    Tharkun.Adapter.choose c (Tharkun.Adapter.intMul a k) (Tharkun.Adapter.intMul b k) = Tharkun.Adapter.intMul (Tharkun.Adapter.choose c a b) k

theorem intOpsSelectMul_proven : IntOpsSelectMul := by
  intro a b c k
  cases c <;> rfl

/-- int-ops:select-neg -/
def IntOpsSelectNeg : Prop :=
  ∀ (a : Int) (b : Int) (c : Bool),
    Tharkun.Adapter.choose c (Tharkun.Adapter.intNeg a) (Tharkun.Adapter.intNeg b) = Tharkun.Adapter.intNeg (Tharkun.Adapter.choose c a b)

theorem intOpsSelectNeg_proven : IntOpsSelectNeg := by
  intro a b c
  cases c <;> rfl

/-- int-ops:select-not-swap -/
def IntOpsSelectNotSwap : Prop :=
  ∀ (a : Int) (b : Int) (c : Bool),
    Tharkun.Adapter.choose (Tharkun.Adapter.boolNot c) a b = Tharkun.Adapter.choose c b a

theorem intOpsSelectNotSwap_proven : IntOpsSelectNotSwap := by
  intro a b c
  cases c <;> rfl

/-- int-ops:select-same -/
def IntOpsSelectSame : Prop :=
  ∀ (a : Int) (c : Bool),
    Tharkun.Adapter.choose c a a = a

theorem intOpsSelectSame_proven : IntOpsSelectSame := by
  intro a c
  cases c <;> rfl

/-- int-ops:select-true -/
def IntOpsSelectTrue : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.choose true a b = a

theorem intOpsSelectTrue_proven : IntOpsSelectTrue := by
  intro a b
  rfl

/-- int-relations:bool-and-absorb-or -/
def IntRelationsBoolAndAbsorbOr : Prop :=
  ∀ (a : Bool) (b : Bool),
    Tharkun.Adapter.choose a (Tharkun.Adapter.choose a a b) a = a

theorem intRelationsBoolAndAbsorbOr_proven : IntRelationsBoolAndAbsorbOr := by
  intro a b
  cases a <;> cases b <;> rfl

/-- int-relations:bool-and-assoc -/
def IntRelationsBoolAndAssoc : Prop :=
  ∀ (a : Bool) (b : Bool) (c : Bool),
    Tharkun.Adapter.choose (Tharkun.Adapter.choose a b a) c (Tharkun.Adapter.choose a b a) = Tharkun.Adapter.choose a (Tharkun.Adapter.choose b c b) a

theorem intRelationsBoolAndAssoc_proven : IntRelationsBoolAndAssoc := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

/-- int-relations:bool-and-comm -/
def IntRelationsBoolAndComm : Prop :=
  ∀ (a : Bool) (b : Bool),
    Tharkun.Adapter.choose a b a = Tharkun.Adapter.choose b a b

theorem intRelationsBoolAndComm_proven : IntRelationsBoolAndComm := by
  intro a b
  cases a <;> cases b <;> rfl

/-- int-relations:bool-and-false -/
def IntRelationsBoolAndFalse : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.choose a false a = false

theorem intRelationsBoolAndFalse_proven : IntRelationsBoolAndFalse := by
  intro a
  cases a <;> rfl

/-- int-relations:bool-and-idem -/
def IntRelationsBoolAndIdem : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.choose a a a = a

theorem intRelationsBoolAndIdem_proven : IntRelationsBoolAndIdem := by
  intro a
  cases a <;> rfl

/-- int-relations:bool-and-not-self -/
def IntRelationsBoolAndNotSelf : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.choose a (Tharkun.Adapter.boolNot a) a = false

theorem intRelationsBoolAndNotSelf_proven : IntRelationsBoolAndNotSelf := by
  intro a
  cases a <;> rfl

/-- int-relations:bool-and-true -/
def IntRelationsBoolAndTrue : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.choose a true a = a

theorem intRelationsBoolAndTrue_proven : IntRelationsBoolAndTrue := by
  intro a
  cases a <;> rfl

/-- int-relations:bool-demorgan-and -/
def IntRelationsBoolDemorganAnd : Prop :=
  ∀ (a : Bool) (b : Bool),
    Tharkun.Adapter.boolNot (Tharkun.Adapter.choose a b a) = Tharkun.Adapter.choose (Tharkun.Adapter.boolNot a) (Tharkun.Adapter.boolNot a) (Tharkun.Adapter.boolNot b)

theorem intRelationsBoolDemorganAnd_proven : IntRelationsBoolDemorganAnd := by
  intro a b
  cases a <;> cases b <;> rfl

/-- int-relations:bool-demorgan-or -/
def IntRelationsBoolDemorganOr : Prop :=
  ∀ (a : Bool) (b : Bool),
    Tharkun.Adapter.boolNot (Tharkun.Adapter.choose a a b) = Tharkun.Adapter.choose (Tharkun.Adapter.boolNot a) (Tharkun.Adapter.boolNot b) (Tharkun.Adapter.boolNot a)

theorem intRelationsBoolDemorganOr_proven : IntRelationsBoolDemorganOr := by
  intro a b
  cases a <;> cases b <;> rfl

/-- int-relations:bool-eq-true -/
def IntRelationsBoolEqTrue : Prop :=
  ∀ (b : Bool),
    Tharkun.Adapter.boolEq b true = b

theorem intRelationsBoolEqTrue_proven : IntRelationsBoolEqTrue := by
  intro b
  cases b <;> rfl

/-- int-relations:bool-not-not -/
def IntRelationsBoolNotNot : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.boolNot (Tharkun.Adapter.boolNot a) = a

theorem intRelationsBoolNotNot_proven : IntRelationsBoolNotNot := by
  intro a
  cases a <;> rfl

/-- int-relations:bool-or-absorb-and -/
def IntRelationsBoolOrAbsorbAnd : Prop :=
  ∀ (a : Bool) (b : Bool),
    Tharkun.Adapter.choose a a (Tharkun.Adapter.choose a b a) = a

theorem intRelationsBoolOrAbsorbAnd_proven : IntRelationsBoolOrAbsorbAnd := by
  intro a b
  cases a <;> cases b <;> rfl

/-- int-relations:bool-or-assoc -/
def IntRelationsBoolOrAssoc : Prop :=
  ∀ (a : Bool) (b : Bool) (c : Bool),
    Tharkun.Adapter.choose (Tharkun.Adapter.choose a a b) (Tharkun.Adapter.choose a a b) c = Tharkun.Adapter.choose a a (Tharkun.Adapter.choose b b c)

theorem intRelationsBoolOrAssoc_proven : IntRelationsBoolOrAssoc := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

/-- int-relations:bool-or-comm -/
def IntRelationsBoolOrComm : Prop :=
  ∀ (a : Bool) (b : Bool),
    Tharkun.Adapter.choose a a b = Tharkun.Adapter.choose b b a

theorem intRelationsBoolOrComm_proven : IntRelationsBoolOrComm := by
  intro a b
  cases a <;> cases b <;> rfl

/-- int-relations:bool-or-false -/
def IntRelationsBoolOrFalse : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.choose a a false = a

theorem intRelationsBoolOrFalse_proven : IntRelationsBoolOrFalse := by
  intro a
  cases a <;> rfl

/-- int-relations:bool-or-idem -/
def IntRelationsBoolOrIdem : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.choose a a a = a

theorem intRelationsBoolOrIdem_proven : IntRelationsBoolOrIdem := by
  intro a
  cases a <;> rfl

/-- int-relations:bool-or-not-self -/
def IntRelationsBoolOrNotSelf : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.choose a a (Tharkun.Adapter.boolNot a) = true

theorem intRelationsBoolOrNotSelf_proven : IntRelationsBoolOrNotSelf := by
  intro a
  cases a <;> rfl

/-- int-relations:bool-or-true -/
def IntRelationsBoolOrTrue : Prop :=
  ∀ (a : Bool),
    Tharkun.Adapter.choose a a true = true

theorem intRelationsBoolOrTrue_proven : IntRelationsBoolOrTrue := by
  intro a
  cases a <;> rfl

/-- int-relations:eq-self -/
def IntRelationsEqSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.richCmp .eq x x = true

theorem intRelationsEqSelf_proven : IntRelationsEqSelf := by
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [cmp, intCmp] <;> omega

/-- int-relations:le-self -/
def IntRelationsLeSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.richCmp .le x x = true

theorem intRelationsLeSelf_proven : IntRelationsLeSelf := by
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [cmp, intCmp] <;> omega

/-- int-relations:lt-self -/
def IntRelationsLtSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.richCmp .lt x x = false

theorem intRelationsLtSelf_proven : IntRelationsLtSelf := by
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [cmp, intCmp] <;> omega

/-- int-relations:ne-self -/
def IntRelationsNeSelf : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.richCmp .ne x x = false

theorem intRelationsNeSelf_proven : IntRelationsNeSelf := by
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [cmp, intCmp] <;> omega

/-- int-relations:not-eq -/
def IntRelationsNotEq : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.boolNot (Tharkun.Adapter.richCmp .eq a b) = Tharkun.Adapter.richCmp .ne a b

theorem intRelationsNotEq_proven : IntRelationsNotEq := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp [boolNot_eq, cmp, intCmp] <;> omega

/-- int-relations:not-ge -/
def IntRelationsNotGe : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.boolNot (Tharkun.Adapter.richCmp .ge a b) = Tharkun.Adapter.richCmp .lt a b

theorem intRelationsNotGe_proven : IntRelationsNotGe := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp [boolNot_eq, cmp, intCmp] <;> omega

/-- int-relations:not-gt -/
def IntRelationsNotGt : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.boolNot (Tharkun.Adapter.richCmp .gt a b) = Tharkun.Adapter.richCmp .le a b

theorem intRelationsNotGt_proven : IntRelationsNotGt := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp [boolNot_eq, cmp, intCmp] <;> omega

/-- int-relations:not-le -/
def IntRelationsNotLe : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.boolNot (Tharkun.Adapter.richCmp .le a b) = Tharkun.Adapter.richCmp .gt a b

theorem intRelationsNotLe_proven : IntRelationsNotLe := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp [boolNot_eq, cmp, intCmp] <;> omega

/-- int-relations:not-lt -/
def IntRelationsNotLt : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.boolNot (Tharkun.Adapter.richCmp .lt a b) = Tharkun.Adapter.richCmp .ge a b

theorem intRelationsNotLt_proven : IntRelationsNotLt := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp [boolNot_eq, cmp, intCmp] <;> omega

end PyLean.Tharkun
