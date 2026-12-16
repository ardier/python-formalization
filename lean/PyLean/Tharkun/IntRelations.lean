import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open LongObj

/-- int-relations:lt-flip -/
def IntRelationsLtFlip : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.richCmp .lt a b = Tharkun.Adapter.richCmp .gt b a

theorem intRelationsLtFlip_proven : IntRelationsLtFlip := by
  intro a b
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]

/-- int-relations:gt-flip -/
def IntRelationsGtFlip : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.richCmp .gt a b = Tharkun.Adapter.richCmp .lt b a

theorem intRelationsGtFlip_proven : IntRelationsGtFlip := by
  intro a b
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]

/-- int-relations:le-flip -/
def IntRelationsLeFlip : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.richCmp .le a b = Tharkun.Adapter.richCmp .ge b a

theorem intRelationsLeFlip_proven : IntRelationsLeFlip := by
  intro a b
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]

/-- int-relations:ge-flip -/
def IntRelationsGeFlip : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.richCmp .ge a b = Tharkun.Adapter.richCmp .le b a

theorem intRelationsGeFlip_proven : IntRelationsGeFlip := by
  intro a b
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]

/-- int-relations:eq-symm -/
def IntRelationsEqSymm : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.richCmp .eq a b = Tharkun.Adapter.richCmp .eq b a

theorem intRelationsEqSymm_proven : IntRelationsEqSymm := by
  intro a b
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:ne-symm -/
def IntRelationsNeSymm : Prop :=
  ∀ (a : Int) (b : Int),
    Tharkun.Adapter.richCmp .ne a b = Tharkun.Adapter.richCmp .ne b a

theorem intRelationsNeSymm_proven : IntRelationsNeSymm := by
  intro a b
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-add-lt -/
def IntRelationsLinAddLt : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .lt (t + k) c = Tharkun.Adapter.richCmp .lt t (c - k)

theorem intRelationsLinAddLt_proven : IntRelationsLinAddLt := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-sub-lt -/
def IntRelationsLinSubLt : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .lt (t - k) c = Tharkun.Adapter.richCmp .lt t (c + k)

theorem intRelationsLinSubLt_proven : IntRelationsLinSubLt := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-add-le -/
def IntRelationsLinAddLe : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .le (t + k) c = Tharkun.Adapter.richCmp .le t (c - k)

theorem intRelationsLinAddLe_proven : IntRelationsLinAddLe := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-sub-le -/
def IntRelationsLinSubLe : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .le (t - k) c = Tharkun.Adapter.richCmp .le t (c + k)

theorem intRelationsLinSubLe_proven : IntRelationsLinSubLe := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-add-gt -/
def IntRelationsLinAddGt : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .gt (t + k) c = Tharkun.Adapter.richCmp .gt t (c - k)

theorem intRelationsLinAddGt_proven : IntRelationsLinAddGt := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-sub-gt -/
def IntRelationsLinSubGt : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .gt (t - k) c = Tharkun.Adapter.richCmp .gt t (c + k)

theorem intRelationsLinSubGt_proven : IntRelationsLinSubGt := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-add-ge -/
def IntRelationsLinAddGe : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .ge (t + k) c = Tharkun.Adapter.richCmp .ge t (c - k)

theorem intRelationsLinAddGe_proven : IntRelationsLinAddGe := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-sub-ge -/
def IntRelationsLinSubGe : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .ge (t - k) c = Tharkun.Adapter.richCmp .ge t (c + k)

theorem intRelationsLinSubGe_proven : IntRelationsLinSubGe := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-add-eq -/
def IntRelationsLinAddEq : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .eq (t + k) c = Tharkun.Adapter.richCmp .eq t (c - k)

theorem intRelationsLinAddEq_proven : IntRelationsLinAddEq := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-sub-eq -/
def IntRelationsLinSubEq : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .eq (t - k) c = Tharkun.Adapter.richCmp .eq t (c + k)

theorem intRelationsLinSubEq_proven : IntRelationsLinSubEq := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-add-ne -/
def IntRelationsLinAddNe : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .ne (t + k) c = Tharkun.Adapter.richCmp .ne t (c - k)

theorem intRelationsLinAddNe_proven : IntRelationsLinAddNe := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lin-sub-ne -/
def IntRelationsLinSubNe : Prop :=
  ∀ (t : Int) (k : Int) (c : Int),
    Tharkun.Adapter.richCmp .ne (t - k) c = Tharkun.Adapter.richCmp .ne t (c + k)

theorem intRelationsLinSubNe_proven : IntRelationsLinSubNe := by
  intro t k c
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lt-iff-le-pred -/
def IntRelationsLtIffLePred : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .lt x y = Tharkun.Adapter.richCmp .le x (y - (1 : Int))

theorem intRelationsLtIffLePred_proven : IntRelationsLtIffLePred := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:le-iff-lt-succ -/
def IntRelationsLeIffLtSucc : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .le x y = Tharkun.Adapter.richCmp .lt x (y + (1 : Int))

theorem intRelationsLeIffLtSucc_proven : IntRelationsLeIffLtSucc := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lt-iff-add-one-le -/
def IntRelationsLtIffAddOneLe : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .lt x y = Tharkun.Adapter.richCmp .le (x + (1 : Int)) y

theorem intRelationsLtIffAddOneLe_proven : IntRelationsLtIffAddOneLe := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:gt-iff-succ-ge -/
def IntRelationsGtIffSuccGe : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .gt x y = Tharkun.Adapter.richCmp .ge (x - (1 : Int)) y

theorem intRelationsGtIffSuccGe_proven : IntRelationsGtIffSuccGe := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:ge-iff-lt-succ -/
def IntRelationsGeIffLtSucc : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .ge x y = Tharkun.Adapter.richCmp .lt y (x + (1 : Int))

theorem intRelationsGeIffLtSucc_proven : IntRelationsGeIffLtSucc := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:eq-sub-zero -/
def IntRelationsEqSubZero : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .eq (x - y) (0 : Int) = Tharkun.Adapter.richCmp .eq x y

theorem intRelationsEqSubZero_proven : IntRelationsEqSubZero := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:eq-add-cancel -/
def IntRelationsEqAddCancel : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .eq (x + y) y = Tharkun.Adapter.richCmp .eq x (0 : Int)

theorem intRelationsEqAddCancel_proven : IntRelationsEqAddCancel := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:eq-neg -/
def IntRelationsEqNeg : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .eq (-x) (-y) = Tharkun.Adapter.richCmp .eq x y

theorem intRelationsEqNeg_proven : IntRelationsEqNeg := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:le-neg-flip -/
def IntRelationsLeNegFlip : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .le x y = Tharkun.Adapter.richCmp .le (-y) (-x)

theorem intRelationsLeNegFlip_proven : IntRelationsLeNegFlip := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lt-neg-flip -/
def IntRelationsLtNegFlip : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.richCmp .lt x y = Tharkun.Adapter.richCmp .lt (-y) (-x)

theorem intRelationsLtNegFlip_proven : IntRelationsLtNegFlip := by
  intro x y
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:lt-zero-le-negone -/
def IntRelationsLtZeroLeNegone : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.richCmp .lt x (0 : Int) = Tharkun.Adapter.richCmp .le x (-1 : Int)

theorem intRelationsLtZeroLeNegone_proven : IntRelationsLtZeroLeNegone := by
  intro x
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:le-zero-lt-one -/
def IntRelationsLeZeroLtOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.richCmp .le x (0 : Int) = Tharkun.Adapter.richCmp .lt x (1 : Int)

theorem intRelationsLeZeroLtOne_proven : IntRelationsLeZeroLtOne := by
  intro x
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:gt-zero-ge-one -/
def IntRelationsGtZeroGeOne : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.richCmp .gt x (0 : Int) = Tharkun.Adapter.richCmp .ge x (1 : Int)

theorem intRelationsGtZeroGeOne_proven : IntRelationsGtZeroGeOne := by
  intro x
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

/-- int-relations:ge-zero-gt-negone -/
def IntRelationsGeZeroGtNegone : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.richCmp .ge x (0 : Int) = Tharkun.Adapter.richCmp .gt x (-1 : Int)

theorem intRelationsGeZeroGtNegone_proven : IntRelationsGeZeroGtNegone := by
  intro x
  unfold Adapter.richCmp
  rw [longRichcompareExact_proven.1 0 1 _ _ _ (by simp), longRichcompareExact_proven.1 0 1 _ _ _ (by simp)]
  simp only [intCmp]
  apply congrArg (fun b => (RichOut.bool b == RichOut.bool true))
  apply decide_eq_decide.mpr
  omega

end PyLean.Tharkun
