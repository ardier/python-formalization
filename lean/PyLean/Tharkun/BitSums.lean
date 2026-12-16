import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open Adapter LongObj MathInt
set_option maxRecDepth 8192

/-- int-ops:and-plus-or -/
def IntOpsAndPlusOr : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intBit .and x y) (Tharkun.Adapter.intBit .or x y) = Tharkun.Adapter.intAdd x y

theorem intOpsAndPlusOr_proven : IntOpsAndPlusOr := by
  have bitZ_zero' (z : Int) : PyLean.LongObj.bitZ z 0 = decide (z % 2 = 1) := by
    simp [PyLean.LongObj.bitZ]

  have shift_bit (a c : Int) (i : Nat) (hc0 : 0 ≤ c) (hc2 : c < 2) :
      PyLean.LongObj.bitZ (2*a + c) (i+1) = PyLean.LongObj.bitZ a i := by
    unfold PyLean.LongObj.bitZ
    have hpow : (2 : Int) ^ (i+1) = 2 * 2^i := by rw [Int.pow_succ, Int.mul_comm]
    rw [hpow]
    have hdiv : (2*a + c) / (2 * 2^i) = a / 2^i := by
      rw [← Int.ediv_ediv_of_nonneg (y := (2:Int)) (z := (2:Int)^i) (by decide)]
      have h2 : (2*a + c) / 2 = a := by
        rw [Int.add_comm (2*a) c, show 2*a = a*2 by rw [Int.mul_comm]]
        rw [Int.add_mul_ediv_right _ _ (by decide : (2:Int) ≠ 0)]
        rw [Int.ediv_eq_zero_of_lt hc0 hc2]
        omega
      rw [h2]
    rw [hdiv]

  have bit_rec (x : Int) (i : Nat) : PyLean.LongObj.bitZ x (i+1) = PyLean.LongObj.bitZ (x/2) i := by
    have hx : x = 2*(x/2) + x%2 := by
      have := Int.emod_add_mul_ediv x 2
      omega
    calc
      PyLean.LongObj.bitZ x (i+1) = PyLean.LongObj.bitZ (2*(x/2) + x%2) (i+1) := congrArg (fun z => PyLean.LongObj.bitZ z (i+1)) hx
      _ = PyLean.LongObj.bitZ (x/2) i := shift_bit (x/2) (x%2) i
        (Int.emod_nonneg x (by decide : (2:Int) ≠ 0))
        (Int.emod_lt_of_pos x (by decide : (0:Int) < 2))

  have intBit_rec (op : PyLean.LongObj.BitOp) (x y : Int) :
      PyLean.Tharkun.Adapter.intBit op x y = 2 * PyLean.Tharkun.Adapter.intBit op (x/2) (y/2) +
        (if op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0) := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    cases i with
    | zero =>
      rw [PyLean.Tharkun.Adapter.intBit_eq]
      rw [show PyLean.LongObj.bitZ (2 * PyLean.Tharkun.Adapter.intBit op (x/2) (y/2) +
        (if op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0)) 0 =
        decide ((2 * PyLean.Tharkun.Adapter.intBit op (x/2) (y/2) +
        (if op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0)) % 2 = 1) from bitZ_zero' _]
      have hmod : (2 * PyLean.Tharkun.Adapter.intBit op (x/2) (y/2) +
          (if op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0)) % 2 =
          (if op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0) % 2 := by
        rw [Int.add_comm, show 2 * PyLean.Tharkun.Adapter.intBit op (x/2) (y/2) =
          PyLean.Tharkun.Adapter.intBit op (x/2) (y/2) * 2 by rw [Int.mul_comm]]
        exact Int.add_mul_emod_self_right _ _ _
      rw [hmod]
      by_cases h : op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0)
      · simp [h]
      · simp [h]
    | succ j =>
      rw [PyLean.Tharkun.Adapter.intBit_eq]
      have hc0 : 0 ≤ (if op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0) := by
        by_cases h : op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) <;> simp [h]
      have hc2 : (if op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0) < 2 := by
        by_cases h : op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) <;> simp [h]
      rw [shift_bit (PyLean.Tharkun.Adapter.intBit op (x/2) (y/2))
        (if op.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0) j hc0 hc2]
      rw [PyLean.Tharkun.Adapter.intBit_eq]
      rw [bit_rec x j, bit_rec y j]

  have and_zero_left (y : Int) : PyLean.Tharkun.Adapter.intBit .and (0:Int) y = 0 := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    rw [PyLean.Tharkun.Adapter.intBit_eq, PyLean.Tharkun.Adapter.bitZ_zero]
    simp [PyLean.LongObj.BitOp.bool]

  have or_zero_left (y : Int) : PyLean.Tharkun.Adapter.intBit .or (0:Int) y = y := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    rw [PyLean.Tharkun.Adapter.intBit_eq, PyLean.Tharkun.Adapter.bitZ_zero]
    cases PyLean.LongObj.bitZ y i <;> rfl

  have and_neg_one_left (y : Int) : PyLean.Tharkun.Adapter.intBit .and (-1:Int) y = y := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    rw [PyLean.Tharkun.Adapter.intBit_eq, PyLean.Tharkun.Adapter.bitZ_minus_one]
    cases PyLean.LongObj.bitZ y i <;> rfl

  have or_neg_one_left (y : Int) : PyLean.Tharkun.Adapter.intBit .or (-1:Int) y = -1 := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    rw [PyLean.Tharkun.Adapter.intBit_eq, PyLean.Tharkun.Adapter.bitZ_minus_one]
    simp [PyLean.LongObj.BitOp.bool]

  have and_zero_right (x : Int) : PyLean.Tharkun.Adapter.intBit .and x (0:Int) = 0 := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    rw [PyLean.Tharkun.Adapter.intBit_eq, PyLean.Tharkun.Adapter.bitZ_zero]
    simp [PyLean.LongObj.BitOp.bool]

  have or_zero_right (x : Int) : PyLean.Tharkun.Adapter.intBit .or x (0:Int) = x := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    rw [PyLean.Tharkun.Adapter.intBit_eq, PyLean.Tharkun.Adapter.bitZ_zero]
    cases PyLean.LongObj.bitZ x i <;> rfl

  have and_neg_one_right (x : Int) : PyLean.Tharkun.Adapter.intBit .and x (-1:Int) = x := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    rw [PyLean.Tharkun.Adapter.intBit_eq, PyLean.Tharkun.Adapter.bitZ_minus_one]
    cases PyLean.LongObj.bitZ x i <;> rfl

  have or_neg_one_right (x : Int) : PyLean.Tharkun.Adapter.intBit .or x (-1:Int) = -1 := by
    apply PyLean.Tharkun.Adapter.bitZ_ext
    intro i
    rw [PyLean.Tharkun.Adapter.intBit_eq, PyLean.Tharkun.Adapter.bitZ_minus_one]
    simp [PyLean.LongObj.BitOp.bool]

  have div2_lt_natAbs (x : Int) (hx0 : x ≠ 0) (hxm1 : x ≠ -1) :
      (x/2).natAbs < x.natAbs := by
    by_cases hx : 0 ≤ x
    · have hpos : 0 < x := by omega
      have hlt : x / 2 < x := Int.ediv_lt_self_of_pos_of_ne_one hpos (by decide)
      have hq0 : 0 ≤ x / 2 := Int.ediv_nonneg_of_nonneg_of_nonneg hx (by decide)
      have h1 : ((x/2).natAbs : Int) = x/2 := Int.natAbs_of_nonneg hq0
      have h2 : (x.natAbs : Int) = x := Int.natAbs_of_nonneg hx
      omega
    · have hxle : x ≤ -2 := by omega
      have h1 := Int.ediv_mul_le x (by decide : (2:Int) ≠ 0)
      have h2 := Int.lt_ediv_add_one_mul_self x (by decide : (0:Int) < 2)
      have hqlt : x < x / 2 := by omega
      have hqneg : x / 2 < 0 := by omega
      have h1' : ((x/2).natAbs : Int) = -(x/2) := by
        have := Int.natAbs_of_nonneg (a := -(x/2)) (by omega)
        rw [Int.natAbs_neg] at this
        exact this
      have h2' : (x.natAbs : Int) = -x := by
        have := Int.natAbs_of_nonneg (a := -x) (by omega)
        rw [Int.natAbs_neg] at this
        exact this
      omega

  have mod2_eq_bit (x : Int) : x % 2 = (if PyLean.LongObj.bitZ x 0 then (1:Int) else 0) := by
    rw [bitZ_zero']
    have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by decide : (2:Int) ≠ 0)
    have h1 : x % 2 < 2 := Int.emod_lt_of_pos x (by decide : (0:Int) < 2)
    by_cases h : x % 2 = 1
    · simp [h]
    · have hz : x % 2 = 0 := by omega
      simp [hz]

  have and_add_or (x y : Int) :
      PyLean.Tharkun.Adapter.intBit .and x y + PyLean.Tharkun.Adapter.intBit .or x y = x + y := by
    let P : Nat → Prop := fun n => ∀ x y : Int, x.natAbs + y.natAbs = n →
      PyLean.Tharkun.Adapter.intBit .and x y + PyLean.Tharkun.Adapter.intBit .or x y = x + y
    have hP : ∀ n, P n := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x y hn
        by_cases hx0 : x = 0
        · subst x
          rw [and_zero_left, or_zero_left]
        by_cases hy0 : y = 0
        · subst y
          rw [and_zero_right, or_zero_right]
          omega
        by_cases hxm1 : x = -1
        · subst x
          rw [and_neg_one_left, or_neg_one_left]
          omega
        by_cases hym1 : y = -1
        · subst y
          rw [and_neg_one_right, or_neg_one_right]
        have hxlt := div2_lt_natAbs x hx0 hxm1
        have hylt := div2_lt_natAbs y hy0 hym1
        have hdivn : (x/2).natAbs + (y/2).natAbs < n := by omega
        have ihxy := ih ((x/2).natAbs + (y/2).natAbs) hdivn (x/2) (y/2) rfl
        have hA := intBit_rec .and x y
        have hO := intBit_rec .or x y
        have hcsum : (if PyLean.LongObj.BitOp.and.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0) +
            (if PyLean.LongObj.BitOp.or.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0) = x % 2 + y % 2 := by
          rw [mod2_eq_bit x, mod2_eq_bit y]
          by_cases hx : PyLean.LongObj.bitZ x 0 <;> by_cases hy : PyLean.LongObj.bitZ y 0 <;> simp [hx, hy, PyLean.LongObj.BitOp.bool]
        calc
          PyLean.Tharkun.Adapter.intBit .and x y + PyLean.Tharkun.Adapter.intBit .or x y =
              2 * (PyLean.Tharkun.Adapter.intBit .and (x/2) (y/2) + PyLean.Tharkun.Adapter.intBit .or (x/2) (y/2)) +
                ((if PyLean.LongObj.BitOp.and.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0) +
                 (if PyLean.LongObj.BitOp.or.bool (PyLean.LongObj.bitZ x 0) (PyLean.LongObj.bitZ y 0) then (1:Int) else 0)) := by
            rw [hA, hO]
            omega
          _ = 2 * (x/2 + y/2) + (x % 2 + y % 2) := by rw [ihxy, hcsum]
          _ = x + y := by
            have hx' := Int.emod_add_mul_ediv x 2
            have hy' := Int.emod_add_mul_ediv y 2
            omega
    exact hP (x.natAbs + y.natAbs) x y rfl
  intro x y
  rw [PyLean.Tharkun.Adapter.intAdd_eq, PyLean.Tharkun.Adapter.intAdd_eq]
  exact and_add_or x y

/-- int-ops:and-plus-xor -/
def IntOpsAndPlusXor : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intBit .and x y) (Tharkun.Adapter.intBit .xor x y) = Tharkun.Adapter.intBit .or x y

theorem intOpsAndPlusXor_proven : IntOpsAndPlusXor := by
  intro x y
  have bitZ_succ : ∀ (z : Int) (i : Nat),
      PyLean.LongObj.bitZ z (i+1) = PyLean.LongObj.bitZ (z / 2) i := by
    intro z i
    unfold PyLean.LongObj.bitZ
    have e : (2:Int)^(i+1) = 2 * 2^i := by rw [Int.pow_succ, Int.mul_comm]
    rw [e, ← Int.ediv_ediv_of_nonneg (x := z) (y := (2:Int)) (z := (2:Int)^i) (by decide)]
  have key : ∀ i (a b : Int),
      (∀ j, ¬ (PyLean.LongObj.bitZ a j = true ∧ PyLean.LongObj.bitZ b j = true)) →
      PyLean.LongObj.bitZ (a+b) i = PyLean.LongObj.BitOp.bool .xor
        (PyLean.LongObj.bitZ a i) (PyLean.LongObj.bitZ b i) := by
    intro i
    induction i with
    | zero =>
      intro a b h
      have ha := Int.emod_two_eq a
      have hb := Int.emod_two_eq b
      unfold PyLean.LongObj.bitZ at h ⊢
      simp only [Int.reducePow, Int.ediv_one] at h ⊢
      have h0 := h 0
      simp only [Int.reducePow, Int.ediv_one] at h0
      rw [Int.add_emod a b 2]
      rcases ha with ha|ha <;> rcases hb with hb|hb <;>
        simp [ha, hb, PyLean.LongObj.BitOp.bool] at h0 ⊢
    | succ i ih =>
      intro a b h
      have hab : a + b = (a%2 + b%2) + 2*(a/2 + b/2) := by
        have ha := Int.emod_add_mul_ediv a 2
        have hb := Int.emod_add_mul_ediv b 2
        rw [← ha, ← hb]
        omega
      have hpq : (a%2 + b%2) / 2 = 0 := by
        have h0 := h 0
        unfold PyLean.LongObj.bitZ at h0
        simp only [Int.reducePow, Int.ediv_one] at h0
        rcases Int.emod_two_eq a with ha|ha <;> rcases Int.emod_two_eq b with hb|hb <;>
          simp [ha, hb] at h0 ⊢
      have hdiv : (a + b) / 2 = a/2 + b/2 := by
        rw [hab, Int.mul_comm (2:Int) (a/2 + b/2),
          Int.add_mul_ediv_right _ _ (by decide : (2:Int) ≠ 0), hpq, Int.zero_add]
      have hinh : ∀ j,
          ¬ (PyLean.LongObj.bitZ (a/2) j = true ∧ PyLean.LongObj.bitZ (b/2) j = true) := by
        intro j hc
        apply h (j+1)
        rwa [bitZ_succ, bitZ_succ]
      rw [bitZ_succ (a+b) i, hdiv, bitZ_succ a i, bitZ_succ b i]
      exact ih (a/2) (b/2) hinh
  let p := Tharkun.Adapter.intBit .and x y
  let q := Tharkun.Adapter.intBit .xor x y
  have hbitP : ∀ i, PyLean.LongObj.bitZ p i =
      PyLean.LongObj.BitOp.bool .and (PyLean.LongObj.bitZ x i) (PyLean.LongObj.bitZ y i) := by
    intro i
    simp only [p]
    exact Tharkun.Adapter.intBit_eq .and x y i
  have hbitQ : ∀ i, PyLean.LongObj.bitZ q i =
      PyLean.LongObj.BitOp.bool .xor (PyLean.LongObj.bitZ x i) (PyLean.LongObj.bitZ y i) := by
    intro i
    simp only [q]
    exact Tharkun.Adapter.intBit_eq .xor x y i
  have harry : ∀ i, ¬ (PyLean.LongObj.bitZ p i = true ∧ PyLean.LongObj.bitZ q i = true) := by
    intro i hc
    rw [hbitP i, hbitQ i] at hc
    cases hx : PyLean.LongObj.bitZ x i <;> cases hy : PyLean.LongObj.bitZ y i <;>
      simp [hx, hy, PyLean.LongObj.BitOp.bool] at hc
  rw [show Tharkun.Adapter.intAdd p q = p + q from Tharkun.Adapter.intAdd_eq p q]
  apply Tharkun.Adapter.bitZ_ext
  intro i
  rw [key i p q harry, Tharkun.Adapter.intBit_eq .or x y i, hbitP i, hbitQ i]
  cases hx : PyLean.LongObj.bitZ x i <;> cases hy : PyLean.LongObj.bitZ y i <;> rfl

/-- int-builtins:max-bnot -/
def IntBuiltinsMaxBnot : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinCmp.maximum (Tharkun.Adapter.intBit .xor x (-1 : Int)) (Tharkun.Adapter.intBit .xor y (-1 : Int)) []) = Tharkun.Adapter.intBit .xor (BuiltinCmp.scan false x [y]) (-1 : Int)

theorem intBuiltinsMaxBnot_proven : IntBuiltinsMaxBnot := by
  intro x y
  simp only [intBit_compl, BuiltinCmp.maximum, BuiltinCmp.scan, BuiltinCmp.better_eq,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> split <;> omega

/-- int-builtins:min-bnot -/
def IntBuiltinsMinBnot : Prop :=
  ∀ (x : Int) (y : Int),
    BuiltinCmp.scan false (Tharkun.Adapter.intBit .xor x (-1 : Int)) [(Tharkun.Adapter.intBit .xor y (-1 : Int))] = Tharkun.Adapter.intBit .xor (BuiltinCmp.maximum x y []) (-1 : Int)

theorem intBuiltinsMinBnot_proven : IntBuiltinsMinBnot := by
  intro x y
  simp only [intBit_compl, BuiltinCmp.maximum, BuiltinCmp.scan, BuiltinCmp.better_eq,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> split <;> omega

/-- int-ops:add-minus-band -/
def IntOpsAddMinusBand : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intAdd x y) (Tharkun.Adapter.intBit .and x y) = Tharkun.Adapter.intBit .or x y

theorem intOpsAddMinusBand_proven : IntOpsAddMinusBand := by
  intro x y
  have h := intOpsAndPlusOr_proven x y
  simp only [intAdd_eq] at h
  simp only [intAdd_eq, intSub_eq]
  omega

/-- int-ops:add-minus-bor -/
def IntOpsAddMinusBor : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intAdd x y) (Tharkun.Adapter.intBit .or x y) = Tharkun.Adapter.intBit .and x y

theorem intOpsAddMinusBor_proven : IntOpsAddMinusBor := by
  intro x y
  have h := intOpsAndPlusOr_proven x y
  simp only [intAdd_eq] at h
  simp only [intAdd_eq, intSub_eq]
  omega

/-- int-ops:band-mask-seven -/
def IntOpsBandMaskSeven : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (pure (Tharkun.Adapter.intBit .and x (7 : Int)) : Py _) (do (Prod.snd <$> MathInt.divmod x (8 : Int)))

theorem intOpsBandMaskSeven_proven : IntOpsBandMaskSeven := by
  intro x
  obtain ⟨q, r, he, hq, hp, hn⟩ := (MathInt.divmod_floor_proven x 8).2 (by decide)
  have hr0 : 0 ≤ r := (hp (by decide)).1
  have hr8 : r < 8 := (hp (by decide)).2
  have hrm : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg hr0
  have hrnt : r.toNat < 2 ^ 3 := by
    have h8 : (2 : Nat) ^ 3 = 8 := by decide
    rw [h8]
    omega
  have hr_bits : ∀ i, LongObj.bitZ r i = if i < 3 then (r.toNat).testBit i else false := by
    intro i
    have hz : ((r.toNat : Nat) : Int) = ((r.toNat : Nat) : Int) - (if (false : Bool) = true then (2 : Int) ^ 3 else 0) := by simp
    rw [← hrm, hz]
    exact LongObj.bitZ_tc (k := 3) (m := r.toNat) (s := false) hrnt
  have hseven : ∀ i, LongObj.bitZ (7 : Int) i = decide (i < 3) := by
    intro i
    have h7 : (7 : Int) = ((7 : Nat) : Int) := by decide
    have hz : ((7 : Nat) : Int) = ((7 : Nat) : Int) - (if (false : Bool) = true then (2 : Int) ^ 3 else 0) := by simp
    rw [h7, hz]
    rw [LongObj.bitZ_tc (k := 3) (m := 7) (s := false) (by decide)]
    by_cases h : i < 3
    · rw [ite_eq_left h]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> decide
    · rw [ite_eq_right h]
      simp [h]
  have hx : x = r + (2 : Int) ^ 3 * q := by
    have h8 : (2 : Int) ^ 3 = 8 := by decide
    rw [h8]
    omega
  have hshift : ∀ (i j : Nat), i < j → LongObj.bitZ (r + (2 : Int) ^ j * q) i = LongObj.bitZ r i := by
    intro i j hij
    unfold LongObj.bitZ
    have hd : (2 : Int) ^ i ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
    have hpow : (2 : Int) ^ j = 2 ^ i * 2 ^ (j - i) := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [hpow, Int.mul_assoc, Int.add_mul_ediv_left r ((2 : Int) ^ (j - i) * q) hd]
    have hdiv : 2 ∣ (2 : Int) ^ (j - i) := by
      have hpos : 0 < j - i := by omega
      refine ⟨2 ^ (j - i - 1), ?_⟩
      calc
        (2 : Int) ^ (j - i) = 2 ^ ((j - i - 1) + 1) := by congr 1; omega
        _ = 2 ^ (j - i - 1) * 2 := Int.pow_succ _ _
        _ = 2 * 2 ^ (j - i - 1) := Int.mul_comm _ _
    obtain ⟨c, hc⟩ := hdiv
    have hm : (2 : Int) ^ (j - i) * q = 2 * (c * q) := by rw [hc, Int.mul_assoc]
    rw [hm]
    rw [Int.add_mul_emod_self_left]
  have hbit : Adapter.intBit LongObj.BitOp.and x 7 = r := by
    apply Adapter.bitZ_ext
    intro i
    rw [Adapter.intBit_eq]
    simp only [LongObj.BitOp.bool]
    by_cases hi : i < 3
    · have h7i : LongObj.bitZ (7 : Int) i = true := by
        rw [hseven, decide_eq_true_eq]
        exact hi
      have hxr : LongObj.bitZ x i = LongObj.bitZ r i := by
        rw [hx]
        exact hshift i 3 hi
      rw [h7i, hxr]
      simp
    · have h7f : LongObj.bitZ (7 : Int) i = false := by
        rw [hseven]
        simp [hi]
      rw [h7f, hr_bits, ite_eq_right hi]
      simp
  left
  refine ⟨r, ?_, ?_⟩
  · show (pure (Adapter.intBit LongObj.BitOp.and x 7) : Py _) = .ok r
    rw [hbit]
    rfl
  · rw [he]
    rfl

/-- int-ops:band-mask-three -/
def IntOpsBandMaskThree : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (pure (Tharkun.Adapter.intBit .and x (3 : Int)) : Py _) (do (Prod.snd <$> MathInt.divmod x (4 : Int)))

theorem intOpsBandMaskThree_proven : IntOpsBandMaskThree := by
  have andThreeEq (x q r : Int) (hx : q * 4 + r = x)
      (hr0 : 0 ≤ r) (hr4 : r < 4) :
      Tharkun.Adapter.intBit .and x 3 = r := by
    apply Tharkun.Adapter.bitZ_ext
    intro i
    rw [Tharkun.Adapter.intBit_eq]
    by_cases hi : i < 2
    · have h3 : PyLean.LongObj.bitZ (3 : Int) i = true := by
        have hrep : (3 : Int) = ((3 : Nat) : Int) -
            (if (false : Bool) = true then (2 : Int) ^ 2 else 0) := by
          rw [ite_eq_right (by decide)]
          simp
        rw [hrep, PyLean.LongObj.bitZ_tc (k := 2) (m := 3) (s := false) (by decide)]
        rw [ite_eq_left hi]
        have h01 : i = 0 ∨ i = 1 := by omega
        rcases h01 with rfl | rfl <;> decide
      have hxbit : PyLean.LongObj.bitZ x i = PyLean.LongObj.bitZ r i := by
        have h01 : i = 0 ∨ i = 1 := by omega
        rcases h01 with rfl | rfl
        · simp only [PyLean.LongObj.bitZ]
          have e : x / 2 ^ 0 = x := by simp
          have f : r / 2 ^ 0 = r := by simp
          have h : x % 2 = r % 2 := by omega
          rw [e, f, h]
        · simp only [PyLean.LongObj.bitZ]
          have e : (2 : Int) ^ 1 = 2 := rfl
          rw [e]
          have h : (x / 2) % 2 = (r / 2) % 2 := by omega
          rw [h]
      simp [h3, hxbit, PyLean.LongObj.BitOp.bool]
    · have h3 : PyLean.LongObj.bitZ (3 : Int) i = false := by
        have hrep : (3 : Int) = ((3 : Nat) : Int) -
            (if (false : Bool) = true then (2 : Int) ^ 2 else 0) := by
          rw [ite_eq_right (by decide)]
          simp
        rw [hrep, PyLean.LongObj.bitZ_tc (k := 2) (m := 3) (s := false) (by decide)]
        rw [ite_eq_right hi]
      have hrbit : PyLean.LongObj.bitZ r i = false := by
        have hrep : r = ((r.toNat : Nat) : Int) -
            (if (false : Bool) = true then (2 : Int) ^ 2 else 0) := by
          rw [ite_eq_right (by decide)]
          simp [Int.toNat_of_nonneg hr0]
        rw [hrep, PyLean.LongObj.bitZ_tc (k := 2) (m := r.toNat) (s := false) (by omega)]
        rw [ite_eq_right hi]
      simp [h3, hrbit, PyLean.LongObj.BitOp.bool]
  intro x
  obtain ⟨q, r, hd, hx, hp, _⟩ :=
    (MathInt.divmod_floor_proven x 4).2 (by decide : (4 : Int) ≠ 0)
  obtain ⟨hr0, hr4⟩ := hp (by decide : (0 : Int) < 4)
  have hbit := andThreeEq x q r hx hr0 hr4
  refine Or.inl ⟨Tharkun.Adapter.intBit .and x 3, rfl, ?_⟩
  rw [hd]
  simp only [Functor.map, Except.map]
  exact congrArg (Except.ok) hbit.symm

/-- int-ops:band-minus-bor -/
def IntOpsBandMinusBor : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intBit .and x y) (Tharkun.Adapter.intBit .or x y) = Tharkun.Adapter.intNeg (Tharkun.Adapter.intBit .xor x y)

theorem intOpsBandMinusBor_proven : IntOpsBandMinusBor := by
  intro x y
  have g := intOpsAndPlusXor_proven x y
  rw [intAdd_eq] at g
  simp only [intNeg_eq, intSub_eq]
  omega

/-- int-ops:band-one-mod-two -/
def IntOpsBandOneModTwo : Prop :=
  ∀ (x : Int),
    Tharkun.Adapter.Agree (pure (Tharkun.Adapter.intBit .and x (1 : Int)) : Py _) (do (Prod.snd <$> MathInt.divmod x (2 : Int)))

theorem intOpsBandOneModTwo_proven : IntOpsBandOneModTwo := by
  intro x
  obtain ⟨q, r, hd, hq, hr⟩ := (MathInt.divmod_floor_proven x 2).2 (by omega)
  obtain ⟨hr, _⟩ := hr
  obtain ⟨hr0, hr2⟩ := hr (by omega)
  have hmod : x % 2 = r := by
    have hx : x = r + 2 * q := by omega
    rw [hx, Int.add_mul_emod_self_left r 2 q, Int.emod_eq_of_lt hr0 hr2]
  have hbit : Tharkun.Adapter.intBit .and x 1 = x % 2 := by
    apply Tharkun.Adapter.bitZ_ext
    intro i
    rw [Tharkun.Adapter.intBit_eq]
    by_cases hi : i = 0
    · subst hi
      simp [LongObj.bitZ, LongObj.BitOp.bool]
    · have hpow : (2 : Int) ≤ 2 ^ i := by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hp : (0 : Int) < 2 ^ j := Int.pow_pos (by omega)
        rw [Int.pow_succ]
        omega
      have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by omega)
      have hlt : x % 2 < 2 ^ i := by omega
      have hlt1 : (1 : Int) < 2 ^ i := by omega
      have hd0 : (x % 2) / 2 ^ i = 0 := Int.ediv_eq_zero_of_lt h0 hlt
      have hd1 : (1 : Int) / 2 ^ i = 0 := Int.ediv_eq_zero_of_lt (by omega) hlt1
      simp [LongObj.bitZ, LongObj.BitOp.bool, hd0, hd1]
  refine Or.inl ⟨r, ?_, ?_⟩
  · rw [hbit, hmod]
    rfl
  · rw [hd]
    rfl

/-- int-ops:bor-minus-add -/
def IntOpsBorMinusAdd : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intBit .or x y) (Tharkun.Adapter.intAdd x y) = Tharkun.Adapter.intNeg (Tharkun.Adapter.intBit .and x y)

theorem intOpsBorMinusAdd_proven : IntOpsBorMinusAdd := by
  intro x y
  have h := intOpsAndPlusOr_proven x y
  simp only [intAdd_eq] at h
  simp only [intAdd_eq, intNeg_eq, intSub_eq]
  omega

/-- int-ops:bor-minus-xor -/
def IntOpsBorMinusXor : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intBit .or x y) (Tharkun.Adapter.intBit .xor x y) = Tharkun.Adapter.intBit .and x y

theorem intOpsBorMinusXor_proven : IntOpsBorMinusXor := by
  intro x y
  have g := intOpsAndPlusXor_proven x y
  rw [intAdd_eq] at g
  simp only [intSub_eq]
  omega

/-- int-ops:or-minus-and -/
def IntOpsOrMinusAnd : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intBit .or x y) (Tharkun.Adapter.intBit .and x y) = Tharkun.Adapter.intBit .xor x y

theorem intOpsOrMinusAnd_proven : IntOpsOrMinusAnd := by
  intro x y
  have g := intOpsAndPlusXor_proven x y
  rw [intAdd_eq] at g
  simp only [intSub_eq]
  omega

/-- int-ops:sub-x-and -/
def IntOpsSubXAnd : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub x (Tharkun.Adapter.intBit .and x y) = Tharkun.Adapter.intBit .and x (Tharkun.Adapter.intBit .xor y (-1 : Int))

theorem intOpsSubXAnd_proven : IntOpsSubXAnd := by
  intro x y
  have h := intOpsAndPlusXor_proven x (intBit .and x y)
  have hand : intBit .and x (intBit .and x y) = intBit .and x y := by
    apply bitZ_ext
    intro i
    simp only [intBit_eq, BitOp.bool]
    cases bitZ x i <;> rfl
  have hor : intBit .or x (intBit .and x y) = x := by
    apply bitZ_ext
    intro i
    simp only [intBit_eq, BitOp.bool]
    cases bitZ x i <;> rfl
  have hxor : intBit .xor x (intBit .and x y) = intBit .and x (intBit .xor y (-1)) := by
    apply bitZ_ext
    intro i
    simp only [intBit_eq, BitOp.bool, bitZ_minus_one]
    cases bitZ x i <;> cases bitZ y i <;> rfl
  rw [intAdd_eq, hand, hor, hxor] at h
  rw [intSub_eq]
  omega

/-- int-ops:xor-minus-bor -/
def IntOpsXorMinusBor : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intSub (Tharkun.Adapter.intBit .xor x y) (Tharkun.Adapter.intBit .or x y) = Tharkun.Adapter.intNeg (Tharkun.Adapter.intBit .and x y)

theorem intOpsXorMinusBor_proven : IntOpsXorMinusBor := by
  intro x y
  have g := intOpsAndPlusXor_proven x y
  rw [intAdd_eq] at g
  simp only [intNeg_eq, intSub_eq]
  omega

/-- int-ops:xor-plus-2and -/
def IntOpsXorPlus2and : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.intAdd (Tharkun.Adapter.intBit .xor x y) (Tharkun.Adapter.intMul (2 : Int) (Tharkun.Adapter.intBit .and x y)) = Tharkun.Adapter.intAdd x y

theorem intOpsXorPlus2and_proven : IntOpsXorPlus2and := by
  intro x y
  have h := intOpsAndPlusOr_proven x y
  simp only [intAdd_eq] at h
  have g := intOpsAndPlusXor_proven x y
  rw [intAdd_eq] at g
  simp only [intAdd_eq, intMul_eq]
  omega

/-- int-relations:parity-and -/
def IntRelationsParityAnd : Prop :=
  ∀ (x : Int) (y : Int),
    Tharkun.Adapter.Agree (do pure (Tharkun.Adapter.intMul (← (Prod.snd <$> MathInt.divmod x (2 : Int))) (← (Prod.snd <$> MathInt.divmod y (2 : Int))))) (do (Prod.snd <$> MathInt.divmod (Tharkun.Adapter.intMul x y) (2 : Int)))

theorem intRelationsParityAnd_proven : IntRelationsParityAnd := by
  intro x y
  have rem2 (z : Int) : (Prod.snd <$> MathInt.divmod z 2) = .ok (z % 2) := by
    obtain ⟨q, r, h, hq, hp, _⟩ := (divmod_floor_proven z 2).2 (by decide)
    have := hp (by decide)
    rw [h, show z % 2 = r by omega]
    rfl
  refine Or.inl ⟨x % 2 * (y % 2), ?_, ?_⟩
  · simp only [rem2, bind, Except.bind, pure, Except.pure, intMul_eq]
  · rw [intMul_eq, rem2, Int.mul_emod]
    rcases Int.emod_two_eq x with hx|hx <;> rcases Int.emod_two_eq y with hy|hy <;> simp [hx, hy]

end PyLean.Tharkun
