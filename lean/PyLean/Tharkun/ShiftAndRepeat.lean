import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open Adapter LongObj
set_option maxRecDepth 8192

private theorem leftValue (x k : Int) (hk : 0 ≤ k)
    (room : x = 0 ∨ k < 2 ^ 63 ∧ lshiftNeed x k.toNat ≤ maxLongDigits) :
    (Long.toInt <$> longLshift (.ofInt x) (.ofInt k)) = .ok (x * 2 ^ k.toNat) := by
  by_cases hx : x = 0
  · rw [(lshiftExact_proven x k).2.1 hk hx]
    simp [Functor.map, Except.map, Long.toInt_ofInt, hx]
  have h := room.resolve_left hx
  rw [(lshiftExact_proven x k).2.2.2.1 hk h.1 hx, ite_eq_left h.2]
  simp [Functor.map, Except.map, Long.toInt_ofInt]

private theorem rightValue (x k : Int) (hk : 0 ≤ k)
    (room : MathInt.digitCount x.natAbs ≤ maxLongDigits) :
    (Long.toInt <$> longRshift (.ofInt x) (.ofInt k)) = .ok (x / 2 ^ k.toNat) := by
  rw [rshiftExact_proven x k room, ite_eq_right (by omega)]
  simp [Functor.map, Except.map, Long.toInt_ofInt]

private theorem positiveQuotient (x s : Int) (hs : 0 < s) :
    (Prod.fst <$> MathInt.divmod x s) = .ok (x / s) := by
  obtain ⟨q, r, hd, hx, hp, _⟩ := (MathInt.divmod_floor_proven x s).2 (by omega)
  have := hp hs
  have he : x / s = q := ((Int.ediv_emod_unique hs).2
    ⟨by rw [Int.mul_comm s q]; omega, this⟩).1
  rw [hd, he]
  rfl

/-- int-ops:lshift-3 -/
def IntOpsLshift3 : Prop :=
  ∀ (x : Int) (g0 : (x = 0 ∨ ((3 : Int) < (2 : Int) ^ 63 ∧ LongObj.lshiftNeed x (3 : Int).toNat ≤ LongObj.maxLongDigits))),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt x) (.ofInt (3 : Int)))) (pure (Tharkun.Adapter.intMul x (8 : Int)) : Py _)

theorem intOpsLshift3_proven : IntOpsLshift3 := by
  intro x room
  rw [leftValue x 3 (by decide) room]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [intAdd_eq, intMul_eq, pure, Except.pure] <;> omega

/-- int-ops:lshift-one-double -/
def IntOpsLshiftOneDouble : Prop :=
  ∀ (x : Int) (g0 : (x = 0 ∨ ((1 : Int) < (2 : Int) ^ 63 ∧ LongObj.lshiftNeed x (1 : Int).toNat ≤ LongObj.maxLongDigits))),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt x) (.ofInt (1 : Int)))) (pure (Tharkun.Adapter.intAdd x x) : Py _)

theorem intOpsLshiftOneDouble_proven : IntOpsLshiftOneDouble := by
  intro x room
  rw [leftValue x 1 (by decide) room]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [intAdd_eq, intMul_eq, pure, Except.pure] <;> omega

/-- int-ops:lshift-zero -/
def IntOpsLshiftZero : Prop :=
  ∀ (x : Int) (g0 : (x = 0 ∨ ((0 : Int) < (2 : Int) ^ 63 ∧ LongObj.lshiftNeed x (0 : Int).toNat ≤ LongObj.maxLongDigits))),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt x) (.ofInt (0 : Int)))) (pure (x) : Py _)

theorem intOpsLshiftZero_proven : IntOpsLshiftZero := by
  intro x room
  rw [leftValue x 0 (by decide) room]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [intAdd_eq, intMul_eq, pure, Except.pure] <;> omega

/-- int-ops:rshift-3 -/
def IntOpsRshift3 : Prop :=
  ∀ (x : Int) (g0 : MathInt.digitCount x.natAbs ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.longRshift (.ofInt x) (.ofInt (3 : Int)))) (do (Prod.fst <$> MathInt.divmod x (8 : Int)))

theorem intOpsRshift3_proven : IntOpsRshift3 := by
  intro x room
  rw [rightValue x 3 (by decide) room, positiveQuotient x 8 (by decide)]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [pure, Except.pure]

/-- int-ops:rshift-zero -/
def IntOpsRshiftZero : Prop :=
  ∀ (x : Int) (g0 : MathInt.digitCount x.natAbs ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.longRshift (.ofInt x) (.ofInt (0 : Int)))) (pure (x) : Py _)

theorem intOpsRshiftZero_proven : IntOpsRshiftZero := by
  intro x room
  rw [rightValue x 0 (by decide) room]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [pure, Except.pure]

/-- int-ops:shift-roundtrip -/
def IntOpsShiftRoundtrip : Prop :=
  ∀ (x : Int) (k : Int) (w0 : (k ≥ (0 : Int))) (w1 : (k ≤ (64 : Int))) (g0 : (x = 0 ∨ (k < (2 : Int) ^ 63 ∧ LongObj.lshiftNeed x k.toNat ≤ LongObj.maxLongDigits))) (g1 : ∀ result0, (do (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt x) (.ofInt k))) = Except.ok result0 → MathInt.digitCount result0.natAbs ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.longRshift (.ofInt (← (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt x) (.ofInt k)))) (.ofInt k))) (pure (x) : Py _)

theorem intOpsShiftRoundtrip_proven : IntOpsShiftRoundtrip := by
  intro x k hk _ room result
  have hl := leftValue x k hk room
  have hr := rightValue _ k hk (result _ hl)
  rw [hl]
  simp only [bind, Except.bind, hr, pure, Except.pure]
  rw [Int.mul_ediv_cancel _ (Int.ne_of_gt (Int.pow_pos (by decide : (0 : Int) < 2)))]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- iter-builtins:repeat-sum-empty -/
def IterBuiltinsRepeatSumEmpty : Prop :=
  ∀ (n : Int) (x : Int) (w0 : (n < (0 : Int))) (g0 : ssizeMin ≤ n ∧ n ≤ ssizeMax ∧ ((max 0 n + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do Tharkun.Adapter.intSum (← TypedSort.repeatStream x n).2) (pure ((0 : Int)) : Py _)

theorem iterBuiltinsRepeatSumEmpty_proven : IterBuiltinsRepeatSumEmpty := by
  intro n x hn h
  have ok : Itertools.InSsize n := ⟨h.1, h.2.1⟩
  rw [TypedSort.repeatValues_proven, ite_eq_left ok]
  simp only [bind, Except.bind, intSum_eq, pure, Except.pure, List.sum_replicate_int]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [Int.toNat_eq_max, Int.mul_comm] <;> first | omega | rw [Int.max_eq_left (by omega)] | rw [Int.max_eq_right (by omega)]
  all_goals simp [Int.mul_comm]

/-- iter-builtins:repeat-sum-nonneg -/
def IterBuiltinsRepeatSumNonneg : Prop :=
  ∀ (n : Int) (x : Int) (w0 : (n ≥ (0 : Int))) (g0 : ssizeMin ≤ n ∧ n ≤ ssizeMax ∧ ((max 0 n + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do Tharkun.Adapter.intSum (← TypedSort.repeatStream x n).2) (pure ((x * n)) : Py _)

theorem iterBuiltinsRepeatSumNonneg_proven : IterBuiltinsRepeatSumNonneg := by
  intro n x hn h
  have ok : Itertools.InSsize n := ⟨h.1, h.2.1⟩
  rw [TypedSort.repeatValues_proven, ite_eq_left ok]
  simp only [bind, Except.bind, intSum_eq, pure, Except.pure, List.sum_replicate_int]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [Int.toNat_eq_max, Int.mul_comm] <;> first | omega | rw [Int.max_eq_left (by omega)] | rw [Int.max_eq_right (by omega)]
  all_goals simp [Int.mul_comm]

/-- iter-builtins:repeat-sum-zero -/
def IterBuiltinsRepeatSumZero : Prop :=
  ∀ (n : Int) (g0 : ssizeMin ≤ n ∧ n ≤ ssizeMax ∧ ((max 0 n + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do Tharkun.Adapter.intSum (← TypedSort.repeatStream (0 : Int) n).2) (pure ((0 : Int)) : Py _)

theorem iterBuiltinsRepeatSumZero_proven : IterBuiltinsRepeatSumZero := by
  intro n h
  have ok : Itertools.InSsize n := ⟨h.1, h.2.1⟩
  rw [TypedSort.repeatValues_proven, ite_eq_left ok]
  simp only [bind, Except.bind, intSum_eq, pure, Except.pure, List.sum_replicate_int]
  refine Or.inl ⟨_, rfl, ?_⟩
  simp [Int.toNat_eq_max, Int.mul_comm] <;> first | omega | rw [Int.max_eq_left (by omega)] | rw [Int.max_eq_right (by omega)]
  all_goals simp [Int.mul_comm]

end PyLean.Tharkun
