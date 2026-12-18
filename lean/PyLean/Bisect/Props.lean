import PyLean.Bisect.Model

/-!
Properties of `Modules/_bisectmodule.c` (CPython 3.15.2).
-/

namespace PyLean.Bisect

open PyLean TypeObj

/-! ## `get_sq_item` -/

/-- Every branch of `get_sq_item` (`Modules/_bisectmodule.c:32-50`): the sequence slot
when present; otherwise `TypeError` with `"%.200s is not a sequence"` if the type has
`mp_subscript`, else `"'%.200s' object does not support indexing"`; the world is
unchanged. -/
def GetSqItemExact : Prop :=
  ∀ (s : Val) (w : World),
    (∀ f, slotIn w s .sq_item = some f → getSqItem s w = .ok f w) ∧
    (slotIn w s .sq_item = none → (slotIn w s .mp_subscript).isSome →
      getSqItem s w =
        .err (.exc B.TypeError s!"{trunc 200 (typeName w s)} is not a sequence" none) w) ∧
    (slotIn w s .sq_item = none → (slotIn w s .mp_subscript).isNone →
      getSqItem s w =
        .err (.exc B.TypeError s!"'{trunc 200 (typeName w s)}' object does not support indexing" none) w)

theorem getSqItemExact_proven : GetSqItemExact := by
  intro s w
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    simp [getSqItem, M.bind_app, getW_app, hf]
  · intro hsq hm
    simp only [getSqItem, M.bind_app, getW_app, hsq]
    rw [if_pos hm]
    simp [typeErr, raiseC]
  · intro hsq hm
    simp only [getSqItem, M.bind_app, getW_app, hsq]
    have hns : (slotIn w s .mp_subscript).isSome = false := by
      cases h : slotIn w s .mp_subscript <;> simp_all
    rw [if_neg (by simp [hns])]
    simp [typeErr, raiseC]

/-! ## Sorted sequences and honest comparisons -/

/-- A strict weak order on `Val` (the keys of the elements), as in `Bltin.MinMaxProps`:
irreflexive, transitive, and negative transitive. -/
structure StrictWeak (lt : Val → Val → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  negTrans : ∀ a b c, lt a b = false → lt b c = false → lt a c = false

/-- The key function `key`, as the C code receives it (`Py_None` means no key), computes
`k` without side effects. -/
def KeyIs (rt : Rt) (key : Val) (k : Val → Val) : Prop :=
  (key.is .none = true → ∀ x, k x = x) ∧
  (key.is .none = false → ∀ x w, rt.call key [x] [] w = .ok (k x) w)

/-- `PyObject_RichCompareBool(_, _, Py_LT)` and a direct `tp_richcompare(_, _, Py_LT)`
call both compute the pure Boolean `lt` and leave the world unchanged. -/
def HonestLt (rt : Rt) (lt : Val → Val → Bool) : Prop :=
  (∀ a b w, richCompareBool rt a b .lt w = .ok (lt a b) w) ∧
  (∀ a b f w, slotOf w (typeOf w a) .tp_richcompare = some f →
    callRichcompare rt f a b .lt w = .ok (.bool (lt a b)) w)

/-- `sq_item(list, m)` succeeds and returns `get m` for `0 ≤ m < n`, without changing
the world. -/
def SeqProbe (rt : Rt) (list : Val) (sqItem : SlotFn) (get : Int → Val) (n : Int) : Prop :=
  ∀ m w, 0 ≤ m → m < n → callSqItem rt sqItem list m w = .ok (get m) w

/-- The sequence is sorted by key: no later element's key is `<` an earlier one. -/
def SortedBy (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (n : Int) : Prop :=
  ∀ i j, 0 ≤ i → i ≤ j → j < n → lt (k (get j)) (k (get i)) = false

/-- `internal_bisect_right`'s loop decision: go right when `not (item < key(elem))`. -/
def RightGo (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val) (m : Int) :
    Bool :=
  !lt item (k (get m))

/-- `internal_bisect_left`'s loop decision: go right when `key(elem) < item`. -/
def LeftGo (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val) (m : Int) :
    Bool :=
  lt (k (get m)) item

theorem keyCall_honest (rt : Rt) (key : Val) (k : Val → Val) (hk : KeyIs rt key k)
    (v : Val) (w : World) :
    (if key.is .none then pure v else pyCallOneArg rt key v) w = .ok (k v) w := by
  by_cases hn : key.is .none = true
  · rw [if_pos hn]
    rw [hk.1 hn v]
    rfl
  · have hf : key.is .none = false := Bool.eq_false_iff.mpr hn
    rw [if_neg hn]
    simp only [pyCallOneArg]
    exact hk.2 hf v w

/-- The comparison step of `internal_bisect_right` under an honest comparison:
returns `(!lt item litem, compare)` and leaves the world unchanged; the fast-path
`NotImplemented` branch is unreachable. -/
theorem compareRight_honest (rt : Rt) (lt : Val → Val → Bool) (h : HonestLt rt lt)
    (compare : Option SlotFn) (tp : Addr) (item litem : Val) (w : World)
    (hcmp : compare = slotOf w (typeOf w item) .tp_richcompare) :
    compareRight rt compare tp item litem w = .ok ((!lt item litem), compare) w := by
  cases compare with
  | none =>
    simp only [compareRight, M.bind_app, getW_app]
    rw [h.1 item litem w]
    simp
  | some f =>
    have hs : slotOf w (typeOf w item) .tp_richcompare = some f := hcmp.symm
    simp only [compareRight, M.bind_app, getW_app]
    by_cases hty : (typeOf w litem == tp) = true
    · simp only [if_pos hty]
      rw [M.bind_app, h.2 item litem f w hs]
      cases lt item litem <;> simp
    · simp only [if_neg hty]
      rw [M.bind_app, h.1 item litem w]
      simp

/-- The comparison step of `internal_bisect_left` under an honest comparison. -/
theorem compareLeft_honest (rt : Rt) (lt : Val → Val → Bool) (h : HonestLt rt lt)
    (compare : Option SlotFn) (tp : Addr) (item litem : Val) (w : World)
    (htp : tp = typeOf w item)
    (hcmp : compare = slotOf w (typeOf w item) .tp_richcompare) :
    compareLeft rt compare tp item litem w = .ok (lt litem item, compare) w := by
  cases compare with
  | none =>
    simp only [compareLeft, M.bind_app, getW_app]
    rw [h.1 litem item w]
    simp
  | some f =>
    have hs : slotOf w (typeOf w item) .tp_richcompare = some f := hcmp.symm
    simp only [compareLeft, M.bind_app, getW_app]
    by_cases hty : (typeOf w litem == tp) = true
    · have hty' : typeOf w litem = typeOf w item := by
        rw [htp] at hty
        exact eq_of_beq hty
      have hs' : slotOf w (typeOf w litem) .tp_richcompare = some f := by
        rw [hty']; exact hs
      simp only [if_pos hty]
      rw [M.bind_app, h.2 litem item f w hs']
      cases lt litem item <;> simp
    · simp only [if_neg hty]
      rw [M.bind_app, h.1 litem item w]
      simp

/-! ### Monotonicity of the loop decision -/

theorem rightGo_mono (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val)
    (n : Int) (hsw : StrictWeak lt) (hord : SortedBy lt k get n) :
    ∀ i j, 0 ≤ i → i ≤ j → j < n →
      RightGo lt k get item j = true → RightGo lt k get item i = true := by
  intro i j hi0 hij hj hgj
  unfold RightGo at hgj ⊢
  simp only [Bool.not_eq_true'] at hgj ⊢
  have hno : lt (k (get j)) (k (get i)) = false := hord i j hi0 hij hj
  exact hsw.negTrans item (k (get j)) (k (get i)) hgj hno

theorem rightGo_antitone (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val)
    (n : Int) (hsw : StrictWeak lt) (hord : SortedBy lt k get n) :
    ∀ i j, 0 ≤ i → i ≤ j → j < n →
      RightGo lt k get item i = false → RightGo lt k get item j = false := by
  intro i j hi0 hij hj hgi
  cases hgj : RightGo lt k get item j with
  | false => rfl
  | true =>
    have := rightGo_mono lt k get item n hsw hord i j hi0 hij hj hgj
    rw [hgi] at this
    cases this

theorem leftGo_mono (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val)
    (n : Int) (hsw : StrictWeak lt) (hord : SortedBy lt k get n) :
    ∀ i j, 0 ≤ i → i ≤ j → j < n →
      LeftGo lt k get item j = true → LeftGo lt k get item i = true := by
  intro i j hi0 hij hj hgj
  unfold LeftGo at hgj ⊢
  have hno : lt (k (get j)) (k (get i)) = false := hord i j hi0 hij hj
  cases hgi : lt (k (get i)) item with
  | true => rfl
  | false =>
    have := hsw.negTrans (k (get j)) (k (get i)) item hno hgi
    rw [hgj] at this
    cases this

theorem leftGo_antitone (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val)
    (n : Int) (hsw : StrictWeak lt) (hord : SortedBy lt k get n) :
    ∀ i j, 0 ≤ i → i ≤ j → j < n →
      LeftGo lt k get item i = false → LeftGo lt k get item j = false := by
  intro i j hi0 hij hj hgi
  cases hgj : LeftGo lt k get item j with
  | false => rfl
  | true =>
    have := leftGo_mono lt k get item n hsw hord i j hi0 hij hj hgj
    rw [hgi] at this
    cases this

/-! ## Arithmetic of the unsigned midpoint -/

theorem sizeT_eq_toNat {i : Int} (h0 : 0 ≤ i) (h1 : i < 2 ^ 64) : sizeT i = i.toNat := by
  unfold sizeT
  rw [Int.emod_eq_of_lt h0 h1]

theorem bisectMid_eq {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ ssizeMax) :
    bisectMid lo hi = (lo + hi) / 2 := by
  have hhi0 : 0 ≤ hi := by omega
  have hlo64 : lo < 2 ^ 64 := by unfold ssizeMax at h2; omega
  have hhi64 : hi < 2 ^ 64 := by unfold ssizeMax at h2; omega
  have hsum0 : 0 ≤ lo + hi := by omega
  have hsum64 : lo + hi < 2 ^ 64 := by unfold ssizeMax at h2; omega
  have hlt := sizeT_eq_toNat h0 hlo64
  have hht := sizeT_eq_toNat hhi0 hhi64
  unfold bisectMid
  rw [hlt, hht]
  have hsum_nat : lo.toNat + hi.toNat = (lo + hi).toNat := by
    have hcast : ((lo.toNat + hi.toNat : Nat) : Int) = ((lo + hi).toNat : Int) := by
      rw [Int.natCast_add, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg hhi0,
        Int.toNat_of_nonneg hsum0]
    exact Int.ofNat.inj hcast
  rw [hsum_nat]
  have hltnat : (lo + hi).toNat < 2 ^ 64 := by
    have hc := Int.toNat_of_nonneg hsum0
    omega
  rw [Nat.mod_eq_of_lt hltnat]
  rw [Int.natCast_ediv, Int.toNat_of_nonneg hsum0]
  rfl

theorem bisectMid_ge {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ ssizeMax) :
    lo ≤ bisectMid lo hi := by
  rw [bisectMid_eq h0 (Int.le_of_lt h1) h2]
  exact Int.le_ediv_of_mul_le (show (0 : Int) < 2 by omega) (by omega)

theorem bisectMid_lt {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ ssizeMax) :
    bisectMid lo hi < hi := by
  rw [bisectMid_eq h0 (Int.le_of_lt h1) h2]
  rw [Int.ediv_lt_iff_lt_mul (show (0 : Int) < 2 by omega)]
  omega

theorem bisectMid_width_left {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ ssizeMax) :
    2 * (bisectMid lo hi - lo).toNat ≤ (hi - lo).toNat := by
  have hmid := bisectMid_eq h0 (Int.le_of_lt h1) h2
  have hM0 : 0 ≤ bisectMid lo hi := Int.le_trans h0 (bisectMid_ge h0 h1 h2)
  have hmul : bisectMid lo hi * 2 ≤ lo + hi := by
    rw [hmid]
    exact Int.ediv_mul_le (lo + hi) (by decide : (2 : Int) ≠ 0)
  have hX : ((bisectMid lo hi - lo).toNat : Int) = bisectMid lo hi - lo :=
    Int.toNat_of_nonneg (by omega)
  have hW : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg (by omega)
  have hineq : ((2 * (bisectMid lo hi - lo).toNat : Nat) : Int) ≤ ((hi - lo).toNat : Int) := by
    have h2 : ((2 * (bisectMid lo hi - lo).toNat : Nat) : Int) =
        2 * (bisectMid lo hi - lo) := by
      rw [Int.natCast_mul, Int.cast_ofNat_Int, hX]
    rw [h2, hW]
    omega
  exact Int.ofNat_le.mp hineq

theorem bisectMid_width_right {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ ssizeMax) :
    2 * (hi - (bisectMid lo hi + 1)).toNat ≤ (hi - lo).toNat := by
  have hmid := bisectMid_eq h0 (Int.le_of_lt h1) h2
  have hMlt : bisectMid lo hi < hi := bisectMid_lt h0 h1 h2
  have hlt := Int.lt_ediv_mul (lo + hi) (show (0 : Int) < 2 by omega)
  have hmul2 : lo + hi - 1 ≤ bisectMid lo hi * 2 := by
    rw [hmid]; omega
  have hX : ((hi - (bisectMid lo hi + 1)).toNat : Int) = hi - (bisectMid lo hi + 1) :=
    Int.toNat_of_nonneg (by omega)
  have hW : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg (by omega)
  have hineq : ((2 * (hi - (bisectMid lo hi + 1)).toNat : Nat) : Int) ≤ ((hi - lo).toNat : Int) := by
    have h2 : ((2 * (hi - (bisectMid lo hi + 1)).toNat : Nat) : Int) =
        2 * (hi - (bisectMid lo hi + 1)) := by
      rw [Int.natCast_mul, Int.cast_ofNat_Int, hX]
    rw [h2, hW]
    omega
  exact Int.ofNat_le.mp hineq

theorem key_ite_bind_honest (rt : Rt) (key : Val) (k : Val → Val) (hk : KeyIs rt key k)
    (v : Val) (w : World) {β : Type} {rest : Val → M β} :
    (if key.is .none then (pure v >>= rest) else (pyCallOneArg rt key v >>= rest)) w =
      rest (k v) w := by
  by_cases hn : key.is .none = true
  · rw [if_pos hn]
    rw [M.bind_app, M.pure_app]
    rw [hk.1 hn v]
  · have hf : key.is .none = false := Bool.eq_false_iff.mpr hn
    rw [if_neg hn]
    rw [M.bind_app]
    simp only [pyCallOneArg]
    rw [hk.2 hf v w]

/-! ## Loop partition -/

theorem bisectRightLoop_partition
    (rt : Rt) (sqItem : SlotFn) (tp : Addr) (list item key : Val)
    (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (n : Int) (w0 : World)
    (hhon : HonestLt rt lt) (hkey : KeyIs rt key k) (hsw : StrictWeak lt)
    (hprobe : SeqProbe rt list sqItem get n) (hord : SortedBy lt k get n)
    (htp : tp = typeOf w0 item) :
    ∀ (fuel : Nat) (lo hi : Int) (compare : Option SlotFn),
      compare = slotOf w0 (typeOf w0 item) .tp_richcompare →
      0 ≤ lo → lo ≤ hi → hi ≤ ssizeMax → n ≤ ssizeMax →
      (hi - lo).toNat < 2 ^ fuel →
      ∀ (L H : Int), 0 ≤ L → L ≤ lo → hi ≤ H → H ≤ n →
      (∀ m, L ≤ m → m < lo → m < n → RightGo lt k get item m = true) →
      (∀ m, hi ≤ m → m < H → m < n → RightGo lt k get item m = false) →
      ∃ ip, bisectRightLoop rt sqItem tp list item key fuel lo hi compare w0 = .ok ip w0 ∧
        lo ≤ ip ∧ ip ≤ hi ∧
        (∀ m, L ≤ m → m < ip → m < n → RightGo lt k get item m = true) ∧
        (∀ m, ip ≤ m → m < H → m < n → RightGo lt k get item m = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi compare hcmp0 h0 hle hhi hn hfuel L H hL hLlo hhiH hHn hleft hright
    have heq : lo = hi := by
      have hw : (hi - lo).toNat < 1 := by simpa using hfuel
      omega
    subst heq
    refine ⟨lo, ?_, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
    · simp only [bisectRightLoop]
      rw [if_neg (show ¬ lo < lo by omega)]
      rfl
    · intro m hm1 hm2 hm3
      exact hleft m hm1 hm2 hm3
    · intro m hm1 hm2 hm3
      exact hright m hm1 hm2 hm3
  | succ f ih =>
    intro lo hi compare hcmp0 h0 hle hhi hn hfuel L H hL hLlo hhiH hHn hleft hright
    by_cases hlt : lo < hi
    · have hmid_bounds := bisectMid_ge h0 hlt hhi
      have hmid_lt := bisectMid_lt h0 hlt hhi
      have hmid_n : bisectMid lo hi < n := by omega
      have hmid_nonneg : 0 ≤ bisectMid lo hi := by omega
      simp only [bisectRightLoop]
      rw [if_pos hlt]
      rw [M.bind_app]
      have hprobe_mid := hprobe (bisectMid lo hi) w0 hmid_nonneg hmid_n
      rw [hprobe_mid]
      dsimp only
      rw [key_ite_bind_honest rt key k hkey (get (bisectMid lo hi)) w0]
      rw [M.bind_app]
      have hcmp_mid := compareRight_honest rt lt hhon compare tp item
        (k (get (bisectMid lo hi))) w0 hcmp0
      rw [hcmp_mid]
      dsimp only
      by_cases hgo : RightGo lt k get item (bisectMid lo hi) = true
      · have hgo' : (!lt item (k (get (bisectMid lo hi)))) = true := hgo
        rw [if_pos hgo']
        have hnew_le : bisectMid lo hi + 1 ≤ hi := by omega
        have hnew_width : (hi - (bisectMid lo hi + 1)).toNat < 2 ^ f := by
          have hw := hfuel
          rw [Nat.pow_succ] at hw
          have hw2 := bisectMid_width_right h0 hlt hhi
          omega
        have hleft' : ∀ m, L ≤ m → m < bisectMid lo hi + 1 → m < n →
            RightGo lt k get item m = true := by
          intro m hm1 hm2 hm3
          by_cases hmlo : m < lo
          · exact hleft m hm1 hmlo hm3
          · exact rightGo_mono lt k get item n hsw hord m (bisectMid lo hi) (by omega)
              (by omega) hmid_n hgo
        have hright' : ∀ m, hi ≤ m → m < H → m < n →
            RightGo lt k get item m = false := hright
        obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ :=
          ih (bisectMid lo hi + 1) hi compare hcmp0 (by omega) hnew_le hhi hn hnew_width
            L H hL (by omega) hhiH hHn hleft' hright'
        exact ⟨ip, hip, by omega, hip2, hp1, hp2⟩
      · have hgo' : (!lt item (k (get (bisectMid lo hi)))) = false :=
          Bool.eq_false_iff.mpr hgo
        rw [if_neg (by simp [hgo'])]
        have hnew_le : lo ≤ bisectMid lo hi := hmid_bounds
        have hnew_width : (bisectMid lo hi - lo).toNat < 2 ^ f := by
          have hw := hfuel
          rw [Nat.pow_succ] at hw
          have hw2 := bisectMid_width_left h0 hlt hhi
          omega
        have hleft' : ∀ m, L ≤ m → m < lo → m < n →
            RightGo lt k get item m = true := hleft
        have hright' : ∀ m, bisectMid lo hi ≤ m → m < H → m < n →
            RightGo lt k get item m = false := by
          intro m hm1 hm2 hm3
          by_cases hmhi : hi ≤ m
          · exact hright m hmhi hm2 hm3
          · exact rightGo_antitone lt k get item n hsw hord (bisectMid lo hi) m hmid_nonneg
              (by omega) hm3 (by simpa [RightGo] using hgo')
        obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ :=
          ih lo (bisectMid lo hi) compare hcmp0 h0 hnew_le (by omega) hn hnew_width
            L H hL hLlo (by omega) hHn hleft' hright'
        exact ⟨ip, hip, hip1, by omega, hp1, hp2⟩
    · have heq : lo = hi := by omega
      subst heq
      simp only [bisectRightLoop]
      rw [if_neg (show ¬ lo < lo by omega)]
      refine ⟨lo, rfl, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
      · intro m hm1 hm2 hm3
        exact hleft m hm1 hm2 hm3
      · intro m hm1 hm2 hm3
        exact hright m hm1 hm2 hm3

theorem bisectLeftLoop_partition
    (rt : Rt) (sqItem : SlotFn) (tp : Addr) (list item key : Val)
    (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (n : Int) (w0 : World)
    (hhon : HonestLt rt lt) (hkey : KeyIs rt key k) (hsw : StrictWeak lt)
    (hprobe : SeqProbe rt list sqItem get n) (hord : SortedBy lt k get n)
    (htp : tp = typeOf w0 item) :
    ∀ (fuel : Nat) (lo hi : Int) (compare : Option SlotFn),
      compare = slotOf w0 (typeOf w0 item) .tp_richcompare →
      0 ≤ lo → lo ≤ hi → hi ≤ ssizeMax → n ≤ ssizeMax →
      (hi - lo).toNat < 2 ^ fuel →
      ∀ (L H : Int), 0 ≤ L → L ≤ lo → hi ≤ H → H ≤ n →
      (∀ m, L ≤ m → m < lo → m < n → LeftGo lt k get item m = true) →
      (∀ m, hi ≤ m → m < H → m < n → LeftGo lt k get item m = false) →
      ∃ ip, bisectLeftLoop rt sqItem tp list item key fuel lo hi compare w0 = .ok ip w0 ∧
        lo ≤ ip ∧ ip ≤ hi ∧
        (∀ m, L ≤ m → m < ip → m < n → LeftGo lt k get item m = true) ∧
        (∀ m, ip ≤ m → m < H → m < n → LeftGo lt k get item m = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi compare hcmp0 h0 hle hhi hn hfuel L H hL hLlo hhiH hHn hleft hright
    have heq : lo = hi := by
      have hw : (hi - lo).toNat < 1 := by simpa using hfuel
      omega
    subst heq
    refine ⟨lo, ?_, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
    · simp only [bisectLeftLoop]
      rw [if_neg (show ¬ lo < lo by omega)]
      rfl
    · intro m hm1 hm2 hm3
      exact hleft m hm1 hm2 hm3
    · intro m hm1 hm2 hm3
      exact hright m hm1 hm2 hm3
  | succ f ih =>
    intro lo hi compare hcmp0 h0 hle hhi hn hfuel L H hL hLlo hhiH hHn hleft hright
    by_cases hlt : lo < hi
    · have hmid_bounds := bisectMid_ge h0 hlt hhi
      have hmid_lt := bisectMid_lt h0 hlt hhi
      have hmid_n : bisectMid lo hi < n := by omega
      have hmid_nonneg : 0 ≤ bisectMid lo hi := by omega
      simp only [bisectLeftLoop]
      rw [if_pos hlt]
      rw [M.bind_app]
      have hprobe_mid := hprobe (bisectMid lo hi) w0 hmid_nonneg hmid_n
      rw [hprobe_mid]
      dsimp only
      rw [key_ite_bind_honest rt key k hkey (get (bisectMid lo hi)) w0]
      rw [M.bind_app]
      have hcmp_mid := compareLeft_honest rt lt hhon compare tp item
        (k (get (bisectMid lo hi))) w0 htp hcmp0
      rw [hcmp_mid]
      dsimp only
      by_cases hgo : LeftGo lt k get item (bisectMid lo hi) = true
      · have hgo' : lt (k (get (bisectMid lo hi))) item = true := hgo
        rw [if_pos hgo']
        have hnew_le : bisectMid lo hi + 1 ≤ hi := by omega
        have hnew_width : (hi - (bisectMid lo hi + 1)).toNat < 2 ^ f := by
          have hw := hfuel
          rw [Nat.pow_succ] at hw
          have hw2 := bisectMid_width_right h0 hlt hhi
          omega
        have hleft' : ∀ m, L ≤ m → m < bisectMid lo hi + 1 → m < n →
            LeftGo lt k get item m = true := by
          intro m hm1 hm2 hm3
          by_cases hmlo : m < lo
          · exact hleft m hm1 hmlo hm3
          · exact leftGo_mono lt k get item n hsw hord m (bisectMid lo hi) (by omega)
              (by omega) hmid_n hgo
        have hright' : ∀ m, hi ≤ m → m < H → m < n →
            LeftGo lt k get item m = false := hright
        obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ :=
          ih (bisectMid lo hi + 1) hi compare hcmp0 (by omega) hnew_le hhi hn hnew_width
            L H hL (by omega) hhiH hHn hleft' hright'
        exact ⟨ip, hip, by omega, hip2, hp1, hp2⟩
      · have hgo' : lt (k (get (bisectMid lo hi))) item = false :=
          Bool.eq_false_iff.mpr hgo
        rw [if_neg (by simp [hgo'])]
        have hnew_le : lo ≤ bisectMid lo hi := hmid_bounds
        have hnew_width : (bisectMid lo hi - lo).toNat < 2 ^ f := by
          have hw := hfuel
          rw [Nat.pow_succ] at hw
          have hw2 := bisectMid_width_left h0 hlt hhi
          omega
        have hleft' : ∀ m, L ≤ m → m < lo → m < n →
            LeftGo lt k get item m = true := hleft
        have hright' : ∀ m, bisectMid lo hi ≤ m → m < H → m < n →
            LeftGo lt k get item m = false := by
          intro m hm1 hm2 hm3
          by_cases hmhi : hi ≤ m
          · exact hright m hmhi hm2 hm3
          · exact leftGo_antitone lt k get item n hsw hord (bisectMid lo hi) m hmid_nonneg
              (by omega) hm3 (by simpa [LeftGo] using hgo')
        obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ :=
          ih lo (bisectMid lo hi) compare hcmp0 h0 hnew_le (by omega) hn hnew_width
            L H hL hLlo (by omega) hHn hleft' hright'
        exact ⟨ip, hip, hip1, by omega, hp1, hp2⟩
    · have heq : lo = hi := by omega
      subst heq
      simp only [bisectLeftLoop]
      rw [if_neg (show ¬ lo < lo by omega)]
      refine ⟨lo, rfl, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
      · intro m hm1 hm2 hm3
        exact hleft m hm1 hm2 hm3
      · intro m hm1 hm2 hm3
        exact hright m hm1 hm2 hm3

theorem width_lt_fuel {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ ssizeMax) :
    (hi - lo).toNat < 2 ^ bisectFuel := by
  unfold bisectFuel
  have hsub : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg (by omega)
  have hc : ((hi - lo).toNat : Int) < ((2 ^ 64 : Nat) : Int) := by
    rw [hsub, Int.natCast_pow]
    unfold ssizeMax at h2
    omega
  exact Int.ofNat_lt.mp hc

theorem internalBisectRight_eq_loop
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val)
    (lo hi n : Int) (sqItem : SlotFn) (w : World)
    (hrec : ∀ loc w', enterRec loc w' = .ok () w')
    (hsize : hi = -1 → pySequenceSize rt list w = .ok n w)
    (hget : getSqItem list w = .ok sqItem w) :
    internalBisectRight rt enterRec list item lo hi key w =
      bisectRightLoop rt sqItem (typeOf w item) list item key bisectFuel lo
        (if hi = -1 then n else hi)
        (slotOf w (typeOf w item) .tp_richcompare) w := by
  unfold internalBisectRight
  by_cases hh : hi = -1
  · have hbeq : (hi == -1) = true := by simp [hh]
    simp only [hbeq, if_pos, M.bind_app]
    rw [hsize hh]
    dsimp only
    rw [hget]
    dsimp only
    rw [hrec " in _bisect.bisect_right" w]
    dsimp only
    rw [getW_app]
    simp [hh]
  · have hbeq : (hi == -1) = false := by simp [hh]
    have hnot : ¬ ((hi == -1) = true) := by simp [hbeq]
    rw [if_neg hnot]
    rw [M.bind_app, M.pure_app]
    dsimp only
    rw [M.bind_app, hget]
    dsimp only
    rw [M.bind_app]
    rw [hrec " in _bisect.bisect_right" w]
    dsimp only
    rw [M.bind_app, getW_app]
    simp [hh]

theorem internalBisectLeft_eq_loop
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val)
    (lo hi n : Int) (sqItem : SlotFn) (w : World)
    (hrec : ∀ loc w', enterRec loc w' = .ok () w')
    (hsize : hi = -1 → pySequenceSize rt list w = .ok n w)
    (hget : getSqItem list w = .ok sqItem w) :
    internalBisectLeft rt enterRec list item lo hi key w =
      bisectLeftLoop rt sqItem (typeOf w item) list item key bisectFuel lo
        (if hi = -1 then n else hi)
        (slotOf w (typeOf w item) .tp_richcompare) w := by
  unfold internalBisectLeft
  by_cases hh : hi = -1
  · have hbeq : (hi == -1) = true := by simp [hh]
    simp only [hbeq, if_pos, M.bind_app]
    rw [hsize hh]
    dsimp only
    rw [hget]
    dsimp only
    rw [hrec " in _bisect.bisect_left" w]
    dsimp only
    rw [getW_app]
    simp [hh]
  · have hbeq : (hi == -1) = false := by simp [hh]
    have hnot : ¬ ((hi == -1) = true) := by simp [hbeq]
    rw [if_neg hnot]
    rw [M.bind_app, M.pure_app]
    dsimp only
    rw [M.bind_app, hget]
    dsimp only
    rw [M.bind_app]
    rw [hrec " in _bisect.bisect_left" w]
    dsimp only
    rw [M.bind_app, getW_app]
    simp [hh]

/-- The documented `bisect_right` partition, for any element type with a strict weak
order comparison and a pure key: with `0 ≤ lo ≤ hiEff ≤ n` (`hi = -1` or `None` means
`PySequence_Size(list) = n`), the search returns `ip ∈ [lo, hiEff]` with
`not (item < key(a[m]))` for `lo ≤ m < ip` and `item < key(a[m])` for `ip ≤ m < hiEff`. -/
def BisectRightPartition : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (list item key : Val)
    (lo hi n : Int) (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val)
    (sqItem : SlotFn) (w : World),
    (∀ loc w', enterRec loc w' = .ok () w') →
    HonestLt rt lt → KeyIs rt key k → StrictWeak lt → SortedBy lt k get n →
    (hi = -1 → pySequenceSize rt list w = .ok n w) →
    getSqItem list w = .ok sqItem w →
    SeqProbe rt list sqItem get n →
    0 ≤ lo → lo ≤ (if hi = -1 then n else hi) →
    (if hi = -1 then n else hi) ≤ n → n ≤ ssizeMax →
    ∃ ip, bisectRightImpl rt enterRec list item lo hi key w = .ok ip w ∧
      lo ≤ ip ∧ ip ≤ (if hi = -1 then n else hi) ∧
      (∀ m, lo ≤ m → m < ip → m < n → lt item (k (get m)) = false) ∧
      (∀ m, ip ≤ m → m < (if hi = -1 then n else hi) → m < n →
        lt item (k (get m)) = true)

theorem bisectRightPartition_proven : BisectRightPartition := by
  intro rt enterRec list item key lo hi n lt k get sqItem w hrec hhon hkey hsw hord hsize
    hget hprobe h0 hle hhi hn
  have hhiEff : (if hi = -1 then n else hi) ≤ ssizeMax := Int.le_trans hhi hn
  have hfuel := width_lt_fuel h0 hle hhiEff
  have hloop := bisectRightLoop_partition rt sqItem (typeOf w item) list item key lt k get n w
    hhon hkey hsw hprobe hord rfl bisectFuel lo (if hi = -1 then n else hi)
    (slotOf w (typeOf w item) .tp_richcompare) rfl h0 hle hhiEff hn hfuel
    lo (if hi = -1 then n else hi) (by omega) (Int.le_refl _) (Int.le_refl _) hhi
    (fun m hm1 hm2 hm3 => by omega) (fun m hm1 hm2 hm3 => by omega)
  obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ := hloop
  have hbody := internalBisectRight_eq_loop rt enterRec list item key lo hi n sqItem w
    hrec hsize hget
  refine ⟨ip, ?_, hip1, hip2, ?_, ?_⟩
  · rw [bisectRightImpl, hbody]; exact hip
  · intro m hm1 hm2 hm3
    have := hp1 m hm1 hm2 hm3
    simpa [RightGo] using this
  · intro m hm1 hm2 hm3
    have := hp2 m hm1 hm2 hm3
    simpa [RightGo] using this

/-- The documented `bisect_left` partition: `key(a[m]) < item` for `lo ≤ m < ip` and
`not (key(a[m]) < item)` for `ip ≤ m < hiEff`. -/
def BisectLeftPartition : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (list item key : Val)
    (lo hi n : Int) (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val)
    (sqItem : SlotFn) (w : World),
    (∀ loc w', enterRec loc w' = .ok () w') →
    HonestLt rt lt → KeyIs rt key k → StrictWeak lt → SortedBy lt k get n →
    (hi = -1 → pySequenceSize rt list w = .ok n w) →
    getSqItem list w = .ok sqItem w →
    SeqProbe rt list sqItem get n →
    0 ≤ lo → lo ≤ (if hi = -1 then n else hi) →
    (if hi = -1 then n else hi) ≤ n → n ≤ ssizeMax →
    ∃ ip, bisectLeftImpl rt enterRec list item lo hi key w = .ok ip w ∧
      lo ≤ ip ∧ ip ≤ (if hi = -1 then n else hi) ∧
      (∀ m, lo ≤ m → m < ip → m < n → lt (k (get m)) item = true) ∧
      (∀ m, ip ≤ m → m < (if hi = -1 then n else hi) → m < n →
        lt (k (get m)) item = false)

theorem bisectLeftPartition_proven : BisectLeftPartition := by
  intro rt enterRec list item key lo hi n lt k get sqItem w hrec hhon hkey hsw hord hsize
    hget hprobe h0 hle hhi hn
  have hhiEff : (if hi = -1 then n else hi) ≤ ssizeMax := Int.le_trans hhi hn
  have hfuel := width_lt_fuel h0 hle hhiEff
  have hloop := bisectLeftLoop_partition rt sqItem (typeOf w item) list item key lt k get n w
    hhon hkey hsw hprobe hord rfl bisectFuel lo (if hi = -1 then n else hi)
    (slotOf w (typeOf w item) .tp_richcompare) rfl h0 hle hhiEff hn hfuel
    lo (if hi = -1 then n else hi) (by omega) (Int.le_refl _) (Int.le_refl _) hhi
    (fun m hm1 hm2 hm3 => by omega) (fun m hm1 hm2 hm3 => by omega)
  obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ := hloop
  have hbody := internalBisectLeft_eq_loop rt enterRec list item key lo hi n sqItem w
    hrec hsize hget
  refine ⟨ip, ?_, hip1, hip2, ?_, ?_⟩
  · rw [bisectLeftImpl, hbody]; exact hip
  · intro m hm1 hm2 hm3
    exact hp1 m hm1 hm2 hm3
  · intro m hm1 hm2 hm3
    exact hp2 m hm1 hm2 hm3


end PyLean.Bisect
