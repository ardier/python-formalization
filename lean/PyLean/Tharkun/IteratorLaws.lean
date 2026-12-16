import PyLean.Tharkun.Model
set_option maxRecDepth 8192
namespace PyLean.Tharkun
open PyLean.StrSearch

/-- contract-itertools-more:repeat-length -/
def ContractItertoolsMoreRepeatLength : Prop :=
  ∀ (x : Int) (n : Int) (g0 : ssizeMin ≤ n ∧ n ≤ ssizeMax ∧ ((max 0 n + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.list (← TypedSort.materialize (← TypedSort.repeatStream x n)))))) (pure ((BuiltinCmp.maximum (0 : Int) n [])) : Py _)

theorem contractItertoolsMoreRepeatLength_proven : ContractItertoolsMoreRepeatLength := by
  intro x n g0
  have len : ((List.replicate n.toNat x).length : Int) = max 0 n := by
    rw [List.length_replicate]; omega
  have count : Itertools.InSsize n := ⟨g0.1, g0.2.1⟩
  have hs := TypedSort.listValues_proven _ (List.replicate n.toNat x)
    (by rw [len]; unfold ssizeMax at *; omega)
  rw [TypedSort.expected, len, ite_eq_left g0.2.2] at hs
  left; refine ⟨max 0 n, ?_, by rw [BuiltinCmp.extrema_proven.1]; rfl⟩
  simp only [(TypedSort.repeatValues_proven _ x n), ite_eq_left count, hs, id, bind, Except.bind,
    pure, Except.pure, BuiltinSeq.objectSize, BytesObj.Seq.listLength, len]

/-- int-ops:lshift-mul -/
def IntOpsLshiftMul : Prop :=
  ∀ (x : Int) (k : Int) (w0 : (k ≥ (0 : Int))) (w1 : (k ≤ (64 : Int))) (g0 : ((1 : Int) = 0 ∨ (k < (2 : Int) ^ 63 ∧ LongObj.lshiftNeed (1 : Int) k.toNat ≤ LongObj.maxLongDigits))) (g1 : (x = 0 ∨ (k < (2 : Int) ^ 63 ∧ LongObj.lshiftNeed x k.toNat ≤ LongObj.maxLongDigits))) (g2 : ∀ result1, (do (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt (1 : Int)) (.ofInt k))) = Except.ok result1 → MathInt.digitCount x.natAbs + MathInt.digitCount result1.natAbs + 2 ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt x) (.ofInt k))) (do (LongObj.Long.toInt <$> LongObj.longMul false (.ofInt x) (.ofInt (← (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt (1 : Int)) (.ofInt k))))))

theorem intOpsLshiftMul_proven : IntOpsLshiftMul := by
  intro x k w0 w1 g0 g1 g2
  have hk : k < (2 : Int) ^ 63 := by
    rcases g0 with h | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact h
  have hneed1 : LongObj.lshiftNeed (1 : Int) k.toNat ≤ LongObj.maxLongDigits := by
    rcases g0 with h | ⟨_, h⟩
    · exact absurd h (by decide)
    · exact h
  have hshift1 : LongObj.longLshift (LongObj.Long.ofInt (1 : Int)) (LongObj.Long.ofInt k) =
      .ok (LongObj.Long.ofInt (1 * 2 ^ k.toNat)) := by
    rw [LongObj.longLshift_int64 (1 : Int) k w0 hk, LongObj.longLshiftInt64_spec]
    simp [hneed1]
  have hmap1 : (LongObj.Long.toInt <$>
      LongObj.longLshift (LongObj.Long.ofInt (1 : Int)) (LongObj.Long.ofInt k)) =
      .ok ((2 : Int) ^ k.toNat) := by
    rw [hshift1]
    simp [Functor.map, Except.map, LongObj.Long.toInt_ofInt]
  have hshiftx : LongObj.longLshift (LongObj.Long.ofInt x) (LongObj.Long.ofInt k) =
      .ok (LongObj.Long.ofInt (x * 2 ^ k.toNat)) := by
    by_cases hx : x = 0
    · subst hx
      simpa using (LongObj.longLshift_spec 0 k).2.1 w0 rfl
    · rcases g1 with hx0 | ⟨_, hneedx⟩
      · exact absurd hx0 hx
      · rw [LongObj.longLshift_int64 x k w0 hk, LongObj.longLshiftInt64_spec]
        simp [hx, hneedx]
  refine Or.inl ⟨x * 2 ^ k.toNat, ?_, ?_⟩
  · rw [hshiftx]
    simp [Functor.map, Except.map, LongObj.Long.toInt_ofInt]
  · have hs : MathInt.digitCount x.natAbs +
        MathInt.digitCount ((2 : Int) ^ k.toNat).natAbs + 2 ≤ LongObj.maxLongDigits :=
      g2 _ hmap1
    have hm := LongObj.longMul_spec false x ((2 : Int) ^ k.toNat) (by simp) hs
    rw [hmap1]
    simp only [bind, Except.bind]
    rw [hm]
    simp [Functor.map, Except.map, LongObj.Long.toInt_ofInt]

/-- int-ops:rshift-floordiv -/
def IntOpsRshiftFloordiv : Prop :=
  ∀ (x : Int) (k : Int) (w0 : (k ≥ (0 : Int))) (w1 : (k ≤ (64 : Int))) (g0 : ((1 : Int) = 0 ∨ (k < (2 : Int) ^ 63 ∧ LongObj.lshiftNeed (1 : Int) k.toNat ≤ LongObj.maxLongDigits))) (g1 : MathInt.digitCount x.natAbs ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.longRshift (.ofInt x) (.ofInt k))) (do (Prod.fst <$> MathInt.divmod x (← (LongObj.Long.toInt <$> LongObj.longLshift (.ofInt (1 : Int)) (.ofInt k)))))

theorem intOpsRshiftFloordiv_proven : IntOpsRshiftFloordiv := by
  intro x k w0 w1 g0 g1
  have hk0 : 0 ≤ k := w0
  rcases g0 with hbad | ⟨hklt, hneed⟩
  · exact absurd hbad (by decide)
  have hr := PyLean.LongObj.rshiftExact_proven x k g1
  rw [ite_eq_right (by omega)] at hr
  have hl := (PyLean.LongObj.lshiftExact_proven (1 : Int) k).2.2.2.1 hk0 hklt (by decide)
  rw [ite_eq_left hneed, Int.one_mul] at hl
  have hwpos : (0 : Int) < 2 ^ k.toNat := Int.pow_pos (by decide)
  have hwne : (2 : Int) ^ k.toNat ≠ 0 := Int.ne_of_gt hwpos
  obtain ⟨q, r, hd, hx, hp, _⟩ := (PyLean.MathInt.divmod_floor_proven x (2 ^ k.toNat)).2 hwne
  obtain ⟨hr0, hrlt⟩ := hp hwpos
  have hx' : r + 2 ^ k.toNat * q = x := by
    rw [Int.mul_comm (2 ^ k.toNat) q]
    omega
  have hq : x / 2 ^ k.toNat = q := ((Int.ediv_emod_unique hwpos).2 ⟨hx', hr0, hrlt⟩).1
  refine Or.inl ⟨x / 2 ^ k.toNat, ?_, ?_⟩
  · simp only [hr, Functor.map, Except.map, LongObj.Long.toInt_ofInt]
  · simp only [hl, Functor.map, Except.map, LongObj.Long.toInt_ofInt]
    simp only [bind, Except.bind, hd, hq]

/-- iter-builtins:range-contains -/
def IterBuiltinsRangeContains : Prop :=
  ∀ (a : Int) (b : Int) (x : Int) (w0 : (x ≥ a)) (w1 : (x < b)),
    Tharkun.Adapter.Agree (do pure (RangeSlice.rangeContainsLong (← RangeSlice.rangeNew a b none) x)) (pure (true) : Py _)

theorem iterBuiltinsRangeContains_proven : IterBuiltinsRangeContains := by
  intro a b x w0 w1
  have hnew : RangeSlice.rangeNew a b none = .ok (RangeSlice.makeRangeObject a b 1) := rfl
  have hmem : RangeSlice.rangeContainsLong (RangeSlice.makeRangeObject a b 1) x = true := by
    unfold RangeSlice.rangeContainsLong RangeSlice.makeRangeObject
    simp [w0, w1]
  refine Or.inl ⟨true, ?_, rfl⟩
  simp [hnew, hmem]

/-- A successful long_mod returning zero implies divisibility without assuming
    space for every possible division intermediate. Shared by both step directions. -/
private theorem modZeroDivides {v w : Int} {l : LongObj.Long}
    (h : LongObj.longMod (.ofInt v) (.ofInt w) = .ok l)
    (hl : l.toInt = 0) (hw : w ≠ 0) : w ∣ v := by
  have alloc_le {n : Nat} (h : LongObj.longAlloc n = .ok ()) : n ≤ LongObj.maxLongDigits := by
    by_cases hc : n ≤ LongObj.maxLongDigits
    · exact hc
    · have h2 := (LongObj.longAllocLimit_proven n).2 (by omega)
      rw [h2] at h
      cases h

  have flip_digits_toInt (d : Nat) :
      (LongObj.Long.flip (⟨false, MathInt.digitsOf d⟩ : LongObj.Long)).toInt = -(d : Int) := by
    by_cases hd : d = 0
    · subst hd
      simp [LongObj.Long.flip, LongObj.Long.toInt]
    · have hne : MathInt.digitsOf d ≠ [] := by rw [Ne, LongObj.digitsOf_eq_nil]; omega
      simp [LongObj.Long.flip, LongObj.Long.toInt, hne, LongObj.val_digitsOf]

  have xSubGo_alloc {neg : Bool} {a b : List Nat} {l : LongObj.Long}
      (h : LongObj.xSubGo neg a b = .ok l) : LongObj.longAlloc a.length = .ok () := by
    unfold LongObj.xSubGo at h
    cases hl : LongObj.longAlloc a.length with
    | error e => rw [hl] at h; simp [bind, Except.bind] at h
    | ok u => rfl

  have xSub_ok_toInt : ∀ (p q : List Nat) (l : LongObj.Long),
      LongObj.xSub p q = .ok l → LongObj.IsDigits p → LongObj.IsDigits q →
      LongObj.Normal p → LongObj.Normal q →
      l.toInt = (LongObj.val p : Int) - LongObj.val q := by
    intro p q l h hp hq np nq
    unfold LongObj.xSub at h
    by_cases h1 : p.length < q.length
    · rw [if_pos h1] at h
      have hle : LongObj.val p ≤ LongObj.val q := Nat.le_of_lt (LongObj.val_lt_of_length hp hq nq h1)
      have hsz : q.length ≤ LongObj.maxLongDigits := alloc_le (xSubGo_alloc h)
      rw [LongObj.xSubGo_spec hq hp (by omega) hsz hle] at h
      have hl : l = LongObj.Long.flip (⟨false, MathInt.digitsOf (LongObj.val q - LongObj.val p)⟩ : LongObj.Long) := by
        simpa using h.symm
      rw [hl, flip_digits_toInt]
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p.length = q.length
      · rw [if_pos h2] at h
        cases hsc : LongObj.scanDiff p q p.length with
        | none =>
          simp only [hsc] at h
          have hl : l = (⟨false, []⟩ : LongObj.Long) := by simpa using h.symm
          rw [hl]
          have hpq : p = q := by
            apply LongObj.eq_of_getD_eq h2
            intro k hk
            exact LongObj.scanDiff_none hsc k hk
          subst hpq
          simp [LongObj.Long.toInt]
        | some i =>
          simp only [hsc] at h
          obtain ⟨hi, hne, hgt⟩ := LongObj.scanDiff_some hsc
          have hib : i < q.length := by omega
          have hdrop := LongObj.drop_eq_of_getD h2 hgt
          have hvp := LongObj.val_split_at (a := p) hi
          have hvq := LongObj.val_split_at (a := q) hib
          by_cases hlt : p.getD i 0 < q.getD i 0
          · rw [if_pos hlt] at h
            have hsz : (q.take (i + 1)).length ≤ LongObj.maxLongDigits := alloc_le (xSubGo_alloc h)
            have hle : LongObj.val (p.take (i + 1)) ≤ LongObj.val (q.take (i + 1)) :=
              Nat.le_of_lt (LongObj.val_take_lt hp hq hi hib hlt)
            rw [LongObj.xSubGo_spec (LongObj.isDigits_take hq _) (LongObj.isDigits_take hp _)
              (by simp; omega) (by omega) hle] at h
            have hl : l = LongObj.Long.flip (⟨false, MathInt.digitsOf (LongObj.val (q.take (i+1)) - LongObj.val (p.take (i+1)))⟩ : LongObj.Long) := by
              simpa using h.symm
            rw [hl, flip_digits_toInt]
            rw [hvp, hvq, hdrop]
            simp
            rw [Int.natCast_sub hle]
            omega
          · rw [if_neg hlt] at h
            have hgt' : q.getD i 0 < p.getD i 0 := by omega
            have hsz : (p.take (i + 1)).length ≤ LongObj.maxLongDigits := alloc_le (xSubGo_alloc h)
            have hle : LongObj.val (q.take (i + 1)) ≤ LongObj.val (p.take (i + 1)) :=
              Nat.le_of_lt (LongObj.val_take_lt hq hp hib hi hgt')
            rw [LongObj.xSubGo_spec (LongObj.isDigits_take hp _) (LongObj.isDigits_take hq _)
              (by simp; omega) (by omega) hle] at h
            have hl : l = (⟨false, MathInt.digitsOf (LongObj.val (p.take (i+1)) - LongObj.val (q.take (i+1)))⟩ : LongObj.Long) := by
              simpa using h.symm
            rw [hl]
            rw [LongObj.Long.toInt, if_neg (by simp), LongObj.val_digitsOf, hvp, hvq, hdrop]
            simp
            rw [Int.natCast_sub hle]
            omega
      · rw [if_neg h2] at h
        have h3 : q.length < p.length := by omega
        have hle : LongObj.val q ≤ LongObj.val p := Nat.le_of_lt (LongObj.val_lt_of_length hq hp np h3)
        have hsz : p.length ≤ LongObj.maxLongDigits := alloc_le (xSubGo_alloc h)
        rw [LongObj.xSubGo_spec hp hq (by omega) hsz hle] at h
        have hl : l = (⟨false, MathInt.digitsOf (LongObj.val p - LongObj.val q)⟩ : LongObj.Long) := by
          simpa using h.symm
        rw [hl]
        rw [LongObj.Long.toInt, if_neg (by simp), LongObj.val_digitsOf, Int.natCast_sub hle]

  have xAddSigned_xAdd {neg : Bool} {a b : List Nat} {l : LongObj.Long}
      (h : LongObj.xAddSigned neg a b = .ok l) :
      ∃ z, LongObj.xAdd a b = .ok z := by
    unfold LongObj.xAddSigned at h
    cases hx : LongObj.xAdd a b with
    | error e => rw [hx] at h; simp [bind, Except.bind] at h
    | ok z => exact ⟨z, rfl⟩

  have xAdd_alloc_bound {a b : List Nat} {z : List Nat}
      (h : LongObj.xAdd a b = .ok z) :
      max a.length b.length + 1 ≤ LongObj.maxLongDigits := by
    unfold LongObj.xAdd at h
    by_cases hlt : a.length < b.length
    · simp only [if_pos hlt] at h
      have hl : LongObj.longAlloc (b.length + 1) = .ok () := by
        cases hc : LongObj.longAlloc (b.length + 1) with
        | error e => rw [hc] at h; simp [bind, Except.bind] at h
        | ok u => rfl
      have := alloc_le hl
      omega
    · simp only [if_neg hlt] at h
      have hl : LongObj.longAlloc (a.length + 1) = .ok () := by
        cases hc : LongObj.longAlloc (a.length + 1) with
        | error e => rw [hc] at h; simp [bind, Except.bind] at h
        | ok u => rfl
      have := alloc_le hl
      omega

  have compact_sized {v : Int} (h : (LongObj.Long.ofInt v).isCompact = true) :
      LongObj.Sized v := by
    unfold LongObj.Sized
    have hlen : (LongObj.Long.ofInt v).ds.length ≤ 1 := by
      simpa [LongObj.Long.isCompact] using h
    rw [LongObj.length_ofInt_ds] at hlen
    have hM : 2 ≤ LongObj.maxLongDigits := by decide
    omega

  have longAdd_ok_toInt : ∀ (a b : Int) (l : LongObj.Long),
      LongObj.longAdd (LongObj.Long.ofInt a) (LongObj.Long.ofInt b) = .ok l → l.toInt = a + b := by
    intro a b l h
    have h0 := h
    have hM : 2 ≤ LongObj.maxLongDigits := by decide
    by_cases hc : LongObj.bothCompact (LongObj.Long.ofInt a) (LongObj.Long.ofInt b) = true
    · have hcab : (LongObj.Long.ofInt a).isCompact = true ∧ (LongObj.Long.ofInt b).isCompact = true := by
        simpa [LongObj.bothCompact, Bool.and_eq_true] using hc
      have ha := compact_sized hcab.1
      have hb := compact_sized hcab.2
      rw [LongObj.longAdd_spec a b ha hb] at h0
      injection h0 with hh
      rw [← hh, LongObj.toInt_ofInt_eq]
    · unfold LongObj.longAdd at h
      rw [if_neg hc] at h
      by_cases hA : (LongObj.Long.ofInt a).neg = true
      · by_cases hB : (LongObj.Long.ofInt b).neg = true
        · rw [if_pos hA, if_pos hB] at h
          obtain ⟨z, hz⟩ := xAddSigned_xAdd h
          have hbound := xAdd_alloc_bound hz
          have ha : LongObj.Sized a := by
            unfold LongObj.Sized
            simp only [LongObj.length_ofInt_ds] at hbound
            omega
          have hb : LongObj.Sized b := by
            unfold LongObj.Sized
            simp only [LongObj.length_ofInt_ds] at hbound
            omega
          rw [LongObj.longAdd_spec a b ha hb] at h0
          injection h0 with hh
          rw [← hh, LongObj.toInt_ofInt_eq]
        · rw [if_pos hA, if_neg hB] at h
          have ha0 : a < 0 := by
            have : (LongObj.Long.ofInt a).neg = decide (a < 0) := rfl
            rw [this] at hA; exact of_decide_eq_true hA
          have hb0 : ¬ b < 0 := by
            intro hlt
            apply hB
            rw [show (LongObj.Long.ofInt b).neg = decide (b < 0) from rfl]
            simp [hlt]
          have hx := xSub_ok_toInt (LongObj.Long.ofInt b).ds (LongObj.Long.ofInt a).ds l h
            (LongObj.digitsOf_digits b.natAbs) (LongObj.digitsOf_digits a.natAbs)
            (LongObj.normal_digitsOf b.natAbs) (LongObj.normal_digitsOf a.natAbs)
          simp only [LongObj.val_ofInt] at hx
          rw [hx]
          have hbn : (b.natAbs : Int) = b := by omega
          rw [hbn]
          omega
      · by_cases hB : (LongObj.Long.ofInt b).neg = true
        · rw [if_neg hA, if_pos hB] at h
          have ha0 : ¬ a < 0 := by
            intro hlt
            apply hA
            rw [show (LongObj.Long.ofInt a).neg = decide (a < 0) from rfl]
            simp [hlt]
          have hb0 : b < 0 := by
            have : (LongObj.Long.ofInt b).neg = decide (b < 0) := rfl
            rw [this] at hB; exact of_decide_eq_true hB
          have hx := xSub_ok_toInt (LongObj.Long.ofInt a).ds (LongObj.Long.ofInt b).ds l h
            (LongObj.digitsOf_digits a.natAbs) (LongObj.digitsOf_digits b.natAbs)
            (LongObj.normal_digitsOf a.natAbs) (LongObj.normal_digitsOf b.natAbs)
          simp only [LongObj.val_ofInt] at hx
          rw [hx]
          have hbn : (b.natAbs : Int) = -b := by omega
          rw [hbn]
          omega
        · rw [if_neg hA, if_neg hB] at h
          obtain ⟨z, hz⟩ := xAddSigned_xAdd h
          have hbound := xAdd_alloc_bound hz
          have ha : LongObj.Sized a := by
            unfold LongObj.Sized
            simp only [LongObj.length_ofInt_ds] at hbound
            omega
          have hb : LongObj.Sized b := by
            unfold LongObj.Sized
            simp only [LongObj.length_ofInt_ds] at hbound
            omega
          rw [LongObj.longAdd_spec a b ha hb] at h0
          injection h0 with hh
          rw [← hh, LongObj.toInt_ofInt_eq]

  have longRem_ofInt {v w : Int} {md : LongObj.Long}
      (h : LongObj.longRem (LongObj.Long.ofInt v) (LongObj.Long.ofInt w) = .ok md)
      (hw : w ≠ 0) : md = LongObj.Long.ofInt (v.tmod w) := by
    by_cases hs : MathInt.digitCount v.natAbs + 1 ≤ LongObj.maxLongDigits
    · rw [LongObj.longRem_spec v w hw hs] at h
      injection h with hh
      rw [← hh]
    · have dA := LongObj.digitsOf_digits v.natAbs
      have dB := LongObj.digitsOf_digits w.natAbs
      have nB := LongObj.normal_digitsOf w.natAbs
      have hne : MathInt.digitsOf w.natAbs ≠ [] := by rw [Ne, LongObj.digitsOf_eq_nil]; omega
      have hlen : ¬ (MathInt.digitsOf w.natAbs).length = 0 := by
        intro hh; exact hne (List.eq_nil_of_length_eq_zero hh)
      have hds : (LongObj.Long.ofInt v).ds = MathInt.digitsOf v.natAbs := rfl
      have hdb : (LongObj.Long.ofInt w).ds = MathInt.digitsOf w.natAbs := rfl
      have hna : (LongObj.Long.ofInt v).neg = decide (v < 0) := rfl
      have hrem := LongObj.rem_sign v (v.natAbs % w.natAbs)
      have etm : (if v < 0 then -((v.natAbs % w.natAbs : Nat) : Int)
          else ((v.natAbs % w.natAbs : Nat) : Int)) = v.tmod w := (LongObj.tmod_natAbs v w).symm
      rw [etm] at hrem
      unfold LongObj.longRem at h
      simp only [hds, hdb, hna, hlen, ite_false] at h
      by_cases hm : LongObj.magLess (MathInt.digitsOf v.natAbs) (MathInt.digitsOf w.natAbs) = true
      · have hlt := LongObj.magLess_lt dA dB nB hm
        rw [LongObj.val_digitsOf, LongObj.val_digitsOf] at hlt
        simp only [hm, ite_true] at h
        injection h with hh
        rw [← hh]
        have e2 : v.tmod w = v := by
          rw [LongObj.tmod_natAbs, Nat.mod_eq_of_lt hlt]
          split <;> omega
        rw [e2]
      · simp only [hm, Bool.false_eq_true, ite_false] at h
        by_cases h1 : (MathInt.digitsOf w.natAbs).length = 1
        · rw [if_pos h1] at h
          generalize hN : MathInt.digitsOf w.natAbs = bd at *
          match bd, h1, dB, nB with
          | [n], _, dB, nB =>
            have hn : n < 2 ^ 30 := (LongObj.isDigits_cons.1 dB).1
            have hn0 : 0 < n := by
              have := nB (by simp)
              simp at this
              omega
            have hbv : w.natAbs = n := by
              have := LongObj.val_digitsOf w.natAbs
              rw [hN] at this
              simpa using this.symm
            have hr : (LongObj.inplaceDivrem1 n (MathInt.digitsOf v.natAbs)).2 = v.natAbs % n := by
              obtain ⟨_, _, h3, h4⟩ := LongObj.inplaceDivrem1_spec hn0 hn _ dA
              rw [LongObj.val_digitsOf] at h4
              generalize LongObj.inplaceDivrem1 n (MathInt.digitsOf v.natAbs) = p at *
              obtain ⟨q, r⟩ := p
              simp only at h3 h4 ⊢
              exact ((Nat.div_mod_unique hn0 (a := v.natAbs) (c := r) (d := LongObj.val q)).2
                ⟨by omega, h3⟩).2.symm
            have hrlt : v.natAbs % n < 2 ^ 30 := by
              have := Nat.mod_lt v.natAbs hn0
              omega
            simp only [LongObj.rem1, List.getD_cons_zero] at h
            rw [LongObj.inplaceRem1_eq hn0 hn _ dA, hr] at h
            rw [hbv] at hrem
            generalize v.natAbs % n = m at *
            have hsingle := LongObj.fromSingle_eq (x := (m : Int)) (by rw [Int.natAbs_natCast]; exact hrlt)
            rw [hsingle, LongObj.Long.ofInt_natCast] at h
            injection h with hh
            rw [← hh]
            exact hrem
        · rw [if_neg h1] at h
          have hbig : MathInt.digitCount v.natAbs + 1 > LongObj.maxLongDigits := by omega
          have hx : LongObj.xDivrem (MathInt.digitsOf v.natAbs) (MathInt.digitsOf w.natAbs) =
              .error (.overflowError "too many digits in integer") := by
            unfold LongObj.xDivrem
            rw [LongObj.length_digitsOf]
            have ha : ¬ (MathInt.digitCount v.natAbs + 1 ≤ LongObj.maxLongDigits) := by omega
            have hl : LongObj.longAlloc (MathInt.digitCount v.natAbs + 1) =
                .error (.overflowError "too many digits in integer") := by
              unfold LongObj.longAlloc
              simp [ha]
            rw [hl]
            rfl
          rw [hx] at h
          cases h

  have lMod_zero_dvd {v w : Int} {l : LongObj.Long}
      (h : LongObj.lMod (LongObj.Long.ofInt v) (LongObj.Long.ofInt w) = .ok l)
      (hl : l.toInt = 0) (hw : w ≠ 0) : w ∣ v := by
    have hdv : (LongObj.Long.ofInt v).ds.length = MathInt.digitCount v.natAbs := LongObj.length_ofInt_ds v
    have hdw : (LongObj.Long.ofInt w).ds.length = MathInt.digitCount w.natAbs := LongObj.length_ofInt_ds w
    unfold LongObj.lMod at h
    simp only [hdv, hdw] at h
    by_cases h1 : MathInt.digitCount v.natAbs = 1 ∧ MathInt.digitCount w.natAbs = 1
    · rw [if_pos h1] at h
      injection h with hh
      have hr : (MathInt.fastDivmod v w).2 = 0 := by
        rw [← hh] at hl
        simpa [LongObj.fastPair, LongObj.toInt_ofInt_eq] using hl
      have hp : MathInt.IsFloorDivmod v w (MathInt.fastDivmod v w).1 (MathInt.fastDivmod v w).2 :=
        MathInt.fastDivmod_floor v w (LongObj.one_digit_ne_zero h1.1) (LongObj.one_digit_ne_zero h1.2)
      rw [MathInt.IsFloorDivmod] at hp
      obtain ⟨he, _, _⟩ := hp
      refine ⟨(MathInt.fastDivmod v w).1, ?_⟩
      rw [Int.mul_comm]
      omega
    · rw [if_neg h1] at h
      cases hrem : LongObj.longRem (LongObj.Long.ofInt v) (LongObj.Long.ofInt w) with
      | error e => rw [hrem] at h; simp [bind, Except.bind] at h
      | ok md =>
        rw [hrem] at h
        simp only at h
        have hmd_eq : md = LongObj.Long.ofInt (v.tmod w) := longRem_ofInt hrem hw
        by_cases hfix : LongObj.needsFix md (LongObj.Long.ofInt w) = true
        · rw [if_pos hfix] at h
          have hadd : l.toInt = (v.tmod w) + w := by
            rw [hmd_eq] at h
            exact longAdd_ok_toInt (v.tmod w) w l h
          have ht : v.tmod w = -w := by
            have h2 : (v.tmod w) + w = 0 := by rw [← hadd]; exact hl
            omega
          refine ⟨v.tdiv w - 1, ?_⟩
          have hmul := Int.mul_tdiv_add_tmod v w
          rw [ht] at hmul
          rw [Int.mul_sub, Int.mul_one]
          omega
        · rw [if_neg hfix] at h
          injection h with hh
          have hm0 : md.toInt = 0 := by rw [hh]; exact hl
          rw [hmd_eq] at hm0
          have ht : v.tmod w = 0 := by simpa [LongObj.toInt_ofInt_eq] using hm0
          refine ⟨v.tdiv w, ?_⟩
          have hmul := Int.mul_tdiv_add_tmod v w
          rw [ht] at hmul
          omega
  exact lMod_zero_dvd h hl hw

/-- iter-builtins:range-contains-step-neg -/
def IterBuiltinsRangeContainsStepNeg : Prop :=
  ∀ (a : Int) (b : Int) (s : Int) (x : Int) (w0 : (s < (0 : Int))) (w1 : (x > b)) (w2 : (x ≤ a)) (w3 : (do pure (decide ((← (LongObj.Long.toInt <$> (LongObj.longMod (LongObj.Long.ofInt (x - a)) (LongObj.Long.ofInt s)))) = (0 : Int)))) = Except.ok true) (g0 : s ≠ 0),
    Tharkun.Adapter.Agree (do pure (RangeSlice.rangeContainsLong (← RangeSlice.rangeNew a b (some s)) x)) (pure (true) : Py _)

theorem iterBuiltinsRangeContainsStepNeg_proven : IterBuiltinsRangeContainsStepNeg := by
  intro a b s x w0 w1 w2 w3 g0

  obtain ⟨r, hr, hstart, hstop, hstep, hl⟩ := (RangeSlice.rangeNewLength_proven a b (some s)).2 (by simp [g0])
  have hw := RangeSlice.rangeNew_wf hr
  have hstep' : r.step = s := by simpa using hstep
  obtain ⟨l, hlmod, hlzero⟩ : ∃ l, LongObj.longMod (LongObj.Long.ofInt (x - a)) (LongObj.Long.ofInt s) = .ok l ∧ l.toInt = 0 := by
    cases hm : LongObj.longMod (LongObj.Long.ofInt (x - a)) (LongObj.Long.ofInt s) with
    | error e =>
      rw [hm] at w3
      have hmap : (LongObj.Long.toInt <$> (Except.error e : Py LongObj.Long)) = Except.error e := rfl
      rw [hmap] at w3
      simp [bind, Except.bind, pure, Except.pure] at w3
    | ok l =>
      refine ⟨l, rfl, ?_⟩
      rw [hm] at w3
      have hmap : (LongObj.Long.toInt <$> (Except.ok l : Py LongObj.Long)) = Except.ok l.toInt := rfl
      rw [hmap] at w3
      simpa [bind, Except.bind, pure, Except.pure] using w3
  have hdvd : s ∣ x - a := modZeroDivides (l := l) hlmod hlzero g0
  have hmod : (x - a) % s = 0 := Int.emod_eq_zero_of_dvd hdvd
  refine Or.inl ⟨true, ?_, rfl⟩
  rw [hr]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [RangeSlice.rangeContainsLong, hstart, hstep', hstop]
  rw [if_neg (by omega : ¬ (0 < s))]
  simp [w1, w2, hmod]

/-- iter-builtins:range-contains-step-pos -/
def IterBuiltinsRangeContainsStepPos : Prop :=
  ∀ (a : Int) (b : Int) (s : Int) (x : Int) (w0 : (s > (0 : Int))) (w1 : (x ≥ a)) (w2 : (x < b)) (w3 : (do pure (decide ((← (LongObj.Long.toInt <$> (LongObj.longMod (LongObj.Long.ofInt (x - a)) (LongObj.Long.ofInt s)))) = (0 : Int)))) = Except.ok true) (g0 : s ≠ 0),
    Tharkun.Adapter.Agree (do pure (RangeSlice.rangeContainsLong (← RangeSlice.rangeNew a b (some s)) x)) (pure (true) : Py _)

theorem iterBuiltinsRangeContainsStepPos_proven : IterBuiltinsRangeContainsStepPos := by
  intro a b s x w0 w1 w2 w3 g0

  obtain ⟨r, hr, hstart, hstop, hstep, hl⟩ := (RangeSlice.rangeNewLength_proven a b (some s)).2 (by simp [g0])
  have hw := RangeSlice.rangeNew_wf hr
  have hstep' : r.step = s := by simpa using hstep
  obtain ⟨l, hlmod, hlzero⟩ : ∃ l, LongObj.longMod (LongObj.Long.ofInt (x - a)) (LongObj.Long.ofInt s) = .ok l ∧ l.toInt = 0 := by
    cases hm : LongObj.longMod (LongObj.Long.ofInt (x - a)) (LongObj.Long.ofInt s) with
    | error e =>
      rw [hm] at w3
      have hmap : (LongObj.Long.toInt <$> (Except.error e : Py LongObj.Long)) = Except.error e := rfl
      rw [hmap] at w3
      simp [bind, Except.bind, pure, Except.pure] at w3
    | ok l =>
      refine ⟨l, rfl, ?_⟩
      rw [hm] at w3
      have hmap : (LongObj.Long.toInt <$> (Except.ok l : Py LongObj.Long)) = Except.ok l.toInt := rfl
      rw [hmap] at w3
      simpa [bind, Except.bind, pure, Except.pure] using w3
  have hdvd : s ∣ x - a := modZeroDivides (l := l) hlmod hlzero g0
  have hmod : (x - a) % s = 0 := Int.emod_eq_zero_of_dvd hdvd
  refine Or.inl ⟨true, ?_, rfl⟩
  rw [hr]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [RangeSlice.rangeContainsLong, hstart, hstep', hstop]
  rw [if_pos w0]
  simp [w1, w2, hmod]

/-- iter-builtins:range-getitem-index -/
def IterBuiltinsRangeGetitemIndex : Prop :=
  ∀ (a : Int) (b : Int) (s : Int) (i : Int) (w0 : (s ≠ (0 : Int))) (w1 : (i ≥ (0 : Int))) (w2 : (do pure (decide (i < (← RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some s)))))) = Except.ok true) (g0 : s ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some s)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.computeRangeItem (← RangeSlice.rangeNew a b (some s)) i) (pure ((a + (i * s))) : Py _)

theorem iterBuiltinsRangeGetitemIndex_proven : IterBuiltinsRangeGetitemIndex := by
  intro a b s i w0 w1 w2 g0 g1
  have hr : RangeSlice.rangeNew a b (some s) = .ok (RangeSlice.makeRangeObject a b s) := by
    simp [RangeSlice.rangeNew, RangeSlice.validateStep, w0]
  have hlen : i < (RangeSlice.makeRangeObject a b s).length := by
    rw [hr] at w2
    simp only [RangeSlice.rangeLength] at w2
    by_cases h : (RangeSlice.makeRangeObject a b s).length ≤ ssizeMax
    · simp [h] at w2
      exact w2
    · simp [h] at w2
  have hlen' : ¬ (RangeSlice.computeRangeLength a b s ≤ i) := by
    change i < RangeSlice.computeRangeLength a b s at hlen
    omega
  refine Or.inl ⟨a + i * s, ?_, rfl⟩
  rw [hr]
  change RangeSlice.computeRangeItem (RangeSlice.makeRangeObject a b s) i = Except.ok (a + i * s)
  simp [RangeSlice.computeRangeItem, RangeSlice.computeItem, RangeSlice.makeRangeObject,
    show ¬ (i < 0) by omega, hlen']
  by_cases hs : s = 1
  · simp [hs, Int.mul_one]
  · simp [hs]

/-- iter-builtins:range-getitem-last -/
def IterBuiltinsRangeGetitemLast : Prop :=
  ∀ (a : Int) (b : Int) (s : Int) (w0 : (s ≠ (0 : Int))) (w1 : (do pure (decide ((← RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some s))) > (0 : Int)))) = Except.ok true) (g0 : s ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some s)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.computeRangeItem (← RangeSlice.rangeNew a b (some s)) (-1 : Int)) (do pure ((a + (((← RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some s))) - (1 : Int)) * s))))

theorem iterBuiltinsRangeGetitemLast_proven : IterBuiltinsRangeGetitemLast := by
  intro a b s w0 w1 g0 g1
  have hrn : RangeSlice.rangeNew a b (some s) = .ok (RangeSlice.makeRangeObject a b s) := by
    simp [RangeSlice.rangeNew, RangeSlice.validateStep, g0]
  rw [hrn] at w1
  simp at w1
  cases hl : RangeSlice.rangeLength (RangeSlice.makeRangeObject a b s) with
  | error e => simp [hl] at w1
  | ok L =>
    rw [hl] at w1
    simp at w1
    have hL : 0 < L := w1
    have hlen : (RangeSlice.makeRangeObject a b s).length = L := by
      unfold RangeSlice.rangeLength at hl
      by_cases h : (RangeSlice.makeRangeObject a b s).length ≤ ssizeMax
      · rw [if_pos h] at hl; exact Except.ok.inj hl
      · rw [if_neg h] at hl; cases hl
    have hwf : (RangeSlice.makeRangeObject a b s).WF := RangeSlice.makeRangeObject_wf a b s g0
    have hLen : (RangeSlice.makeRangeObject a b s).Len L := by
      rw [← hlen]; exact hwf.len
    refine Or.inl ⟨a + (L - 1) * s, ?_, ?_⟩
    · simp only [hrn]
      change RangeSlice.computeRangeItem (RangeSlice.makeRangeObject a b s) (-1) = Except.ok (a + (L - 1) * s)
      rw [RangeSlice.getItemSeq_proven (RangeSlice.makeRangeObject a b s) L (-1) hwf hLen]
      simp [show (1 : Int) ≤ L by omega, RangeSlice.makeRangeObject, RangeSlice.Range.elem]
      congr 1
      omega
    · simp only [hrn]
      change (do let x ← RangeSlice.rangeLength (RangeSlice.makeRangeObject a b s); pure (a + (x - 1) * s)) = Except.ok (a + (L - 1) * s)
      rw [hl]
      rfl

/-- iter-builtins:range-getitem-negative-index -/
def IterBuiltinsRangeGetitemNegativeIndex : Prop :=
  ∀ (a : Int) (b : Int) (s : Int) (i : Int) (w0 : (s ≠ (0 : Int))) (w1 : (i < (0 : Int))) (w2 : (do pure (decide (i ≥ (-(← RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some s))))))) = Except.ok true) (g0 : s ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some s)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.computeRangeItem (← RangeSlice.rangeNew a b (some s)) i) (do pure ((a + ((i + (← RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some s)))) * s))))

theorem iterBuiltinsRangeGetitemNegativeIndex_proven : IterBuiltinsRangeGetitemNegativeIndex := by
  intro a b s i w0 w1 w2 g0 g1
  have hnew : RangeSlice.rangeNew a b (some s) = Except.ok (RangeSlice.makeRangeObject a b s) := by
    unfold RangeSlice.rangeNew RangeSlice.validateStep
    simp [w0, bind, Except.bind, pure, Except.pure]
  have hlen : (RangeSlice.makeRangeObject a b s).length ≤ ssizeMax := g1 _ hnew
  have hLw : RangeSlice.rangeLength (RangeSlice.makeRangeObject a b s) =
      Except.ok (RangeSlice.makeRangeObject a b s).length := by
    unfold RangeSlice.rangeLength
    rw [ite_eq_left hlen]
  have hw2' : decide (i ≥ -(RangeSlice.makeRangeObject a b s).length) = true := by
    rw [hnew] at w2
    simp only [bind, Except.bind, hLw, pure, Except.pure] at w2
    exact (Except.ok.injEq _ _ ▸ w2)
  have hge : i ≥ -(RangeSlice.makeRangeObject a b s).length := of_decide_eq_true hw2'
  left
  refine ⟨a + (((RangeSlice.makeRangeObject a b s).length + i) * s), ?_, ?_⟩
  · rw [hnew]
    simp only [bind, Except.bind]
    unfold RangeSlice.computeRangeItem
    simp only [w1, ite_true]
    have hlo : ¬ ((RangeSlice.makeRangeObject a b s).length + i < 0 ∨
        (RangeSlice.makeRangeObject a b s).length + i ≥ (RangeSlice.makeRangeObject a b s).length) := by
      omega
    simp only [hlo, ite_false]
    rw [RangeSlice.computeItem_eq]
    rfl
  · rw [hnew]
    simp only [bind, Except.bind, hLw, pure, Except.pure]
    rw [show i + (RangeSlice.makeRangeObject a b s).length =
      (RangeSlice.makeRangeObject a b s).length + i by omega]

/-- iter-builtins:range-len -/
def IterBuiltinsRangeLen : Prop :=
  ∀ (a : Int) (b : Int) (g0 : ∀ result0, (do RangeSlice.rangeNew a b none) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b none)) (pure ((BuiltinCmp.maximum (b - a) (0 : Int) [])) : Py _)

theorem iterBuiltinsRangeLen_proven : IterBuiltinsRangeLen := by
  intro a b g0
  have hrn : RangeSlice.rangeNew a b none = .ok (RangeSlice.makeRangeObject a b 1) := by
    rfl
  have hlen : (RangeSlice.makeRangeObject a b 1).length = max (b - a) 0 := by
    unfold RangeSlice.makeRangeObject
    rw [RangeSlice.computeRangeLength_eq_slow _ _ _ (by decide)]
    unfold RangeSlice.computeRangeLengthSlow
    by_cases h : a ≥ b
    · simp [h]
      omega
    · simp [h]
      omega
  have hle : (RangeSlice.makeRangeObject a b 1).length ≤ ssizeMax := g0 _ hrn
  have hleft : (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b none)) =
      .ok (max (b - a) 0) := by
    rw [hrn]
    simp only [bind, Except.bind]
    rw [RangeSlice.rangeLength, ite_eq_left hle, hlen]
  have hright : (pure ((BuiltinCmp.maximum (b - a) (0 : Int) [])) : Py _) =
      .ok (max (b - a) 0) := by
    rw [BuiltinCmp.extrema_proven.1]
    rfl
  exact Or.inl ⟨_, hleft, hright⟩

/-- iter-builtins:series-sum -/
def IterBuiltinsSeriesSum : Prop :=
  ∀ (v : Int) (n : Int) (g0 : ssizeMin ≤ n ∧ n ≤ ssizeMax ∧ ((max 0 n + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do Tharkun.Adapter.intSum (← TypedSort.materialize (← TypedSort.repeatStream v n))) (pure ((v * (BuiltinCmp.maximum n (0 : Int) []))) : Py _)

theorem iterBuiltinsSeriesSum_proven : IterBuiltinsSeriesSum := by
  intro v n h
  obtain ⟨hlo, hhi, hfit⟩ := h
  have hn : Itertools.InSsize n := ⟨hlo, hhi⟩
  let xs : List Int := List.replicate n.toNat v
  have hrep : TypedSort.repeatStream v n = .ok (max 0 n, xs) := by
    rw [TypedSort.repeatValues_proven]
    rw [ite_eq_left hn]
  have hlen : (xs.length : Int) ≤ ssizeMax := by
    simp only [xs, List.length_replicate]
    have h := Int.toNat_eq_max n
    omega
  have hp : max 0 n = (xs.length : Int) := by
    simp only [xs, List.length_replicate]
    have h := Int.toNat_eq_max n
    omega
  have hmat : TypedSort.materialize (max 0 n, xs) = .ok xs := by
    have hspec := TypedSort.listValues_proven Int xs hlen
    rw [hp, hspec, TypedSort.expected]
    rw [ite_eq_left ?_]
    · rfl
    · have h : (xs.length : Int) = max 0 n := hp.symm
      rw [h]
      exact hfit
  have hlhs : (do Tharkun.Adapter.intSum (← TypedSort.materialize (← TypedSort.repeatStream v n)))
      = .ok xs.sum := by
    rw [hrep]
    simp only [Bind.bind, Except.bind]
    rw [hmat]
    simp [Tharkun.Adapter.intSum_eq]
  have hrhs : (pure ((v * (BuiltinCmp.maximum n (0 : Int) []))) : Py Int) = .ok xs.sum := by
    rw [BuiltinCmp.extrema_proven.1 n 0]
    rw [show xs.sum = (n.toNat : Int) * v by simp only [xs, List.sum_replicate_int]]
    simp only [pure, Except.pure]
    rw [Int.toNat_eq_max, Int.max_comm, Int.mul_comm]
  exact Or.inl ⟨xs.sum, hlhs, hrhs⟩

/-- list:list-copy-length -/
def ListListCopyLength : Prop :=
  ∀ {α : Type} (xs : List α) (h_xs0 : (xs.length : Int) < ssizeMax),
    (BytesObj.Seq.listLength ((BytesObj.Seq.listSliceLH xs 0 xs.length).items)) = (BytesObj.Seq.listLength xs)

theorem listListCopyLength_proven : ListListCopyLength := by
  intro α xs h_xs0
  simp only [BytesObj.Seq.listLength]
  rw [BytesObj.Seq.listSliceLH_all]

/-- list:list-getitem-slice-length -/
def ListListGetitemSliceLength : Prop :=
  ∀ {α : Type} (xs : List α) (a : Int) (b : Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (a ≥ (0 : Int))) (w1 : (b ≥ (0 : Int))) (w2 : (a ≤ b)) (w3 : (b ≤ (BytesObj.Seq.listLength xs))),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← (BytesObj.Seq.LObj.items <$> BytesObj.Seq.listGetSlice xs ⟨some (a, b).1, some (a, b).2, none⟩))))) (pure ((b - a)) : Py _)

theorem listListGetitemSliceLength_proven : ListListGetitemSliceLength := by
  intro α xs a b h_xs0 w0 w1 w2 w3
  left
  refine ⟨b - a, ?_, rfl⟩
  unfold BytesObj.Seq.listLength at w3
  have hbmax : b ≤ ssizeMax := by omega
  have hssmin : ssizeMin < 0 := by decide
  have hca : RangeSlice.clampSsize a = a := by
    unfold RangeSlice.clampSsize
    have h1 : ¬ a < ssizeMin := by omega
    have h2 : ¬ ssizeMax < a := by omega
    simp [h1, h2]
  have hcb : RangeSlice.clampSsize b = b := by
    unfold RangeSlice.clampSsize
    have h1 : ¬ b < ssizeMin := by omega
    have h2 : ¬ ssizeMax < b := by omega
    simp [h1, h2]
  have hAdjA : RangeSlice.adjustOne a (xs.length : Int) 1 = a := by
    unfold RangeSlice.adjustOne
    split
    · omega
    · split
      · rename_i h
        have : a = (xs.length : Int) := by omega
        omega
      · rfl
  have hAdjB : RangeSlice.adjustOne b (xs.length : Int) 1 = b := by
    unfold RangeSlice.adjustOne
    split
    · omega
    · split
      · rename_i h
        have : b = (xs.length : Int) := by omega
        omega
      · rfl
  have hadj : RangeSlice.adjustIndices (xs.length : Int) a b 1 = (a, b, b - a) := by
    unfold RangeSlice.adjustIndices
    simp only [hAdjA, hAdjB, show ¬ (1 : Int) < 0 by omega, if_false, Int.tdiv_one]
    clear hAdjA hAdjB
    split <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega
  have hu : RangeSlice.sliceUnpack (⟨some a, some b, none⟩ : RangeSlice.Slice) = .ok (a, b, 1) := by
    simp [RangeSlice.sliceUnpack, hca, hcb]
  have hslice : BytesObj.Seq.listGetSlice xs (⟨some a, some b, none⟩ : RangeSlice.Slice)
      = .ok (if b - a ≤ 0 then BytesObj.Seq.LObj.empty else BytesObj.Seq.listSliceLH xs a b) := by
    unfold BytesObj.Seq.listGetSlice BytesObj.Seq.listSliceWrap
    simp only [hu, bind, Except.bind, hadj]
    by_cases h : b - a ≤ 0
    · simp [h]
    · simp [h]
  rw [hslice]
  by_cases h : b - a ≤ 0
  · rw [if_pos h]
    have hz : b - a = 0 := by omega
    change Except.ok (((BytesObj.Seq.LObj.empty : BytesObj.Seq.LObj α).items.length : Int)) = Except.ok (b - a)
    simp [BytesObj.Seq.LObj.empty, hz]
  · rw [if_neg h]
    have hpos : 0 < b - a := by omega
    have hlen : (((xs.drop a.toNat).take (b - a).toNat).length : Int) = b - a := by
      rw [List.length_take, List.length_drop]
      have haN : ((a.toNat : Nat) : Int) = a := Int.toNat_of_nonneg w0
      have hdN : (((b - a).toNat : Nat) : Int) = b - a := Int.toNat_of_nonneg (by omega)
      have hmin : (b - a).toNat ≤ xs.length - a.toNat := by omega
      rw [Nat.min_eq_left hmin]
      exact hdN
    change Except.ok (((BytesObj.Seq.listSliceLH xs a b).items.length : Int)) = Except.ok (b - a)
    simp only [BytesObj.Seq.listSliceLH, if_neg h, BytesObj.Seq.prealloc_items,
      BytesObj.Seq.listLength]
    exact congrArg Except.ok hlen

/-- seqs:range-len-empty-neg -/
def SeqsRangeLenEmptyNeg : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (w0 : (c < (0 : Int))) (w1 : (a ≤ b)) (g0 : c ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some c)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some c))) (pure ((0 : Int)) : Py _)

theorem seqsRangeLenEmptyNeg_proven : SeqsRangeLenEmptyNeg := by
  intro a b c w0 w1 g0 g1
  have hslow : RangeSlice.computeRangeLengthSlow a b c = 0 := by
    unfold RangeSlice.computeRangeLengthSlow
    rw [RangeSlice.ite_f (show ¬ (0 : Int) < c by omega), RangeSlice.ite_t (show b ≥ a by omega)]
  have hlen : RangeSlice.computeRangeLength a b c = 0 := by
    rw [RangeSlice.computeRangeLength_eq_slow _ _ _ g0, hslow]
  have hnew : RangeSlice.rangeNew a b (some c) = .ok (RangeSlice.makeRangeObject a b c) := by
    unfold RangeSlice.rangeNew RangeSlice.validateStep
    simp [g0, bind, Except.bind, pure, Except.pure]
  refine Or.inl ⟨0, ?_, rfl⟩
  show (RangeSlice.rangeNew a b (some c) >>= fun r => RangeSlice.rangeLength r) = .ok 0
  rw [hnew]
  simp [RangeSlice.rangeLength, RangeSlice.makeRangeObject, hlen, ssizeMax]

/-- seqs:range-len-empty-pos -/
def SeqsRangeLenEmptyPos : Prop :=
  ∀ (a : Int) (b : Int) (c : Int) (w0 : (c > (0 : Int))) (w1 : (b ≤ a)) (g0 : c ≠ 0) (g1 : ∀ result0, (do RangeSlice.rangeNew a b (some c)) = Except.ok result0 → result0.length ≤ ssizeMax),
    Tharkun.Adapter.Agree (do RangeSlice.rangeLength (← RangeSlice.rangeNew a b (some c))) (pure ((0 : Int)) : Py _)

theorem seqsRangeLenEmptyPos_proven : SeqsRangeLenEmptyPos := by
  intro a b c w0 w1 g0 g1
  obtain ⟨r, hr, hs, ht, hst, hl⟩ := (RangeSlice.rangeNewLength_proven a b (some c)).2 (by simp [g0])
  have hst' : r.step = c := by simpa using hst
  have hz : RangeSlice.IsLen a b c 0 := by
    refine ⟨Int.le_refl 0, fun k hk => ?_⟩
    have hm : 0 ≤ k * c := Int.mul_nonneg hk (Int.le_of_lt w0)
    simp only [RangeSlice.InSeq, w0, ite_true]
    omega
  have hlen : r.length = 0 := by
    rw [RangeSlice.Range.Len, hs, ht, hst'] at hl
    exact RangeSlice.isLen_unique hl hz
  left
  refine ⟨0, ?_, rfl⟩
  simp only [hr, bind, Except.bind]
  rw [RangeSlice.rangeLength, ite_eq_left (by rw [hlen]; simp [PyLean.ssizeMax])]
  simp [hlen]

end PyLean.Tharkun
