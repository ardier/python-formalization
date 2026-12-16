import PyLean.LongObj.EntriesArith

/-! Exact integer values for catalogue rewrites on normal returns.
Use the digit loops before normalization, without imposing long_alloc's
object-size bound on mathematical inputs. The loop theorems below exclude
every overflow error for every length. Allocation success is a separate question. -/
namespace PyLean.Tharkun.Adapter
open LongObj MathInt

private def sumMag (a b : List Nat) : Nat :=
  let (x, y) := if a.length < b.length then (b, a) else (a, b)
  val ((xAddLoop x y 0).toOption.getD [])

private theorem sumMag_eq {a b : List Nat} (ha : IsDigits a) (hb : IsDigits b) :
    sumMag a b = val a + val b := by
  unfold sumMag
  by_cases h : a.length < b.length
  · obtain ⟨z, hz, _, _, hv⟩ := xAddLoop_spec b a 0 hb ha (by omega) (by omega)
    simp [h, hz, Except.toOption, Option.getD, hv, Nat.add_comm]
  · obtain ⟨z, hz, _, _, hv⟩ := xAddLoop_spec a b 0 ha hb (by omega) (by omega)
    simp [h, hz, Except.toOption, Option.getD, hv]

/-- Recover signed difference from the final borrow, including equal lengths. -/
private def diffMag (a b : List Nat) : Int :=
  let (z, borrow) := xSubLoop a b 0
  (val z : Int) - ↑(2 ^ (30 * a.length) * borrow)

private theorem diffMag_eq {a b : List Nat} (ha : IsDigits a) (hb : IsDigits b)
    (hl : b.length ≤ a.length) : diffMag a b = (val a : Int) - val b := by
  have hv := (xSubLoop_spec a b 0 ha hb hl (by omega)).2.2.2
  simp only [diffMag]
  omega

def intAdd (x y : Int) : Int :=
  let a := digitsOf x.natAbs
  let b := digitsOf y.natAbs
  let m := if decide (x < 0) == decide (y < 0) then (sumMag a b : Int)
           else if a.length < b.length then -diffMag b a else diffMag a b
  if x < 0 then -m else m

theorem intAdd_eq (x y : Int) : intAdd x y = x + y := by
  have hx := digitsOf_digits x.natAbs
  have hy := digitsOf_digits y.natAbs
  unfold intAdd
  dsimp only
  rw [sumMag_eq hx hy]
  by_cases h : (digitsOf x.natAbs).length < (digitsOf y.natAbs).length
  · rw [ite_eq_left h, diffMag_eq hy hx (by omega)]
    simp only [val_digitsOf, beq_iff_eq, decide_eq_decide]
    split <;> split <;> omega
  · rw [ite_eq_right h, diffMag_eq hx hy (by omega)]
    simp only [val_digitsOf, beq_iff_eq, decide_eq_decide]
    split <;> split <;> omega

def intNeg (x : Int) := (longNeg (.ofInt x)).toInt
def intSub (x y : Int) := intAdd x (intNeg y)

theorem intNeg_eq (x : Int) : intNeg x = -x := by
  rw [intNeg, longNeg_spec, Long.toInt_ofInt]

theorem intSub_eq (x y : Int) : intSub x y = x - y := by
  rw [intSub, intAdd_eq, intNeg_eq, Int.sub_eq_add_neg]

def intMul (x y : Int) : Int :=
  let a := digitsOf x.natAbs
  let b := digitsOf y.natAbs
  let r := schoolLoop b a (List.replicate b.length 0 ++ List.replicate a.length 0)
  let z : Long := ⟨false, normalize (r.toOption.getD [])⟩
  (if !sameSign (.ofInt x) (.ofInt y) then z.flip else z).toInt

theorem intMul_eq (x y : Int) : intMul x y = x * y := by
  obtain ⟨r, hr, hd, _, hv⟩ := schoolLoop_spec (digitsOf_digits y.natAbs) _ _
    (digitsOf_digits x.natAbs) (isDigits_replicate_zero (digitsOf y.natAbs).length) (by simp)
  simp only [intMul, hr, Except.toOption, Option.getD, digitsOf_normalize hd,
    hv, val_replicate_zero, val_digitsOf, Nat.zero_add, signed_product, Long.toInt_ofInt]

end PyLean.Tharkun.Adapter

namespace PyLean.Tharkun.Adapter
open LongObj MathInt

/-- v_complement after storage has been obtained. -/
private def twos (v : Int) : List Nat :=
  let ds := digitsOf v.natAbs
  if v < 0 then ((vComplGo ds 1).toOption.getD ([], 0)).1 else ds

private theorem twos_spec (v : Int) :
    IsDigits (twos v) ∧ tcVal (twos v) (decide (v < 0)) = v := by
  have hd := digitsOf_digits v.natAbs
  have hv := val_digitsOf v.natAbs
  by_cases h : v < 0
  · obtain ⟨z, hz, h1, h2, h3⟩ := vCompl_nonzero hd (by rw [hv]; omega)
    simp only [twos, h, ↓reduceIte, hz, Except.toOption, Option.getD, tcVal, decide_true, h2,
      ← cast_two_pow]
    exact ⟨h1, by omega⟩
  · simp only [twos, h, ↓reduceIte, tcVal, decide_false, Bool.false_eq_true, hv]
    exact ⟨hd, by omega⟩

def intBit (op : BitOp) (a b : Int) : Int :=
  let x := twos a
  let y := twos b
  let nx := decide (a < 0)
  let ny := decide (b < 0)
  if y.length ≤ x.length then tcVal (zOf op x y ny) (op.bool nx ny)
  else tcVal (zOf op y x nx) (op.bool ny nx)

theorem intBit_eq (op : BitOp) (a b : Int) (i : Nat) :
    bitZ (intBit op a b) i = op.bool (bitZ a i) (bitZ b i) := by
  obtain ⟨ha, ea⟩ := twos_spec a
  obtain ⟨hb, eb⟩ := twos_spec b
  simp only [intBit]
  split
  · rw [(zOf_spec op ha hb (by assumption) _ _ i).2, ea, eb]
  · rw [(zOf_spec op hb ha (by omega) _ _ i).2, ea, eb, BitOp.comm]

theorem bitZ_ext {a b : Int} (h : ∀ i, bitZ a i = bitZ b i) : a = b := by
  let k := 30 * (twos a).length + 30 * (twos b).length + 1
  have repr (x : Int) (hx : 30 * (twos x).length < k) :
      ∃ m : Nat, m < 2 ^ k ∧ x = (m : Int) - (if decide (x < 0) = true then 2 ^ k else 0) := by
    obtain ⟨hd, hv⟩ := twos_spec x
    have hu := val_lt hd
    have hp : (2 : Nat) ^ (30 * (twos x).length) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    unfold tcVal at hv
    rw [← cast_two_pow] at hv
    rw [← cast_two_pow]
    by_cases hn : x < 0
    · exact ⟨(x + ↑((2 : Nat) ^ k)).toNat, by simp only [hn, decide_true, ↓reduceIte] at hv ⊢; omega,
        by simp only [hn, decide_true, ↓reduceIte] at hv ⊢; omega⟩
    · exact ⟨x.toNat, by simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at hv; omega,
        by simp [hn]; omega⟩
  obtain ⟨u, hu, eu⟩ := repr a (by unfold k; omega)
  obtain ⟨v, hv, ev⟩ := repr b (by unfold k; omega)
  have he (i : Nat) : bitZ (↑u - (if decide (a < 0) = true then 2 ^ k else 0)) i =
      bitZ (↑v - (if decide (b < 0) = true then 2 ^ k else 0)) i := by
    rw [← eu, ← ev]; exact h i
  have hs := he k
  simp only [bitZ_tc hu, bitZ_tc hv, Nat.lt_irrefl, ↓reduceIte] at hs
  have huv : u = v := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · simpa only [bitZ_tc hu, bitZ_tc hv, hi, ↓reduceIte] using he i
    · have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu hp), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hp)]
  exact eu.trans (by rw [huv, hs]; exact ev.symm)

end PyLean.Tharkun.Adapter

namespace PyLean.Tharkun.Adapter
open LongObj

theorem bitZ_zero (i : Nat) : bitZ 0 i = false := by simp [bitZ]

theorem bitZ_compl (a : Int) (i : Nat) : bitZ (-a - 1) i = !bitZ a i := by
  let d := (2 : Int) ^ i
  have hp : 0 < d := Int.pow_pos (by decide)
  have he : (-a - 1) / d = -(a / d) - 1 := by
    have hr := Int.emod_nonneg a (Int.ne_of_gt hp)
    have hu := Int.emod_lt_of_pos a hp
    have hx : -a - 1 = (d - 1 - a % d) + (-(a / d) - 1) * d := by
      have := Int.emod_add_mul_ediv a d
      rw [Int.sub_mul, Int.neg_mul, Int.one_mul, Int.mul_comm]
      omega
    rw [hx, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hp), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  unfold bitZ
  rw [he]
  change decide ((-(a / d) - 1) % 2 = 1) = !decide ((a / d) % 2 = 1)
  generalize a / d = q
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem bitZ_minus_one (i : Nat) : bitZ (-1) i = true := by
  simpa [bitZ_zero] using bitZ_compl 0 i

theorem intBit_compl (a : Int) : intBit .xor a (-1) = -a - 1 := by
  apply bitZ_ext
  intro i
  simp [intBit_eq, bitZ_minus_one, bitZ_compl, BitOp.bool]

end PyLean.Tharkun.Adapter
