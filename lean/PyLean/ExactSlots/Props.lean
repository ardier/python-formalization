import PyLean.ExactSlots.Model
namespace PyLean.ExactSlots
open LongObj CoreLibs.Operator MathInt

theorem dispatch_eq (op : Op) (a b : Long) : dispatch op a b = slot op a b := by
  cases hs : slot op a b <;> cases op <;>
    simp only [dispatch, numberAdd, numberMul, binaryOp, binaryOp1, args, BinArgs.slotw,
      ↓reduceIte, method, checkBinop, hs] <;> rfl

theorem direct_eq (op : Op) (a b : Int) : direct op a b = binary op a b := by
  rw [binary, dispatch_eq]
  rw [direct, method, checkBinop]
  cases slot op (.ofInt a) (.ofInt b) <;> rfl

theorem zero_divisor (a : Int) :
    longDiv (.ofInt a) (.ofInt 0) = .error (.zeroDivisionError "division by zero") ∧
    longMod (.ofInt a) (.ofInt 0) = .error (.zeroDivisionError "division by zero") := by
  have hz : (Long.ofInt 0).ds.length = 0 := rfl
  have hn : ¬ ((Long.ofInt a).ds.length = 1 ∧ (Long.ofInt 0).ds.length = 1) := by omega
  constructor
  · rw [longDiv, ite_eq_right hn, lDivmod, ite_eq_right hn, ite_eq_right (by rw [hz]; omega),
      longDivrem, ite_eq_left hz]
  · rw [longMod, lMod, ite_eq_right hn, longRem, ite_eq_left hz]

def Binary : Prop :=
  ∀ a b : Int, (∀ op, direct op a b = binary op a b) ∧
    (Sized a → Sized b →
      binary .add a b = .ok (a + b) ∧ binary .sub a b = .ok (a - b) ∧
      ∀ k, ∃ r, binary (.bit k) a b = .ok r ∧ ∀ i, bitZ r i = k.bool (bitZ a i) (bitZ b i)) ∧
    (digitCount a.natAbs + digitCount b.natAbs + 2 ≤ maxLongDigits → binary .mul a b = .ok (a * b)) ∧
    (DivSized a b → b ≠ 0 →
      (∃ q r, binary .div a b = .ok q ∧ IsFloorDivmod a b q r) ∧
      (∃ q r, binary .mod a b = .ok r ∧ IsFloorDivmod a b q r)) ∧
    (b = 0 → binary .div a b = .error (.zeroDivisionError "division by zero") ∧
             binary .mod a b = .error (.zeroDivisionError "division by zero"))

theorem binary_proven : Binary := by
  intro a b
  refine ⟨fun op => direct_eq op a b, ?_, ?_, ?_, ?_⟩
  · intro ha hb
    refine ⟨?_, ?_, ?_⟩
    · simp [binary, dispatch_eq, slot, longAdd_spec a b ha hb, Functor.map, Except.map, Long.toInt_ofInt]
    · simp [binary, dispatch_eq, slot, longSub_spec a b ha hb, Functor.map, Except.map, Long.toInt_ofInt]
    · intro k
      obtain ⟨r, hr, bits⟩ := bitwiseBits_proven k a b ha hb
      exact ⟨r, by simp [binary, dispatch_eq, slot, hr, Functor.map, Except.map, Long.toInt_ofInt], bits⟩
  · intro h
    simp [binary, dispatch_eq, slot, longMulExact_proven false a b (by simp) h, Functor.map, Except.map, Long.toInt_ofInt]
  · intro h hn
    obtain ⟨_, ⟨q, r, hq, fq⟩, ⟨u, v, hv, fv⟩⟩ := divisionFloor_proven a b h hn
    exact ⟨⟨q, r, by simp [binary, dispatch_eq, slot, hq, Functor.map, Except.map, Long.toInt_ofInt], fq⟩,
      ⟨u, v, by simp [binary, dispatch_eq, slot, hv, Functor.map, Except.map, Long.toInt_ofInt], fv⟩⟩
  · rintro rfl
    simp [binary, dispatch_eq, slot, (zero_divisor a).1, (zero_divisor a).2, Functor.map, Except.map]

def Unary : Prop :=
  ∀ n : Int, truth n = .ok (decide (n ≠ 0)) ∧ logicalNot n = .ok (decide (n = 0)) ∧
    unary .neg n = .ok (-n) ∧ unary .abs n = .ok n.natAbs ∧ index n = .ok n ∧
    (Sized n → unary .inv n = .ok (-n - 1))

theorem unary_proven : Unary := by
  intro n
  simp [truth, logicalNot, truthOp, notOp, CoreLibs.Operator.isTrue, longBool_spec, unary, unaryOp,
    longNeg_spec, longAbs_spec, index, indexC, Functor.map, Except.map, Long.toInt_ofInt]
  intro hn
  simp [longInvert_spec n hn, Long.toInt_ofInt]

def Sequence : Prop :=
  (∀ (α : Type) (xs : List α), (xs.length : Int) ≤ ssizeMax → hint xs = .ok xs.length) ∧
  ∀ s t, ResultSize.strGuard s t = .ok () → concat s t = .ok (s ++ t)

theorem sequence_proven : Sequence := by
  constructor
  · intro α xs _
    show .ok ((BytesObj.Seq.listLength xs).toNat : Int) = (Except.ok _ : Py Int)
    simp [BytesObj.Seq.listLength]
  · intro s t h
    exact ResultSize.str_ok s t h
end PyLean.ExactSlots
