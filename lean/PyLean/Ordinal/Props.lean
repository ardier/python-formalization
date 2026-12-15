import PyLean.Ordinal.Model

namespace PyLean.Ordinal
open UnicodeObj LongObj

def Character : Prop :=
  (∀ i : Int, builtinChr (.ok i) =
    if 0 ≤ i ∧ i ≤ 0x10ffff then .ok [i.toNat]
    else .error (.valueError "chr() arg not in range(0x110000)")) ∧
  ∀ e, builtinChr (.error e) = .error e

theorem fromOrdinal_spec (n : Int) :
    fromOrdinal n = if 0 ≤ n ∧ n ≤ 0x10ffff then .ok [n.toNat]
      else .error (.valueError "chr() arg not in range(0x110000)") := by
  have hm : maxUnicode = 0x10ffff := rfl
  unfold fromOrdinal
  split
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega), (unicodeCharSpec_proven n.toNat).1 (by omega)]
    rfl

theorem character_proven : Character := by
  refine ⟨?_, fun _ => rfl⟩
  intro i
  simp only [builtinChr, bind, Except.bind, asLongAndOverflow_spec, fromOrdinal_spec]
  split
  · simp only [ne_eq, not_true_eq_false, ite_false]
    split
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · split
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rfl
  · have h : ¬ (0 ≤ i ∧ i ≤ 0x10ffff) := by omega
    rw [ite_eq_right h]
    split <;> rfl

def ReadCode : Prop :=
  (∀ s : Str, Str.Valid s → builtinOrd (.str s) =
    match s with
    | [c] => .ok c
    | _ => .error (.typeError s!"ord() expected a character, but string of length {s.length} found")) ∧
  (∀ b : List UInt8, builtinOrd (.bytes b) = builtinOrd (.bytearray b) ∧
    builtinOrd (.bytes b) = match b with
    | [c] => .ok c.toNat
    | _ => .error (.typeError s!"ord() expected a character, but string of length {b.length} found")) ∧
  ∀ name, builtinOrd (.other name) =
    .error (.typeError s!"ord() expected string of length 1, but {name} found")

theorem readCode_proven : ReadCode := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · rintro (_ | ⟨c, _ | ⟨d, t⟩⟩) hs
    · rfl
    · have h := hs c List.mem_cons_self
      have hm : maxUnicode = 0x10ffff := rfl
      change Except.ok (fromCInt c).toInt = _
      rw [fromCInt_spec (by omega), Long.toInt_ofInt]
    · rfl
  · intro b
    refine ⟨rfl, ?_⟩
    match b with
    | [] => rfl
    | [c] =>
      have h := c.toNat_lt
      change Except.ok (fromCInt c.toNat).toInt = _
      rw [fromCInt_spec (by omega), Long.toInt_ofInt]
    | _ :: _ :: _ => rfl
end PyLean.Ordinal
