import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-builtins-roundtrip:bin-round-trip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsRoundtripBinRoundTrip : Prop :=
  ∀ (n : Int) (g0 : BytesObj.Bytes.mallocFails (UnicodeObj.asciiStructSize + (Nat.toDigits 2 n.natAbs).length + (if n < 0 then 4 else 3)) = false ∧ LongObj.sizeOf' n ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.intOfStr 4300 (← ((List.map Char.toNat) <$> LongObj.longFormatBinary (.ofInt n) 2 true)) (2 : Int))) (pure (n) : Py _)

theorem contractBuiltinsRoundtripBinRoundTrip_proven : ContractBuiltinsRoundtripBinRoundTrip := by
  intro n g0
  have hd := g0.1
  unfold BytesObj.Bytes.mallocFails UnicodeObj.asciiStructSize at hd
  rw [decide_eq_false_iff_not] at hd
  have h := (LongObj.roundTripRadix_proven 4300 n 2 (by decide) (by omega) g0.2).2.1
  cases hf : LongObj.longFormatBinary (.ofInt n) 2 true with
  | error e => simp [hf, bind, Except.bind] at h
  | ok s =>
    simp [hf, bind, Except.bind] at h
    refine Or.inl ⟨n, ?_, rfl⟩
    simp [Functor.map, Except.map, bind, Except.bind, h, LongObj.Long.toInt_ofInt]

/-- contract-builtins-roundtrip:hex-round-trip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsRoundtripHexRoundTrip : Prop :=
  ∀ (n : Int) (g0 : BytesObj.Bytes.mallocFails (UnicodeObj.asciiStructSize + (Nat.toDigits 16 n.natAbs).length + (if n < 0 then 4 else 3)) = false ∧ LongObj.sizeOf' n ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.intOfStr 4300 (← ((List.map Char.toNat) <$> LongObj.longFormatBinary (.ofInt n) 16 true)) (16 : Int))) (pure (n) : Py _)

theorem contractBuiltinsRoundtripHexRoundTrip_proven : ContractBuiltinsRoundtripHexRoundTrip := by
  intro n g0
  have hd := g0.1
  unfold BytesObj.Bytes.mallocFails UnicodeObj.asciiStructSize at hd
  rw [decide_eq_false_iff_not] at hd
  have h := (LongObj.roundTripRadix_proven 4300 n 16 (by decide) (by omega) g0.2).2.1
  cases hf : LongObj.longFormatBinary (.ofInt n) 16 true with
  | error e => simp [hf, bind, Except.bind] at h
  | ok s =>
    simp [hf, bind, Except.bind] at h
    refine Or.inl ⟨n, ?_, rfl⟩
    simp [Functor.map, Except.map, bind, Except.bind, h, LongObj.Long.toInt_ofInt]

/-- contract-builtins-roundtrip:oct-round-trip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractBuiltinsRoundtripOctRoundTrip : Prop :=
  ∀ (n : Int) (g0 : BytesObj.Bytes.mallocFails (UnicodeObj.asciiStructSize + (Nat.toDigits 8 n.natAbs).length + (if n < 0 then 4 else 3)) = false ∧ LongObj.sizeOf' n ≤ LongObj.maxLongDigits),
    Tharkun.Adapter.Agree (do (LongObj.Long.toInt <$> LongObj.intOfStr 4300 (← ((List.map Char.toNat) <$> LongObj.longFormatBinary (.ofInt n) 8 true)) (8 : Int))) (pure (n) : Py _)

theorem contractBuiltinsRoundtripOctRoundTrip_proven : ContractBuiltinsRoundtripOctRoundTrip := by
  intro n g0
  have hd := g0.1
  unfold BytesObj.Bytes.mallocFails UnicodeObj.asciiStructSize at hd
  rw [decide_eq_false_iff_not] at hd
  have h := (LongObj.roundTripRadix_proven 4300 n 8 (by decide) (by omega) g0.2).2.1
  cases hf : LongObj.longFormatBinary (.ofInt n) 8 true with
  | error e => simp [hf, bind, Except.bind] at h
  | ok s =>
    simp [hf, bind, Except.bind] at h
    refine Or.inl ⟨n, ?_, rfl⟩
    simp [Functor.map, Except.map, bind, Except.bind, h, LongObj.Long.toInt_ofInt]

end PyLean.Tharkun
