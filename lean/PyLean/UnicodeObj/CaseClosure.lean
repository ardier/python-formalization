import PyLean.UnicodeObj.TextProps

namespace PyLean.UnicodeObj
open Tables

def unchanged (r : TypeRecord) : Bool :=
  !hasFlag r EXTENDED_CASE_MASK && r.upper == 0 && r.lower == 0

def closedAt (c : Nat) : Bool :=
  (toLowerFull c).all (fun x => toLowerFull x == [x]) &&
  (toUpperFull c).all (fun x => toUpperFull x == [x]) &&
  (toFoldedFull c).all (fun x => toFoldedFull x == [x])

def unchangedBlock (b : Nat) := rangeAll (fun j => unchanged (recInBlock b j)) 7 0

/-- Cache the 128-entry checks by block. The kernel verifies every set bit. -/
def unchangedBit (b : Nat) : Bool :=
  ((1018517988165390369706424521330411137440328300842739559955348064019592803142236789167616000
    >>> b) &&& 1) != 0

def checkBlock (b : Nat) : Bool := !unchangedBit b || unchangedBlock b

def closedHi (hi : Nat) : Bool :=
  decide (0x2200 ≤ hi) || unchangedBit (idx1 hi) ||
    rangeAll (fun j => closedAt (hi * 128 + j)) 7 0

private theorem halves {p : Nat → Bool} {k n : Nat} (l : rangeAll p k n = true)
    (r : rangeAll p k (n + 2 ^ k) = true) : rangeAll p (k + 1) n = true := by
  rw [rangeAll, l, r]; rfl

-- Keep the kernel's conversion cache local to each part of the table.
private theorem block0 : rangeAll checkBlock 7 0 = true := by decide +kernel
private theorem block1 : rangeAll checkBlock 7 128 = true := by decide +kernel
private theorem block2 : rangeAll checkBlock 8 256 = true := by decide +kernel

theorem checkedBlocks : rangeAll checkBlock 9 0 = true := by
  exact halves (halves block0 block1) block2

private theorem high0 : rangeAll closedHi 5 0 = true := by decide +kernel
private theorem high1 : rangeAll closedHi 5 32 = true := by decide +kernel
private theorem high2 : rangeAll closedHi 6 64 = true := by decide +kernel
private theorem high3 : rangeAll closedHi 7 128 = true := by decide +kernel
private theorem high4 : rangeAll closedHi 8 256 = true := by decide +kernel
private theorem high5 : rangeAll closedHi 9 512 = true := by decide +kernel
private theorem high6 : rangeAll closedHi 10 1024 = true := by decide +kernel
private theorem high7 : rangeAll closedHi 11 2048 = true := by decide +kernel
private theorem high8 : rangeAll closedHi 12 4096 = true := by decide +kernel
private theorem high9 : rangeAll closedHi 13 8192 = true := by decide +kernel

theorem caseClosed : rangeAll closedHi 14 0 = true := by
  refine halves ?_ high9
  refine halves ?_ high8
  refine halves ?_ high7
  refine halves ?_ high6
  refine halves ?_ high5
  refine halves ?_ high4
  refine halves ?_ high3
  refine halves ?_ high2
  exact halves high0 high1

theorem closedChar {c : Nat} (h : c ≤ maxUnicode) : closedAt c = true := by
  obtain ⟨hi, hj, eq⟩ := c_parts h
  have v := rangeAll_spec _ _ _ caseClosed (c >>> 7) (Nat.zero_le _) (by
    have : 2^14 = (16384 : Nat) := by decide
    omega)
  simp only [closedHi, Bool.or_eq_true, decide_eq_true_eq] at v
  have small : c &&& 127 < 0 + 2^7 := by simpa
  rcases v with (bad | simple) | checked
  · omega
  · have hb := rangeAll_spec _ _ _ his_ok (c >>> 7) (Nat.zero_le _) (by
      have : 2^15 = (32768 : Nat) := by decide
      omega)
    simp only [hiCheck, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hb
    have lt : idx1 (c >>> 7) < 0 + 2 ^ 9 := by
      have : blockCount = 299 := by decide
      rcases hb with bad | ⟨lt, _⟩ <;> omega
    have b := rangeAll_spec _ _ _ checkedBlocks _ (Nat.zero_le _) lt
    simp only [checkBlock, simple, Bool.not_true, Bool.false_or, unchangedBlock] at b
    have record := rangeAll_spec _ _ _ b _ (Nat.zero_le _) small
    rw [← gettyperecord_eq h] at record
    simp only [unchanged, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at record
    obtain ⟨⟨he, hu⟩, hl⟩ := record
    have u : toUpperFull c = [c] := by simp [toUpperFull_eq, fullOf, he, hu, addUCS4_zero h]
    have l : toLowerFull c = [c] := by simp [toLowerFull_eq, fullOf, he, hl, addUCS4_zero h]
    have f : toFoldedFull c = [c] := by simp [toFoldedFull_eq, foldOf, fullOf, he, hl, addUCS4_zero h]
    simp [closedAt, l, u, f]
  · have r := rangeAll_spec _ _ _ checked _ (Nat.zero_le _) small
    rwa [eq] at r

/-- Every emitted code point is fixed in *any* following context. -/
def Stable (f : List Nat → Nat → List Nat → List Nat) : Prop :=
  ∀ c, c ≤ maxUnicode → ∀ b a, ∀ x ∈ f b c a, ∀ b' a', f b' x a' = [x]

theorem stableLower : Stable lowerUcs4 := by
  intro c hc b a x hx b' a'
  have fix : toLowerFull x = [x] := by
    unfold lowerUcs4 at hx
    split at hx
    · simp only [List.mem_singleton] at hx
      subst x
      unfold handleCapitalSigma
      split <;> decide +kernel
    · have h := closedChar hc
      simp only [closedAt, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      exact h.1.1 x hx
  have ne : x ≠ 0x3A3 := by
    rintro rfl
    exact (by decide +kernel : toLowerFull 0x3A3 ≠ [0x3A3]) fix
  simp [lowerUcs4, ne, fix]

theorem stableUpper : Stable (fun _ c _ => toUpperFull c) := by
  intro c hc b a x hx b' a'
  have h := closedChar hc
  simp only [closedAt, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1.2 x hx

theorem stableFold : Stable (fun _ c _ => toFoldedFull c) := by
  intro c hc b a x hx b' a'
  have h := closedChar hc
  simp only [closedAt, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2 x hx

theorem mapStable {f} (stable : Stable f) (s : Str) (hs : Str.Valid s) :
    let t := (mapLoop f [] s startOut).res
    (mapLoop f [] t startOut).res = t := by
  let fixed := fun x => ∀ b a, f b x a = [x]
  have loop (xs : Str) (hv : Str.Valid xs) (b : Str) (o : CaseOut)
      (ho : ∀ x ∈ o.res, fixed x) : ∀ x ∈ (mapLoop f b xs o).res, fixed x := by
    induction xs generalizing b o with
    | nil => exact ho
    | cons c cs ih =>
      rw [mapLoop]
      apply ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      intro x hx
      rcases List.mem_append.mp hx with prev | new
      · exact ho x prev
      · exact stable c (hv c List.mem_cons_self) b cs x new
  have h := loop s hs [] startOut (by simp [startOut])
  simpa [startOut] using mapLoop_map f id _ h [] startOut
end PyLean.UnicodeObj
