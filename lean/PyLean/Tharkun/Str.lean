import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- str:str-getitem-index-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrStrGetitemIndexLength : Prop :=
  ∀ (s : Seq) (k : Int) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (w0 : (k ≥ (-(BuiltinSeq.objectSize (.str s))))) (w1 : (k < (BuiltinSeq.objectSize (.str s)))),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← UnicodeObj.unicodeSubscript s (.obj (.int k))))))) (pure ((1 : Int)) : Py _)

theorem strStrGetitemIndexLength_proven : StrStrGetitemIndexLength := by
  intro s k h_s0 h_s1 w0 w1
  simp only [BuiltinSeq.objectSize] at w0 w1
  have hi : ¬ (k < ssizeMin ∨ k > ssizeMax) := by unfold ssizeMin ssizeMax at *; omega
  let i := if k < 0 then k + s.length else k
  have h : ¬ (i < 0 ∨ i ≥ s.length) := by unfold i; split <;> omega
  left; refine ⟨1, ?_, rfl⟩
  simp [UnicodeObj.unicodeSubscript, UnicodeObj.Arg.hasIndex, UnicodeObj.asSsizeIndexError, UnicodeObj.numberIndex,
    hi, UnicodeObj.unicodeGetitem, ← show i = (if k < 0 then k + s.length else k) from rfl,
    h, BuiltinSeq.objectSize, bind, Except.bind, pure, Except.pure]

/-- str:str-getitem-slice-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrStrGetitemSliceEmpty : Prop :=
  ∀ (s : Seq) (k : Int) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← UnicodeObj.unicodeBinarySlice s (.int (k, k).1) (.int (k, k).2)))))) (pure ((0 : Int)) : Py _)

theorem strStrGetitemSliceEmpty_proven : StrStrGetitemSliceEmpty := by
  intro s k h_s0 h_s1
  have hs := (UnicodeObj.sliceTwin_proven s (by omega)).2 k k
  left
  refine ⟨_, ?_, rfl⟩
  simp [hs, UnicodeObj.sliceDoc, BuiltinSeq.objectSize, bind, Except.bind, pure, Except.pure]

/-- str:str-getitem-slice-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrStrGetitemSliceLength : Prop :=
  ∀ (s : Seq) (a : Int) (b : Int) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (w0 : (a ≥ (0 : Int))) (w1 : (b ≥ (0 : Int))) (w2 : (a ≤ b)) (w3 : (b ≤ (BuiltinSeq.objectSize (.str s)))),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← UnicodeObj.unicodeBinarySlice s (.int (a, b).1) (.int (a, b).2)))))) (pure ((b - a)) : Py _)

theorem strStrGetitemSliceLength_proven : StrStrGetitemSliceLength := by
  intro s a b h_s0 h_s1 w0 w1 w2 w3
  have hs := (UnicodeObj.sliceTwin_proven s (by omega)).2 a b
  left
  refine ⟨_, ?_, rfl⟩
  simp only [BuiltinSeq.objectSize] at w3
  simp [hs, bind, Except.bind, pure, Except.pure, BuiltinSeq.objectSize, UnicodeObj.sliceDoc, UnicodeObj.clipIndex, show ¬ (a < 0) by omega, show ¬ (b < 0) by omega, Int.min_eq_left w3, Int.min_eq_left (show a ≤ (s.length : Int) by omega)]
  omega

/-- str:str-getitem-slice-length-bound. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrStrGetitemSliceLengthBound : Prop :=
  ∀ (s : Seq) (a : Int) (b : Int) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do pure ((BuiltinSeq.objectSize (.str (← UnicodeObj.unicodeBinarySlice s (.int (a, b).1) (.int (a, b).2)))))) (pure ((BuiltinSeq.objectSize (.str s))) : Py _)

theorem strStrGetitemSliceLengthBound_proven : StrStrGetitemSliceLengthBound := by
  intro s a b h_s0 h_s1
  have hs := (UnicodeObj.sliceTwin_proven s (by omega)).2 a b
  left
  refine ⟨((UnicodeObj.sliceDoc s a b).length : Int), _, ?_, rfl, ?_⟩
  · simp only [hs, bind, Except.bind, pure, Except.pure]
    rfl
  · simp only [BuiltinSeq.objectSize, UnicodeObj.sliceDoc, List.length_take, List.length_drop]
    omega

/-- str:str-lower-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrStrLowerIdempotent : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (g0 : ∀ result0, (do PyLean.UnicodeObj.unicodeLower s) = Except.ok result0 → UnicodeObj.isAscii result0 = true ∨ result0.length ≤ UnicodeObj.caseLengthLimit),
    Tharkun.Adapter.Agree (do PyLean.UnicodeObj.unicodeLower (← PyLean.UnicodeObj.unicodeLower s)) (do PyLean.UnicodeObj.unicodeLower s)

theorem strStrLowerIdempotent_proven : StrStrLowerIdempotent := by
  intro s h_s0 h_s1 g0
  rcases UnicodeObj.lowerStable_proven s h_s0 with ⟨t, _, first, _, _, second⟩ | ⟨_, fail⟩
  · have fit := g0 t first
    rw [ite_eq_left fit] at second
    exact Or.inl ⟨t, by simp only [first, bind, Except.bind, second], first⟩
  · exact Or.inr ⟨_, by decide, by rw [fail]; rfl, fail⟩

/-- str:str-strip-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrStrStripIdempotent : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strStrip (strStrip s none .both) none .both = strStrip s none .both

theorem strStrStripIdempotent_proven : StrStrStripIdempotent := by
  intro s h_s0 h_s1
  exact (BytesObj.Bytes.stripLaws_proven s none .both).2.2.2

/-- str:str-strip-length-bound. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrStrStripLengthBound : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.str (strStrip s none .both))) ≤ (BuiltinSeq.objectSize (.str s))

theorem strStrStripLengthBound_proven : StrStrStripLengthBound := by
  intro s h_s0 h_s1
  simp only [BuiltinSeq.objectSize, (stripPaths_proven _ none .both).1, stripWith]
  apply Int.ofNat_le.mpr
  exact Nat.le_trans (List.length_take_le' _ _) (by simp only [List.length_drop]; omega)

/-- str:str-upper-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrStrUpperIdempotent : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (g0 : ∀ result0, (do UnicodeObj.unicodeUpper s) = Except.ok result0 → UnicodeObj.isAscii result0 = true ∨ result0.length ≤ UnicodeObj.caseLengthLimit),
    Tharkun.Adapter.Agree (do UnicodeObj.unicodeUpper (← UnicodeObj.unicodeUpper s)) (do UnicodeObj.unicodeUpper s)

theorem strStrUpperIdempotent_proven : StrStrUpperIdempotent := by
  intro s h_s0 h_s1 g0
  rcases UnicodeObj.upperStable_proven s h_s0 with ⟨t, _, first, _, _, second⟩ | ⟨_, fail⟩
  · have fit := g0 t first
    rw [ite_eq_left fit] at second
    exact Or.inl ⟨t, by simp only [first, bind, Except.bind, second], first⟩
  · exact Or.inr ⟨_, by decide, by rw [fail]; rfl, fail⟩

end PyLean.Tharkun
