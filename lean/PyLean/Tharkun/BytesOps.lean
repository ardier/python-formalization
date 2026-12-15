import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- bytes-ops:capitalize-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsCapitalizeIdempotent : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    BytesObj.Bytes.bytesCapitalize (BytesObj.Bytes.bytesCapitalize b) = BytesObj.Bytes.bytesCapitalize b

theorem bytesOpsCapitalizeIdempotent_proven : BytesOpsCapitalizeIdempotent := by
  intro b h_b0 h_b1
  cases b with
  | nil => rfl
  | cons c cs => simp only [BytesObj.Bytes.bytesCapitalize, BytesObj.Bytes.upper_upper,
      (BytesObj.Bytes.caseIdempotent_proven cs).1]

/-- bytes-ops:concat-assoc. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsConcatAssoc : Prop :=
  ∀ (b : Seq) (c : Seq) (d : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_c0 : ∀ _cp ∈ c, _cp < 256) (h_c1 : (c.length : Int) < ssizeMax) (h_d0 : ∀ _cp ∈ d, _cp < 256) (h_d1 : (d.length : Int) < ssizeMax) (g0 : ResultSize.bytesCheck b.length c.length = .ok ()) (g1 : ResultSize.bytesCheck c.length d.length = .ok ()) (g2 : ∀ result0, (do PyLean.BytesObj.Bytes.bytesConcat (.bytes b) (.bytes c)) = Except.ok result0 → ResultSize.bytesCheck result0.length d.length = .ok ()) (g3 : ∀ result1, (do PyLean.BytesObj.Bytes.bytesConcat (.bytes c) (.bytes d)) = Except.ok result1 → ResultSize.bytesCheck b.length result1.length = .ok ()),
    Tharkun.Adapter.Agree (do PyLean.BytesObj.Bytes.bytesConcat (.bytes (← PyLean.BytesObj.Bytes.bytesConcat (.bytes b) (.bytes c))) (.bytes d)) (do PyLean.BytesObj.Bytes.bytesConcat (.bytes b) (.bytes (← PyLean.BytesObj.Bytes.bytesConcat (.bytes c) (.bytes d))))

theorem bytesOpsConcatAssoc_proven : BytesOpsConcatAssoc := by
  intro b c d h_b0 h_b1 h_c0 h_c1 h_d0 h_d1 g0 g1 g2 g3
  have h := ResultSize.bytes_ok b c g0
  have j := ResultSize.bytes_ok c d g1
  have hl := ResultSize.bytes_ok (b ++ c) d (g2 _ h)
  have hr := ResultSize.bytes_ok b (c ++ d) (g3 _ j)
  left; exact ⟨_, by simp only [h, bind, Except.bind]; exact hl, by simp [j, hr, bind, Except.bind]⟩

/-- bytes-ops:concat-empty-left. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsConcatEmptyLeft : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (g0 : ResultSize.bytesCheck ([] : Seq).length b.length = .ok ()),
    Tharkun.Adapter.Agree (do PyLean.BytesObj.Bytes.bytesConcat (.bytes ([] : Seq)) (.bytes b)) (pure (b) : Py _)

theorem bytesOpsConcatEmptyLeft_proven : BytesOpsConcatEmptyLeft := by
  intro b h_b0 h_b1 g0
  left; exact ⟨b, by simpa using ResultSize.bytes_ok [] b g0, rfl⟩

/-- bytes-ops:concat-empty-right. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsConcatEmptyRight : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (g0 : ResultSize.bytesCheck b.length ([] : Seq).length = .ok ()),
    Tharkun.Adapter.Agree (do PyLean.BytesObj.Bytes.bytesConcat (.bytes b) (.bytes ([] : Seq))) (pure (b) : Py _)

theorem bytesOpsConcatEmptyRight_proven : BytesOpsConcatEmptyRight := by
  intro b h_b0 h_b1 g0
  left; exact ⟨b, by simpa using ResultSize.bytes_ok b [] g0, rfl⟩

/-- bytes-ops:concat-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsConcatLength : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax) (g0 : ResultSize.bytesCheck b.length t.length = .ok ()),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.bytes (← PyLean.BytesObj.Bytes.bytesConcat (.bytes b) (.bytes t)))))) (pure (((BuiltinSeq.objectSize (.bytes b)) + (BuiltinSeq.objectSize (.bytes t)))) : Py _)

theorem bytesOpsConcatLength_proven : BytesOpsConcatLength := by
  intro b t h_b0 h_b1 h_t0 h_t1 g0
  left
  refine ⟨(b.length : Int) + t.length, ?_, rfl⟩
  simp [ResultSize.bytes_ok b t g0, BuiltinSeq.objectSize, bind, Except.bind, pure, Except.pure]

/-- bytes-ops:encode-decode-roundtrip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsEncodeDecodeRoundtrip : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (g0 : ∀ _cp ∈ s, UnicodeObj.isSurrogate _cp = false),
    Tharkun.Adapter.Agree (do UnicodeObj.utf8Decode (← UnicodeObj.utf8Encode s .strict) .strict) (pure (s) : Py _)

theorem bytesOpsEncodeDecodeRoundtrip_proven : BytesOpsEncodeDecodeRoundtrip := by
  intro s h_s0 h_s1 g0
  have h := UnicodeObj.utf8RoundTrip_proven s (fun c hc => ⟨h_s0 c hc, g0 c hc⟩)
  left; exact ⟨s, by simp [h.1, h.2, bind, Except.bind], rfl⟩

/-- bytes-ops:endswith-concat. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsEndswithConcat : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax) (g0 : ResultSize.bytesCheck b.length t.length = .ok ()),
    Tharkun.Adapter.Agree (do pure (bytesEndswith (← PyLean.BytesObj.Bytes.bytesConcat (.bytes b) (.bytes t)) (.one t) none none)) (pure (true) : Py _)

theorem bytesOpsEndswithConcat_proven : BytesOpsEndswithConcat := by
  intro b t h_b0 h_b1 h_t0 h_t1 g0
  have h := ResultSize.bytes_ok b t g0
  have fit : ((b ++ t).length : Int) ≤ ssizeMax := by
    unfold ResultSize.bytesCheck at g0
    split at g0
    · cases g0
    clear g0 h; simp; omega
  left; refine ⟨true, ?_, rfl⟩
  simp only [h, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rw [← (tailmatchStrBytes_proven _ _ none none).2]
  simp only [strEndswith, affixMatch, strTailmatch, adjust_default _ fit]
  simp [matchAt,
    List.isPrefixOf_iff_prefix]

/-- bytes-ops:endswith-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsEndswithEmpty : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesEndswith b (.one ([] : Seq)) none none = true

theorem bytesOpsEndswithEmpty_proven : BytesOpsEndswithEmpty := by
  intro b h_b0 h_b1
  simp [bytesEndswith, affixMatch, bytesTailmatch, argStart, argEnd, adjustIndices, matchAt, show ssizeMax > (b.length : Int) from h_b1]
  split <;> omega

/-- bytes-ops:eq-symm. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsEqSymm : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax),
    BytesObj.Bytes.bytesRichcompare b t .eq = BytesObj.Bytes.bytesRichcompare t b .eq

theorem bytesOpsEqSymm_proven : BytesOpsEqSymm := by
  intro b t h_b0 h_b1 h_t0 h_t1
  rw [(BytesObj.Bytes.richcompareTwins_proven b t .eq).2.1, (BytesObj.Bytes.richcompareTwins_proven t b .eq).2.1]
  simp [eq_comm]

/-- bytes-ops:find-bound. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsFindBound : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax) (w0 : (do pure (decide ((← bytesFind b (.buf t) none none true) ≥ (0 : Int)))) = Except.ok true),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do bytesFind b (.buf t) none none true) (pure (((BuiltinSeq.objectSize (.bytes b)) - (BuiltinSeq.objectSize (.bytes t)))) : Py _)

theorem bytesOpsFindBound_proven : BytesOpsFindBound := by
  intro b t h_b0 h_b1 h_t0 h_t1 w0
  have hf := (findStrBytes_proven b t none none true h_b0 h_t0).1
  rw [hf] at w0 ⊢
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, decide_eq_true_eq] at w0
  left; refine ⟨_, (b.length : Int) - t.length, rfl, rfl, ?_⟩
  rcases (findExtreme_proven b t none none).1 with ⟨h, _⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · omega
  · have := adjust_snd_le (argStart none) (argEnd none) b.length (by omega)
    omega

/-- bytes-ops:find-missing. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsFindMissing : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.bytes t)) > (BuiltinSeq.objectSize (.bytes b)))),
    Tharkun.Adapter.Agree (do bytesFind b (.buf t) none none true) (pure ((-1 : Int)) : Py _)

theorem bytesOpsFindMissing_proven : BytesOpsFindMissing := by
  intro b t h_b0 h_b1 h_t0 h_t1 w0
  have hf := (findStrBytes_proven b t none none true h_b0 h_t0).1
  left; refine ⟨-1, ?_, rfl⟩
  rw [hf, Except.ok.injEq]
  simp only [BuiltinSeq.objectSize] at w0
  rcases (findExtreme_proven b t none none).1 with ⟨h, _⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · exact h
  · have := adjust_snd_le (argStart none) (argEnd none) b.length (by omega)
    omega

/-- bytes-ops:ge-flip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsGeFlip : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax),
    BytesObj.Bytes.bytesRichcompare b t .ge = BytesObj.Bytes.bytesRichcompare t b .le

theorem bytesOpsGeFlip_proven : BytesOpsGeFlip := by
  intro b t h_b0 h_b1 h_t0 h_t1
  exact (BytesObj.Bytes.richcompareSwap_proven t b).2.symm

/-- bytes-ops:gt-flip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsGtFlip : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax),
    PyLean.BytesObj.Bytes.bytesRichcompare b t .gt = PyLean.BytesObj.Bytes.bytesRichcompare t b .lt

theorem bytesOpsGtFlip_proven : BytesOpsGtFlip := by
  intro b t h_b0 h_b1 h_t0 h_t1
  exact (BytesObj.Bytes.richcompareSwap_proven t b).1.symm

/-- bytes-ops:hex-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsHexLength : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (g0 : (b.length : Int) < Int.tdiv ssizeMax 2 ∧ UnicodeObj.pyUnicodeNew (2 * b.length) 127 = .ok ()),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← PyLean.BytesObj.Bytes.bytesHex b none 1))))) (pure (((2 : Int) * (BuiltinSeq.objectSize (.bytes b)))) : Py _)

theorem bytesOpsHexLength_proven : BytesOpsHexLength := by
  intro b h_b0 h_b1 g0
  have h1 : ¬ ((1 : Int) < ssizeMin ∨ (1 : Int) > ssizeMax) := by decide
  left; refine ⟨2 * (b.length : Int), ?_, rfl⟩
  simp only [BytesObj.Bytes.bytesHex, h1, ite_false, BytesObj.Bytes.strhex_plain b 1 g0.1,
    BytesObj.Bytes.hexflat_length, BuiltinSeq.objectSize, bind, Except.bind, pure, Except.pure]
  simp [Int.mul_comm]

/-- bytes-ops:hex-roundtrip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsHexRoundtrip : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (g0 : (b.length : Int) < Int.tdiv ssizeMax 2 ∧ UnicodeObj.pyUnicodeNew (2 * b.length) 127 = .ok ()),
    Tharkun.Adapter.Agree (do PyLean.BytesObj.Bytes.bytesFromHex (.str (← PyLean.BytesObj.Bytes.bytesHex b none 1))) (pure (b) : Py _)

theorem bytesOpsHexRoundtrip_proven : BytesOpsHexRoundtrip := by
  intro b h_b0 h_b1 g0
  obtain ⟨text, h1, h2⟩ := PyLean.BytesObj.Bytes.fromHexRoundTrip_proven b h_b0 g0.1
  left; exact ⟨b, by simp [h1, h2, bind, Except.bind], rfl⟩

/-- bytes-ops:le-flip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsLeFlip : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax),
    BytesObj.Bytes.bytesRichcompare b t .le = BytesObj.Bytes.bytesRichcompare t b .ge

theorem bytesOpsLeFlip_proven : BytesOpsLeFlip := by
  intro b t h_b0 h_b1 h_t0 h_t1
  exact (BytesObj.Bytes.richcompareSwap_proven b t).2

/-- bytes-ops:lower-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsLowerIdempotent : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    PyLean.BytesObj.Bytes.bytesLower (PyLean.BytesObj.Bytes.bytesLower b) = PyLean.BytesObj.Bytes.bytesLower b

theorem bytesOpsLowerIdempotent_proven : BytesOpsLowerIdempotent := by
  intro b h_b0 h_b1
  simp [PyLean.BytesObj.Bytes.bytesLower, List.map_map, Function.comp_def, PyLean.BytesObj.Bytes.lower_lower]

/-- bytes-ops:lower-length-preserved. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsLowerLengthPreserved : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.bytes (PyLean.BytesObj.Bytes.bytesLower b))) = (BuiltinSeq.objectSize (.bytes b))

theorem bytesOpsLowerLengthPreserved_proven : BytesOpsLowerLengthPreserved := by
  intro b h_b0 h_b1
  simp only [BuiltinSeq.objectSize, (BytesObj.Bytes.caseMaps_proven b).2.2.2.1]

/-- bytes-ops:lstrip-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsLstripIdempotent : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesStrip (bytesStrip b none .left) none .left = bytesStrip b none .left

theorem bytesOpsLstripIdempotent_proven : BytesOpsLstripIdempotent := by
  intro b h_b0 h_b1
  exact (BytesObj.Bytes.stripLaws_proven b none .left).2.2.1

/-- bytes-ops:lt-flip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsLtFlip : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax),
    PyLean.BytesObj.Bytes.bytesRichcompare b t .lt = PyLean.BytesObj.Bytes.bytesRichcompare t b .gt

theorem bytesOpsLtFlip_proven : BytesOpsLtFlip := by
  intro b t h_b0 h_b1 h_t0 h_t1
  exact (BytesObj.Bytes.richcompareSwap_proven b t).1

/-- bytes-ops:mult-one. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsMultOne : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do BytesObj.Bytes.bytesMul b (1 : Int)) (pure (b) : Py _)

theorem bytesOpsMultOne_proven : BytesOpsMultOne := by
  intro b h_b0 h_b1
  left; refine ⟨b, ?_, rfl⟩
  simp only [BytesObj.Bytes.bytesMul, show Sequences.repeatCount 1 = .ok 1 from rfl, bind, Except.bind]
  exact (BytesObj.Bytes.bytesRepeatSpec_proven b 1 (by omega)).2.1 rfl

/-- bytes-ops:mult-zero. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsMultZero : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do BytesObj.Bytes.bytesMul b (0 : Int)) (pure (([] : Seq)) : Py _)

theorem bytesOpsMultZero_proven : BytesOpsMultZero := by
  intro b h_b0 h_b1
  left; refine ⟨[], ?_, rfl⟩
  simp only [BytesObj.Bytes.bytesMul, show Sequences.repeatCount 0 = .ok 0 from rfl, bind, Except.bind]
  by_cases h : b = []
  · subst b; rfl
  exact (BytesObj.Bytes.bytesRepeatSpec_proven b 0 (by omega)).1 (by decide) h

/-- bytes-ops:ne-symm. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsNeSymm : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax),
    BytesObj.Bytes.bytesRichcompare b t .ne = BytesObj.Bytes.bytesRichcompare t b .ne

theorem bytesOpsNeSymm_proven : BytesOpsNeSymm := by
  intro b t h_b0 h_b1 h_t0 h_t1
  rw [(BytesObj.Bytes.richcompareTwins_proven b t .eq).2.2, (BytesObj.Bytes.richcompareTwins_proven t b .eq).2.2]
  simp [eq_comm]

/-- bytes-ops:not-eq. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsNotEq : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax),
    (!(BytesObj.Bytes.bytesRichcompare b t .eq)) = BytesObj.Bytes.bytesRichcompare b t .ne

theorem bytesOpsNotEq_proven : BytesOpsNotEq := by
  intro b t h_b0 h_b1 h_t0 h_t1
  rw [(BytesObj.Bytes.richcompareTwins_proven b t .eq).2.1, (BytesObj.Bytes.richcompareTwins_proven b t .eq).2.2]

/-- bytes-ops:removeprefix-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsRemoveprefixEmpty : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesRemoveprefix b ([] : Seq) = b

theorem bytesOpsRemoveprefixEmpty_proven : BytesOpsRemoveprefixEmpty := by
  intro b h_b0 h_b1
  simp [bytesRemoveprefix]

/-- bytes-ops:removeprefix-self. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsRemoveprefixSelf : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesRemoveprefix b b = ([] : Seq)

theorem bytesOpsRemoveprefixSelf_proven : BytesOpsRemoveprefixSelf := by
  intro b h_b0 h_b1
  cases b with
  | nil => simp [bytesRemoveprefix]
  | cons a t => simp [bytesRemoveprefix, List.isPrefixOf_iff_prefix]

/-- bytes-ops:removesuffix-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsRemovesuffixEmpty : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesRemovesuffix b ([] : Seq) = b

theorem bytesOpsRemovesuffixEmpty_proven : BytesOpsRemovesuffixEmpty := by
  intro b h_b0 h_b1
  simp [bytesRemovesuffix]

/-- bytes-ops:removesuffix-self. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsRemovesuffixSelf : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesRemovesuffix b b = ([] : Seq)

theorem bytesOpsRemovesuffixSelf_proven : BytesOpsRemovesuffixSelf := by
  intro b h_b0 h_b1
  cases b <;> simp [bytesRemovesuffix, List.isPrefixOf_iff_prefix]

/-- bytes-ops:repeat-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsRepeatLength : Prop :=
  ∀ (b : Seq) (n : Int) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (g0 : Sequences.repeatCount n = .ok n ∧ (1 < n → (b.length : Int) ≤ Int.tdiv ssizeMax n ∧ BytesObj.Bytes.mallocFails (33 + (b.length : Int) * n) = false)),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.bytes (← BytesObj.Bytes.bytesMul b n))))) (pure (((BuiltinSeq.objectSize (.bytes b)) * (BuiltinCmp.maximum n (0 : Int) []))) : Py _)

theorem bytesOpsRepeatLength_proven : BytesOpsRepeatLength := by
  intro b n h_b0 h_b1 g0
  rw [BuiltinCmp.extrema_proven.1]
  have rep : ∃ r, BytesObj.Bytes.bytesRepeat b n = .ok r ∧ (r.length : Int) = b.length * max n 0 := by
    by_cases empty : b = []
    · subst b
      refine ⟨[], ?_, by simp⟩
      simp [BytesObj.Bytes.bytesRepeat]
      split <;> simp_all [Int.tdiv_nonneg, show 0 ≤ ssizeMax by decide]
    have h := BytesObj.Bytes.bytesRepeatSpec_proven b n (by omega)
    by_cases hn : n ≤ 0
    · exact ⟨[], h.1 hn empty, by simp [Int.max_eq_right hn]⟩
    by_cases one : n = 1
    · exact ⟨b, h.2.1 one, by simp [one, show max (1 : Int) 0 = 1 by decide]⟩
    obtain ⟨hl, hm⟩ := g0.2 (by omega)
    refine ⟨_, h.2.2.2 (by omega) empty hl (by simpa [BytesObj.Bytes.bytesObjectSize] using hm), ?_⟩
    rw [UnicodeObj.flatten_replicate_length, Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.max_eq_left (by omega), Int.mul_comm]
  obtain ⟨r, hr, size⟩ := rep
  left; refine ⟨(r.length : Int), ?_, ?_⟩
  · simp [BytesObj.Bytes.bytesMul, g0.1, hr, BuiltinSeq.objectSize, bind, Except.bind, pure, Except.pure]
  · rw [size]; rfl

/-- bytes-ops:replace-self. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsReplaceSelf : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do bytesReplace b t t (-1)) (pure (b) : Py _)

theorem bytesOpsReplaceSelf_proven : BytesOpsReplaceSelf := by
  intro b t h_b0 h_b1 h_t0 h_t1
  left; refine ⟨b, ?_, rfl⟩
  by_cases h : t = []
  · subst t
    simp [bytesReplace, argSsize, ssizeMax, ssizeMin, bind, Except.bind, pure, Except.pure]
  obtain ⟨ps, _, _, h1, h2, h3⟩ := replaceSplitJoin_proven b t t (-1) h h_b1 (by decide) (by decide)
  simpa [h1, show ¬ ((b.length : Int) > ssizeMax) by omega] using h3

/-- bytes-ops:rstrip-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsRstripIdempotent : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesStrip (bytesStrip b none .right) none .right = bytesStrip b none .right

theorem bytesOpsRstripIdempotent_proven : BytesOpsRstripIdempotent := by
  intro b h_b0 h_b1
  exact (BytesObj.Bytes.stripLaws_proven b none .right).2.2.1

/-- bytes-ops:startswith-concat. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsStartswithConcat : Prop :=
  ∀ (b : Seq) (t : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp < 256) (h_t1 : (t.length : Int) < ssizeMax) (g0 : ResultSize.bytesCheck b.length t.length = .ok ()),
    Tharkun.Adapter.Agree (do pure (bytesStartswith (← PyLean.BytesObj.Bytes.bytesConcat (.bytes b) (.bytes t)) (.one b) none none)) (pure (true) : Py _)

theorem bytesOpsStartswithConcat_proven : BytesOpsStartswithConcat := by
  intro b t h_b0 h_b1 h_t0 h_t1 g0
  have h := ResultSize.bytes_ok b t g0
  have fit : ((b ++ t).length : Int) ≤ ssizeMax := by
    unfold ResultSize.bytesCheck at g0
    split at g0
    · cases g0
    clear g0 h; simp; omega
  left; refine ⟨true, ?_, rfl⟩
  simp only [h, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rw [← (tailmatchStrBytes_proven _ _ none none).1]
  simp only [strStartswith, affixMatch, strTailmatch, adjust_default _ fit]
  simp [matchAt,
    List.isPrefixOf_iff_prefix]
  omega

/-- bytes-ops:startswith-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsStartswithEmpty : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesStartswith b (.one ([] : Seq)) none none = true

theorem bytesOpsStartswithEmpty_proven : BytesOpsStartswithEmpty := by
  intro b h_b0 h_b1
  simp [bytesStartswith, affixMatch, bytesTailmatch, argStart, argEnd, adjustIndices, matchAt]
  omega

/-- bytes-ops:strip-chars-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsStripCharsIdempotent : Prop :=
  ∀ (b : Seq) (c : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_c0 : ∀ _cp ∈ c, _cp < 256) (h_c1 : (c.length : Int) < ssizeMax),
    bytesStrip (bytesStrip b (some c) .both) (some c) .both = bytesStrip b (some c) .both

theorem bytesOpsStripCharsIdempotent_proven : BytesOpsStripCharsIdempotent := by
  intro b c h_b0 h_b1 h_c0 h_c1
  exact (BytesObj.Bytes.stripLaws_proven b (some c) .both).2.2.1

/-- bytes-ops:strip-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsStripIdempotent : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesStrip (bytesStrip b none .both) none .both = bytesStrip b none .both

theorem bytesOpsStripIdempotent_proven : BytesOpsStripIdempotent := by
  intro b h_b0 h_b1
  exact (BytesObj.Bytes.stripLaws_proven b none .both).2.2.1

/-- bytes-ops:strip-length-bound. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsStripLengthBound : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.bytes (bytesStrip b none .both))) ≤ (BuiltinSeq.objectSize (.bytes b))

theorem bytesOpsStripLengthBound_proven : BytesOpsStripLengthBound := by
  intro b h_b0 h_b1
  simp only [BuiltinSeq.objectSize]
  have key : ∀ (l : Seq) (i k : Nat), ((l.drop i).take k).length ≤ l.length := by
    intro l i k
    have := List.length_take_le' k (l.drop i)
    simp only [List.length_drop] at this
    omega
  simp only [bytesStrip, stripWith]
  exact_mod_cast key _ _ _

/-- bytes-ops:strip-split. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsStripSplit : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    bytesStrip b none .both = bytesStrip (bytesStrip b none .left) none .right

theorem bytesOpsStripSplit_proven : BytesOpsStripSplit := by
  intro b h_b0 h_b1
  simp only [bytesStrip, PyLean.BytesObj.Bytes.stripWith_both, PyLean.BytesObj.Bytes.stripWith_left,
    PyLean.BytesObj.Bytes.stripWith_right]

/-- bytes-ops:swapcase-involution. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsSwapcaseInvolution : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    PyLean.BytesObj.Bytes.bytesSwapcase (PyLean.BytesObj.Bytes.bytesSwapcase b) = b

theorem bytesOpsSwapcaseInvolution_proven : BytesOpsSwapcaseInvolution := by
  intro b h_b0 h_b1
  exact (PyLean.BytesObj.Bytes.caseMaps_proven b).1

/-- bytes-ops:title-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsTitleIdempotent : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    BytesObj.Bytes.bytesTitle (BytesObj.Bytes.bytesTitle b) = BytesObj.Bytes.bytesTitle b

theorem bytesOpsTitleIdempotent_proven : BytesOpsTitleIdempotent := by
  intro b h_b0 h_b1
  have h : ∀ (l : Seq) (p : Bool), BytesObj.Bytes.titleMap p (BytesObj.Bytes.titleMap p l) = BytesObj.Bytes.titleMap p l := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons c cs ih =>
      intro p
      cases p <;> simp only [BytesObj.Bytes.titleMap, BytesObj.Bytes.isLowerC, BytesObj.Bytes.isUpperC,
        BytesObj.Bytes.toLowerC, BytesObj.Bytes.toUpperC, decide_eq_true_eq, Bool.not_true, Bool.not_false]
      all_goals
        repeat' first | split | simp only [BytesObj.Bytes.titleMap, BytesObj.Bytes.isLowerC, BytesObj.Bytes.isUpperC,
          BytesObj.Bytes.toLowerC, BytesObj.Bytes.toUpperC, decide_eq_true_eq, ih, Bool.not_true, Bool.not_false]
        all_goals first | rfl | grind
  exact h b false

/-- bytes-ops:upper-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsUpperIdempotent : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    PyLean.BytesObj.Bytes.bytesUpper (PyLean.BytesObj.Bytes.bytesUpper b) = PyLean.BytesObj.Bytes.bytesUpper b

theorem bytesOpsUpperIdempotent_proven : BytesOpsUpperIdempotent := by
  intro b h_b0 h_b1
  exact (BytesObj.Bytes.caseIdempotent_proven b).2

/-- bytes-ops:upper-length-preserved. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def BytesOpsUpperLengthPreserved : Prop :=
  ∀ (b : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.bytes (PyLean.BytesObj.Bytes.bytesUpper b))) = (BuiltinSeq.objectSize (.bytes b))

theorem bytesOpsUpperLengthPreserved_proven : BytesOpsUpperLengthPreserved := by
  intro b h_b0 h_b1
  simp only [BuiltinSeq.objectSize]
  rw [(PyLean.BytesObj.Bytes.caseMaps_proven b).2.2.2.2.1]

end PyLean.Tharkun
