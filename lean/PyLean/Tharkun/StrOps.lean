import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- str-ops:casefold-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsCasefoldIdempotent : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (g0 : ∀ result0, (do PyLean.UnicodeObj.unicodeCasefold s) = Except.ok result0 → UnicodeObj.isAscii result0 = true ∨ result0.length ≤ UnicodeObj.caseLengthLimit),
    Tharkun.Adapter.Agree (do PyLean.UnicodeObj.unicodeCasefold (← PyLean.UnicodeObj.unicodeCasefold s)) (do PyLean.UnicodeObj.unicodeCasefold s)

theorem strOpsCasefoldIdempotent_proven : StrOpsCasefoldIdempotent := by
  intro s h_s0 h_s1 g0
  rcases UnicodeObj.foldStable_proven s h_s0 with ⟨t, _, first, _, _, second⟩ | ⟨_, fail⟩
  · have fit := g0 t first
    rw [ite_eq_left fit] at second
    exact Or.inl ⟨t, by simp only [first, bind, Except.bind, second], first⟩
  · exact Or.inr ⟨_, by decide, by rw [fail]; rfl, fail⟩

/-- str-ops:concat-assoc. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsConcatAssoc : Prop :=
  ∀ (s : Seq) (t : Seq) (u : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax) (h_u0 : ∀ _cp ∈ u, _cp ≤ 0x10FFFF) (h_u1 : (u.length : Int) < ssizeMax) (g0 : ResultSize.strGuard s t = .ok ()) (g1 : ResultSize.strGuard t u = .ok ()) (g2 : ∀ result0, (do ResultSize.strConcat s t) = Except.ok result0 → ResultSize.strGuard result0 u = .ok ()) (g3 : ∀ result1, (do ResultSize.strConcat t u) = Except.ok result1 → ResultSize.strGuard s result1 = .ok ()),
    Tharkun.Adapter.Agree (do ResultSize.strConcat (← ResultSize.strConcat s t) u) (do ResultSize.strConcat s (← ResultSize.strConcat t u))

theorem strOpsConcatAssoc_proven : StrOpsConcatAssoc := by
  intro s t u h_s0 h_s1 h_t0 h_t1 h_u0 h_u1 g0 g1 g2 g3
  have h := ResultSize.str_ok s t g0
  have j := ResultSize.str_ok t u g1
  have hl := ResultSize.str_ok (s ++ t) u (g2 _ h)
  have hr := ResultSize.str_ok s (t ++ u) (g3 _ j)
  left; exact ⟨_, by simp only [h, bind, Except.bind]; exact hl, by simp [j, hr, bind, Except.bind]⟩

/-- str-ops:concat-empty-left. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsConcatEmptyLeft : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do ResultSize.strConcat ([] : Seq) s) (pure (s) : Py _)

theorem strOpsConcatEmptyLeft_proven : StrOpsConcatEmptyLeft := by
  intro s h_s0 h_s1
  left; exact ⟨s, by simpa using ResultSize.str_ok [] s (by simp [ResultSize.strGuard, ResultSize.strCheck]), rfl⟩

/-- str-ops:concat-empty-right. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsConcatEmptyRight : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do ResultSize.strConcat s ([] : Seq)) (pure (s) : Py _)

theorem strOpsConcatEmptyRight_proven : StrOpsConcatEmptyRight := by
  intro s h_s0 h_s1
  left; exact ⟨s, by simpa using ResultSize.str_ok s [] (by simp [ResultSize.strGuard, ResultSize.strCheck]), rfl⟩

/-- str-ops:concat-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsConcatLength : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax) (g0 : ResultSize.strGuard s t = .ok ()),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← ResultSize.strConcat s t))))) (pure (((BuiltinSeq.objectSize (.str s)) + (BuiltinSeq.objectSize (.str t)))) : Py _)

theorem strOpsConcatLength_proven : StrOpsConcatLength := by
  intro s t h_s0 h_s1 h_t0 h_t1 g0
  left
  refine ⟨(s.length : Int) + t.length, ?_, rfl⟩
  simp [ResultSize.str_ok s t g0, BuiltinSeq.objectSize, bind, Except.bind, pure, Except.pure]

/-- str-ops:contains-find. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsContainsFind : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    (BuiltinCmp.contains s t) = decide ((strFind s t none none true) ≥ (0 : Int))

theorem strOpsContainsFind_proven : StrOpsContainsFind := by
  intro s t h_s0 h_s1 h_t0 h_t1
  exact (BuiltinCmp.textMembership_proven s t (by omega)).1

/-- str-ops:endswith-concat. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsEndswithConcat : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax) (g0 : ResultSize.strGuard s t = .ok ()),
    Tharkun.Adapter.Agree (do pure (strEndswith (← ResultSize.strConcat s t) (.one t) none none)) (pure (true) : Py _)

theorem strOpsEndswithConcat_proven : StrOpsEndswithConcat := by
  intro s t h_s0 h_s1 h_t0 h_t1 g0
  have h := ResultSize.str_ok s t g0
  have fit : ((s ++ t).length : Int) ≤ ssizeMax := by
    by_cases ha : s = []
    · simp [ha]; omega
    by_cases hb : t = []
    · simp [hb]; omega
    simp only [ResultSize.strGuard, ResultSize.strCheck, List.length_eq_zero_iff, ha, hb, or_self, ite_false] at g0
    split at g0
    · cases g0
    clear g0 h; simp; omega
  left; refine ⟨true, ?_, rfl⟩
  simp only [h, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  simp only [strEndswith, affixMatch, strTailmatch, adjust_default _ fit]
  simp [matchAt,
    List.isPrefixOf_iff_prefix]

/-- str-ops:endswith-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsEndswithEmpty : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strEndswith s (.one ([] : Seq)) none none = true

theorem strOpsEndswithEmpty_proven : StrOpsEndswithEmpty := by
  intro s h_s0 h_s1
  simp [strEndswith, affixMatch, strTailmatch, argStart, argEnd, adjustIndices, matchAt, show ssizeMax > (s.length : Int) from h_s1]

/-- str-ops:eq-symm. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsEqSymm : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    decide (UnicodeObj.unicodeCompare s t = 0) = decide (UnicodeObj.unicodeCompare t s = 0)

theorem strOpsEqSymm_proven : StrOpsEqSymm := by
  intro s t h_s0 h_s1 h_t0 h_t1
  rw [(UnicodeObj.compareOrder_proven t s).1]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- str-ops:find-bound. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsFindBound : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax) (w0 : ((strFind s t none none true) ≥ (0 : Int))),
    strFind s t none none true ≤ ((BuiltinSeq.objectSize (.str s)) - (BuiltinSeq.objectSize (.str t)))

theorem strOpsFindBound_proven : StrOpsFindBound := by
  intro s t h_s0 h_s1 h_t0 h_t1 w0
  simp only [BuiltinSeq.objectSize] at ⊢
  rcases (findExtreme_proven s t none none).1 with ⟨h, _⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · omega
  · have := adjust_snd_le (argStart none) (argEnd none) s.length (by omega)
    omega

/-- str-ops:find-missing. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsFindMissing : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.str t)) > (BuiltinSeq.objectSize (.str s)))),
    strFind s t none none true = (-1 : Int)

theorem strOpsFindMissing_proven : StrOpsFindMissing := by
  intro s t h_s0 h_s1 h_t0 h_t1 w0
  simp only [BuiltinSeq.objectSize] at w0
  rcases (findExtreme_proven s t none none).1 with ⟨h, _⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · exact h
  · have := adjust_snd_le (argStart none) (argEnd none) s.length (by omega)
    omega

/-- str-ops:ge-flip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsGeFlip : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    decide (UnicodeObj.unicodeCompare s t ≥ 0) = decide (UnicodeObj.unicodeCompare t s ≤ 0)

theorem strOpsGeFlip_proven : StrOpsGeFlip := by
  intro s t h_s0 h_s1 h_t0 h_t1
  rw [(UnicodeObj.compareOrder_proven t s).1]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- str-ops:gt-flip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsGtFlip : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    decide (UnicodeObj.unicodeCompare s t > 0) = decide (UnicodeObj.unicodeCompare t s < 0)

theorem strOpsGtFlip_proven : StrOpsGtFlip := by
  intro s t h_s0 h_s1 h_t0 h_t1
  rw [(UnicodeObj.compareOrder_proven t s).1]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- str-ops:join-length-2. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsJoinLength2 : Prop :=
  ∀ (sep : Seq) (xs : List Seq) (h_sep0 : ∀ _cp ∈ sep, _cp ≤ 0x10FFFF) (h_sep1 : (sep.length : Int) < ssizeMax) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF) (w0 : ((BytesObj.Seq.listLength xs) = (2 : Int))) (g0 : (UnicodeObj.joinSize sep.length 0 (xs.map UnicodeObj.JItem.exact) : Int) ≤ ssizeMax),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← BuiltinSeq.builtinJoin sep xs))))) (do pure ((((BuiltinSeq.objectSize (.str (← Sequences.listGetItem xs (0 : Int)))) + (BuiltinSeq.objectSize (.str sep))) + (BuiltinSeq.objectSize (.str (← Sequences.listGetItem xs (1 : Int)))))))

theorem strOpsJoinLength2_proven : StrOpsJoinLength2 := by
  intro sep xs h_sep0 h_sep1 h_xs0 h_xs1 w0 g0
  simp only [BytesObj.Seq.listLength] at w0
  have hj := BuiltinSeq.joinExact_proven sep xs g0
  cases xs with
  | nil => simp at w0
  | cons a t =>
    cases t with
    | nil => simp at w0
    | cons b t =>
      have ht : t = [] := by apply List.length_eq_zero_iff.mp; simp at w0; omega
      subst t
      left; refine ⟨(a.length : Int) + sep.length + b.length, ?_, ?_⟩
      · simp [hj, bind, Except.bind, pure, Except.pure, BuiltinSeq.objectSize, List.intercalate, Int.add_assoc]
      · rfl

/-- str-ops:join-rsplit-roundtrip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsJoinRsplitRoundtrip : Prop :=
  ∀ (s : Seq) (sep : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_sep0 : ∀ _cp ∈ sep, _cp ≤ 0x10FFFF) (h_sep1 : (sep.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.str sep)) > (0 : Int))),
    Tharkun.Adapter.Agree (do BuiltinSeq.builtinJoin sep (← strRSplit s (some sep) (-1))) (pure (s) : Py _)

theorem strOpsJoinRsplitRoundtrip_proven : StrOpsJoinRsplitRoundtrip := by
  intro s sep h_s0 h_s1 h_sep0 h_sep1 w0
  have hp : sep ≠ [] := by intro h; subst h; simp [BuiltinSeq.objectSize] at w0
  have pos := List.length_pos_iff.mpr hp
  have inv : ∀ pre : Seq, ∀ mc, sep.intercalate (rsplitLoop sep mc pre).reverse = pre := by
    intro pre
    induction pre using (measure List.length).wf.induction with
    | _ pre ih =>
      intro mc
      rw [rsplitLoop]
      split
      · split
        · next k hk =>
          have lim := rfindL_le hk
          have lt : (pre.take k).length < pre.length := by simp; omega
          rw [List.reverse_cons, intercalate_append_single _ _ _
            (by simpa using rsplitLoop_ne_nil sep (mc - 1) (pre.take k)), ih _ lt]
          have occ := (rfindL_eq_some.mp hk).1.2
          have cut := List.take_append_drop sep.length (pre.drop k)
          rw [occ] at cut
          rw [List.append_assoc, ← List.drop_drop, cut, List.take_append_drop]
        · simp
      · simp
  have split : ∃ ps, strRSplit s (some sep) (-1) = .ok ps ∧ sep.intercalate ps = s := by
    simp only [strRSplit, argSsize_ok (show ssizeMin ≤ -1 by decide) (by decide), bind,
      Except.bind, pure, Except.pure]
    split
    · exact ⟨[s], rfl, by simp⟩
    rw [stringlibRSplit, ite_eq_right (by omega)]
    split
    · next h =>
      obtain ⟨c, rfl⟩ : ∃ c, sep = [c] := by match sep, h with | [c], _ => exact ⟨c, rfl⟩
      simp only [List.head!, rsplitCharLoop_eq]
      exact ⟨_, rfl, inv _ _⟩
    · exact ⟨_, rfl, inv _ _⟩
  obtain ⟨ps, h, hps⟩ := split
  have hj := BuiltinSeq.joinExact_proven sep ps (by rw [Tharkun.Adapter.joinSize_exact, hps]; omega)
  exact Or.inl ⟨s, by simp [h, hj, hps, bind, Except.bind], rfl⟩

/-- str-ops:join-singleton. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsJoinSingleton : Prop :=
  ∀ (sep : Seq) (xs : List Seq) (h_sep0 : ∀ _cp ∈ sep, _cp ≤ 0x10FFFF) (h_sep1 : (sep.length : Int) < ssizeMax) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF) (w0 : ((BytesObj.Seq.listLength xs) = (1 : Int))),
    Tharkun.Adapter.Agree (do BuiltinSeq.builtinJoin sep xs) (do Sequences.listGetItem xs (0 : Int))

theorem strOpsJoinSingleton_proven : StrOpsJoinSingleton := by
  intro sep xs h_sep0 h_sep1 h_xs0 h_xs1 w0
  simp only [BytesObj.Seq.listLength] at w0
  cases xs with
  | nil => simp at w0
  | cons a t =>
    have ht : t = [] := by apply List.length_eq_zero_iff.mp; simp at w0; omega
    subst t
    have ha := (h_xs1 a (by simp)).1
    have hj := BuiltinSeq.joinExact_proven sep [a] (by rw [Tharkun.Adapter.joinSize_exact]; simpa using Int.le_of_lt ha)
    left; refine ⟨a, ?_, ?_⟩
    · simp [hj, bind, Except.bind, pure, Except.pure, BuiltinSeq.objectSize, List.intercalate, Int.add_assoc]
    · rfl

/-- str-ops:join-split-roundtrip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsJoinSplitRoundtrip : Prop :=
  ∀ (s : Seq) (sep : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_sep0 : ∀ _cp ∈ sep, _cp ≤ 0x10FFFF) (h_sep1 : (sep.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.str sep)) > (0 : Int))),
    Tharkun.Adapter.Agree (do BuiltinSeq.builtinJoin sep (← strSplit s (some sep) (-1))) (pure (s) : Py _)

theorem strOpsJoinSplitRoundtrip_proven : StrOpsJoinSplitRoundtrip := by
  intro s sep h_s0 h_s1 h_sep0 h_sep1 w0
  have hne : sep ≠ [] := by intro h; subst h; simp [BuiltinSeq.objectSize] at w0
  obtain ⟨ps, h1, _, h2, _⟩ := replaceSplitJoin_proven s sep [] (-1) hne h_s1 (by decide) (by decide)
  have hj := BuiltinSeq.joinExact_proven sep ps (by rw [Tharkun.Adapter.joinSize_exact, h2]; omega)
  left; exact ⟨s, by simp [h1, hj, h2, bind, Except.bind], rfl⟩

/-- str-ops:le-flip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsLeFlip : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    decide (UnicodeObj.unicodeCompare s t ≤ 0) = decide (UnicodeObj.unicodeCompare t s ≥ 0)

theorem strOpsLeFlip_proven : StrOpsLeFlip := by
  intro s t h_s0 h_s1 h_t0 h_t1
  rw [(UnicodeObj.compareOrder_proven t s).1]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- str-ops:lstrip-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsLstripIdempotent : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strStrip (strStrip s none .left) none .left = strStrip s none .left

theorem strOpsLstripIdempotent_proven : StrOpsLstripIdempotent := by
  intro s h_s0 h_s1
  exact (BytesObj.Bytes.stripLaws_proven s none .left).2.2.2

/-- str-ops:lstrip-length-bound. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsLstripLengthBound : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.str (strStrip s none .left))) ≤ (BuiltinSeq.objectSize (.str s))

theorem strOpsLstripLengthBound_proven : StrOpsLstripLengthBound := by
  intro s h_s0 h_s1
  simp only [BuiltinSeq.objectSize, (stripPaths_proven _ none .left).1, stripWith]
  apply Int.ofNat_le.mpr
  exact Nat.le_trans (List.length_take_le' _ _) (by simp only [List.length_drop]; omega)

/-- str-ops:lt-flip. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsLtFlip : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    decide (UnicodeObj.unicodeCompare s t < 0) = decide (UnicodeObj.unicodeCompare t s > 0)

theorem strOpsLtFlip_proven : StrOpsLtFlip := by
  intro s t h_s0 h_s1 h_t0 h_t1
  rw [(UnicodeObj.compareOrder_proven t s).1]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- str-ops:mult-one. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsMultOne : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do (Sequences.repeatCount (1 : Int) >>= UnicodeObj.unicodeRepeat s)) (pure (s) : Py _)

theorem strOpsMultOne_proven : StrOpsMultOne := by
  intro s h_s0 h_s1
  left; exact ⟨s, rfl, rfl⟩

/-- str-ops:mult-zero. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsMultZero : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do (Sequences.repeatCount (0 : Int) >>= UnicodeObj.unicodeRepeat s)) (pure (([] : Seq)) : Py _)

theorem strOpsMultZero_proven : StrOpsMultZero := by
  intro s h_s0 h_s1
  left; exact ⟨[], rfl, rfl⟩

/-- str-ops:ne-symm. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsNeSymm : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    decide (UnicodeObj.unicodeCompare s t ≠ 0) = decide (UnicodeObj.unicodeCompare t s ≠ 0)

theorem strOpsNeSymm_proven : StrOpsNeSymm := by
  intro s t h_s0 h_s1 h_t0 h_t1
  rw [(UnicodeObj.compareOrder_proven t s).1]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- str-ops:not-eq. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsNotEq : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    (!(decide (UnicodeObj.unicodeCompare s t = 0))) = decide (UnicodeObj.unicodeCompare s t ≠ 0)

theorem strOpsNotEq_proven : StrOpsNotEq := by
  intro s t h_s0 h_s1 h_t0 h_t1
  simp

/-- str-ops:removeprefix-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsRemoveprefixEmpty : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strRemoveprefix s ([] : Seq) = s

theorem strOpsRemoveprefixEmpty_proven : StrOpsRemoveprefixEmpty := by
  intro s h_s0 h_s1
  simp [strRemoveprefix]

/-- str-ops:removeprefix-self. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsRemoveprefixSelf : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strRemoveprefix s s = ([] : Seq)

theorem strOpsRemoveprefixSelf_proven : StrOpsRemoveprefixSelf := by
  intro s h_s0 h_s1
  cases s with
  | nil => simp [strRemoveprefix]
  | cons a t =>
    have hl : (t.length : Int) + 1 < 2 ^ 63 - 1 := by simp [ssizeMax] at h_s1; omega
    simp [strRemoveprefix, strTailmatch, adjustIndices, matchAt, List.isPrefixOf_iff_prefix, ssizeMax]
    omega

/-- str-ops:removesuffix-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsRemovesuffixEmpty : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strRemovesuffix s ([] : Seq) = s

theorem strOpsRemovesuffixEmpty_proven : StrOpsRemovesuffixEmpty := by
  intro s h_s0 h_s1
  simp [strRemovesuffix]

/-- str-ops:removesuffix-self. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsRemovesuffixSelf : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strRemovesuffix s s = ([] : Seq)

theorem strOpsRemovesuffixSelf_proven : StrOpsRemovesuffixSelf := by
  intro s h_s0 h_s1
  simp [strRemovesuffix, strTailmatch, adjustIndices, show ssizeMax > (s.length : Int) from h_s1,
    matchAt, List.isPrefixOf_iff_prefix]

/-- str-ops:repeat-length. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsRepeatLength : Prop :=
  ∀ (s : Seq) (n : Int) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (g0 : Sequences.repeatCount n = .ok n ∧ (1 < n → (s.length : Int) ≤ ssizeMax / n ∧ UnicodeObj.pyUnicodeNew ((s.length : Int) * n) (UnicodeObj.canonicalKind s).maxChar = .ok ())),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← (Sequences.repeatCount n >>= UnicodeObj.unicodeRepeat s)))))) (pure (((BuiltinSeq.objectSize (.str s)) * (BuiltinCmp.maximum n (0 : Int) []))) : Py _)

theorem strOpsRepeatLength_proven : StrOpsRepeatLength := by
  intro s n h_s0 h_s1 g0
  rw [BuiltinCmp.extrema_proven.1]
  left; refine ⟨(s.length : Int) * max n 0, ?_, rfl⟩
  simp only [g0.1, bind, Except.bind, pure, Except.pure]
  by_cases hn : n < 1
  · simp [UnicodeObj.unicodeRepeat, hn, BuiltinSeq.objectSize, Int.max_eq_right (show n ≤ 0 by omega), Except.bind]
  by_cases one : n = 1
  · simp [one, show max (1 : Int) 0 = 1 by decide, UnicodeObj.unicodeRepeat, BuiltinSeq.objectSize, Except.bind]
  have fits := (g0.2 (by omega)).1
  simp only [UnicodeObj.unicodeRepeat, hn, one, show ¬ ((s.length : Int) > ssizeMax / n) by omega,
    ite_false, Except.bind, BuiltinSeq.objectSize, UnicodeObj.flatten_replicate_length]
  rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.max_eq_left (by omega), Int.mul_comm]

/-- str-ops:replace-self. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsReplaceSelf : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax),
    Tharkun.Adapter.Agree (do strReplace s t t (-1)) (pure (s) : Py _)

theorem strOpsReplaceSelf_proven : StrOpsReplaceSelf := by
  intro s t h_s0 h_s1 h_t0 h_t1
  left; refine ⟨s, ?_, rfl⟩
  by_cases h : t = []
  · subst t
    simp [strReplace, argSsize, ssizeMax, ssizeMin, bind, Except.bind, pure, Except.pure]
  obtain ⟨ps, _, _, h1, h2, h3⟩ := replaceSplitJoin_proven s t t (-1) h h_s1 (by decide) (by decide)
  simpa [h1, show ¬ ((s.length : Int) > ssizeMax) by omega] using h2

/-- str-ops:rstrip-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsRstripIdempotent : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strStrip (strStrip s none .right) none .right = strStrip s none .right

theorem strOpsRstripIdempotent_proven : StrOpsRstripIdempotent := by
  intro s h_s0 h_s1
  exact (BytesObj.Bytes.stripLaws_proven s none .right).2.2.2

/-- str-ops:rstrip-length-bound. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsRstripLengthBound : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    (BuiltinSeq.objectSize (.str (strStrip s none .right))) ≤ (BuiltinSeq.objectSize (.str s))

theorem strOpsRstripLengthBound_proven : StrOpsRstripLengthBound := by
  intro s h_s0 h_s1
  simp only [BuiltinSeq.objectSize, (stripPaths_proven _ none .right).1, stripWith]
  apply Int.ofNat_le.mpr
  exact Nat.le_trans (List.length_take_le' _ _) (by simp only [List.length_drop]; omega)

/-- str-ops:split-count. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsSplitCount : Prop :=
  ∀ (s : Seq) (sep : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_sep0 : ∀ _cp ∈ sep, _cp ≤ 0x10FFFF) (h_sep1 : (sep.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.str sep)) > (0 : Int))),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← strSplit s (some sep) (-1))))) (pure (((strCount s sep none none) + (1 : Int))) : Py _)

theorem strOpsSplitCount_proven : StrOpsSplitCount := by
  intro s sep h_s0 h_s1 h_sep0 h_sep1 w0
  have hp : sep ≠ [] := by intro h; subst h; simp [BuiltinSeq.objectSize] at w0
  have hc : strCount s sep none none = countAll sep s := by
    rw [strCount, adjust_default _ (by omega)]
    simp only [Int.sub_zero, window_full', Int.ofNat_lt]
    split
    · next h => simp [countAll, countN_noocc (not_occ_of_kind h)]
    split
    · next h => simp [countAll_short hp h]
    exact stringlibCount_full hp rfl (by omega) h_s1
  rw [strSplit_some hp h_s1 (by decide) (by decide), hc]
  simp only [bind, Except.bind, pure, Except.pure, BytesObj.Seq.listLength, countN_length,
    rounds, show (-1 : Int) < 0 by decide, ↓reduceIte, countAll, Int.natCast_add, Int.natCast_one]
  exact Or.inl ⟨_, rfl, rfl⟩

/-- str-ops:startswith-concat. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsStartswithConcat : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax) (g0 : ResultSize.strGuard s t = .ok ()),
    Tharkun.Adapter.Agree (do pure (strStartswith (← ResultSize.strConcat s t) (.one s) none none)) (pure (true) : Py _)

theorem strOpsStartswithConcat_proven : StrOpsStartswithConcat := by
  intro s t h_s0 h_s1 h_t0 h_t1 g0
  have h := ResultSize.str_ok s t g0
  have fit : ((s ++ t).length : Int) ≤ ssizeMax := by
    by_cases ha : s = []
    · simp [ha]; omega
    by_cases hb : t = []
    · simp [hb]; omega
    simp only [ResultSize.strGuard, ResultSize.strCheck, List.length_eq_zero_iff, ha, hb, or_self, ite_false] at g0
    split at g0
    · cases g0
    clear g0 h; simp; omega
  left; refine ⟨true, ?_, rfl⟩
  simp only [h, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  simp only [strStartswith, affixMatch, strTailmatch, adjust_default _ fit]
  simp [matchAt,
    List.isPrefixOf_iff_prefix]
  omega

/-- str-ops:startswith-empty. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsStartswithEmpty : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strStartswith s (.one ([] : Seq)) none none = true

theorem strOpsStartswithEmpty_proven : StrOpsStartswithEmpty := by
  intro s h_s0 h_s1
  simp [strStartswith, affixMatch, strTailmatch, argStart, argEnd, adjustIndices, matchAt, show ssizeMax > (s.length : Int) from h_s1]

/-- str-ops:strip-chars-idempotent. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsStripCharsIdempotent : Prop :=
  ∀ (s : Seq) (c : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_c0 : ∀ _cp ∈ c, _cp ≤ 0x10FFFF) (h_c1 : (c.length : Int) < ssizeMax),
    strStrip (strStrip s (some c) .both) (some c) .both = strStrip s (some c) .both

theorem strOpsStripCharsIdempotent_proven : StrOpsStripCharsIdempotent := by
  intro s c h_s0 h_s1 h_c0 h_c1
  exact (BytesObj.Bytes.stripLaws_proven s (some c) .both).2.2.2

/-- str-ops:strip-chars-split. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsStripCharsSplit : Prop :=
  ∀ (s : Seq) (c : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_c0 : ∀ _cp ∈ c, _cp ≤ 0x10FFFF) (h_c1 : (c.length : Int) < ssizeMax),
    strStrip s (some c) .both = strStrip (strStrip s (some c) .left) (some c) .right

theorem strOpsStripCharsSplit_proven : StrOpsStripCharsSplit := by
  intro s c h_s0 h_s1 h_c0 h_c1
  exact (BytesObj.Bytes.stripLaws_proven s (some c) .both).2.1

/-- str-ops:strip-split. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def StrOpsStripSplit : Prop :=
  ∀ (s : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax),
    strStrip s none .both = strStrip (strStrip s none .left) none .right

theorem strOpsStripSplit_proven : StrOpsStripSplit := by
  intro s h_s0 h_s1
  simp only [(stripPaths_proven _ none _).1, PyLean.BytesObj.Bytes.stripWith_both,
    PyLean.BytesObj.Bytes.stripWith_left, PyLean.BytesObj.Bytes.stripWith_right]

end PyLean.Tharkun
