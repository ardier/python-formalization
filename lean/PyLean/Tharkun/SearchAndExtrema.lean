import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch
set_option maxRecDepth 8192

/-- strsearch:zfill-length -/
def StrsearchZfillLength : Prop :=
  ∀ (s : Seq) (width : Int) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (w0 : (width ≥ (-9223372036854775808 : Int))) (w1 : (width ≤ (9223372036854775807 : Int))),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← strZfill s width))))) (pure ((BuiltinCmp.maximum (BuiltinSeq.objectSize (.str s)) width [])) : Py _)

theorem strsearchZfillLength_proven : StrsearchZfillLength := by
  intro s width h_s0 h_s1 w0 w1
  have hs : (s.length : Int) ≤ ssizeMax := by omega
  have hz := zfillSpec_proven s width hs w0 w1
  have hmax : BuiltinCmp.maximum (BuiltinSeq.objectSize (.str s)) width [] = max (s.length : Int) width := by
    rw [BuiltinCmp.extrema_proven.1]
    simp [BuiltinSeq.objectSize]
  by_cases hle : width ≤ (s.length : Int)
  · left
    refine ⟨(s.length : Int), ?_, ?_⟩
    · simp only [hz, if_pos hle, bind, Except.bind, pure, Except.pure, BuiltinSeq.objectSize]
    · rw [hmax, Int.max_eq_left hle]
      simp [pure, Except.pure]
  · left
    refine ⟨width, ?_, ?_⟩
    · simp only [hz, if_neg hle, bind, Except.bind, pure, Except.pure]
      congr 1
      cases s with
      | nil =>
        simp only [List.length_nil] at hle ⊢
        simp [BuiltinSeq.objectSize, Int.toNat_of_nonneg (by omega : (0 : Int) ≤ width)]
      | cons c rest =>
        simp only []
        split
        · simp only [List.length_cons, List.length_append, List.length_replicate,
            BuiltinSeq.objectSize]
          have hk := Int.toNat_sub_of_le (a := width) (b := (↑(rest.length + 1) : Int))
            (by simp only [List.length_cons] at hle; omega)
          omega
        · simp only [List.length_append, List.length_replicate,
            BuiltinSeq.objectSize]
          have hk := Int.toNat_sub_of_le (a := width) (b := (↑(c :: rest).length : Int))
            (by omega)
          omega
    · rw [hmax, Int.max_eq_right (show (s.length : Int) ≤ width by omega)]
      simp [pure, Except.pure]

/-- strsearch:center-length -/
def StrsearchCenterLength : Prop :=
  ∀ (s : Seq) (width : Int) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (w0 : (width ≥ (-9223372036854775808 : Int))) (w1 : (width ≤ (9223372036854775807 : Int))),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.str (← strCenter s width 32))))) (pure ((BuiltinCmp.maximum (BuiltinSeq.objectSize (.str s)) width [])) : Py _)

theorem strsearchCenterLength_proven : StrsearchCenterLength := by
  intro s width _h_s0 h_s1 w0 w1
  have hs : (s.length : Int) ≤ ssizeMax := by
    unfold ssizeMax at *
    omega
  have hmin : ssizeMin ≤ width := by
    unfold ssizeMin
    omega
  have hmax : width ≤ ssizeMax := by
    unfold ssizeMax
    omega
  have hcb := centerBalanced_proven s width 32 hs hmin hmax
  have hmaxeq : BuiltinCmp.maximum (BuiltinSeq.objectSize (.str s)) width [] =
      max (s.length : Int) width := by
    have := BuiltinCmp.extrema_proven.1 (s.length : Int) width
    simpa [BuiltinSeq.objectSize] using this
  by_cases hle : width ≤ (s.length : Int)
  · have hc : strCenter s width 32 = .ok s := hcb.1 hle
    left
    refine ⟨max (s.length : Int) width, ?_, ?_⟩
    · simp only [hc, bind, Except.bind, pure, Except.pure, BuiltinSeq.objectSize]
      rw [Int.max_eq_left hle]
    · simp only [hmaxeq, pure, Except.pure]
  · have hlt : (s.length : Int) < width := by omega
    obtain ⟨l, r, hc, hsum, -, -⟩ := hcb.2 hlt
    left
    refine ⟨max (s.length : Int) width, ?_, ?_⟩
    · simp only [hc, bind, Except.bind, pure, Except.pure, BuiltinSeq.objectSize,
        List.length_append, List.length_replicate]
      have hlen : ((l + s.length + r : Nat) : Int) = width := by
        push_cast
        exact hsum
      rw [hlen, Int.max_eq_right (Int.le_of_lt hlt)]
    · simp only [hmaxeq, pure, Except.pure]

/-- strsearch:rfind-bound -/
def StrsearchRfindBound : Prop :=
  ∀ (s : Seq) (t : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_t0 : ∀ _cp ∈ t, _cp ≤ 0x10FFFF) (h_t1 : (t.length : Int) < ssizeMax) (w0 : ((strFind s t none none false) ≥ (0 : Int))),
    strFind s t none none false ≤ ((BuiltinSeq.objectSize (.str s)) - (BuiltinSeq.objectSize (.str t)))

theorem strsearchRfindBound_proven : StrsearchRfindBound := by
  intro s t h_s0 h_s1 h_t0 h_t1 w0
  have he := (findExtreme_proven s t none none).2
  rw [adjust_default _ (by omega)] at he
  rcases he with ⟨hf, _⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · omega
  rw [hi]
  simp only [BuiltinSeq.objectSize]
  omega

/-- strsearch:partition-rejoin -/
def StrsearchPartitionRejoin : Prop :=
  ∀ (s : Seq) (sep : Seq) (h_s0 : ∀ _cp ∈ s, _cp ≤ 0x10FFFF) (h_s1 : (s.length : Int) < ssizeMax) (h_sep0 : ∀ _cp ∈ sep, _cp ≤ 0x10FFFF) (h_sep1 : (sep.length : Int) < ssizeMax) (w0 : ((BuiltinSeq.objectSize (.str sep)) > (0 : Int))),
    Tharkun.Adapter.Agree (do BuiltinSeq.builtinJoin ([] : Seq) (← (fun p => [p.1, p.2.1, p.2.2]) <$> strPartition s sep)) (pure (s) : Py _)

theorem strsearchPartitionRejoin_proven : StrsearchPartitionRejoin := by
  intro s sep h_s0 h_s1 h_sep0 h_sep1 w0
  have hp : sep ≠ [] := by
    intro h; subst h; simp [BuiltinSeq.objectSize] at w0
  have hsle : (s.length : Int) ≤ ssizeMax := Int.le_of_lt h_s1
  have hstr : strPartition s sep =
      .ok (partitionOf s sep (strFind s sep none none true) true) :=
    ((partitionFind_proven s sep hsle).2 hp).1
  let i : Int := strFind s sep none none true
  have hfw : strFind s sep none none true =
      if kindOf s < kindOf sep ∨ s.length < sep.length then -1
      else optIdx (findL sep s) := strFind_whole s sep true hsle
  have hocc : 0 ≤ i → Occ s sep i.toNat := by
    intro hi0
    have hnk : ¬ (kindOf s < kindOf sep ∨ s.length < sep.length) := by
      intro h; rw [ite_eq_left h] at hfw; omega
    rw [ite_eq_right hnk] at hfw
    cases hf : findL sep s with
    | none =>
      rw [hf] at hfw
      simp [optIdx] at hfw
      omega
    | some k =>
      rw [hf] at hfw
      have hc := findL_correct sep s
      rw [hf] at hc
      change Occ s sep (strFind s sep none none true).toNat
      rw [hfw]
      simpa [optIdx] using hc.1
  rw [hstr]
  change Tharkun.Adapter.Agree
    (do BuiltinSeq.builtinJoin ([] : Seq) (← (fun p => [p.1, p.2.1, p.2.2]) <$> Except.ok (partitionOf s sep i true)))
    (pure s)
  by_cases hneg : i < 0
  · have hpo : partitionOf s sep i true = (s, [], []) := by simp [partitionOf, hneg]
    have hsize : (PyLean.UnicodeObj.joinSize ([] : Seq).length 0
        (([s, [], []] : List Seq).map UnicodeObj.JItem.exact) : Int) ≤ ssizeMax := by
      rw [Tharkun.Adapter.joinSize_exact]
      have hlen : ([] : Seq).intercalate [s, [], []] = s := by simp [List.intercalate]
      rw [hlen]
      omega
    have hj := BuiltinSeq.joinExact_proven ([] : Seq) [s, [], []] hsize
    left; refine ⟨s, ?_, rfl⟩
    simp [Functor.map, Except.map, hpo, hj, bind, Except.bind]
  · have hi0 : 0 ≤ i := by omega
    have hoc := hocc hi0
    have hpo : partitionOf s sep i true =
        (s.take i.toNat, sep, s.drop (i.toNat + sep.length)) := by simp [partitionOf, hneg]
    have hdrop : s.drop i.toNat = sep ++ s.drop (i.toNat + sep.length) := by
      rw [← List.take_append_drop sep.length (s.drop i.toNat), hoc.2,
        List.drop_drop (i := sep.length) (j := i.toNat)]
    have hcat : s.take i.toNat ++ sep ++ s.drop (i.toNat + sep.length) = s := by
      rw [List.append_assoc, ← hdrop, List.take_append_drop]
    have hsize : (PyLean.UnicodeObj.joinSize ([] : Seq).length 0
        (([s.take i.toNat, sep, s.drop (i.toNat + sep.length)] : List Seq).map
          UnicodeObj.JItem.exact) : Int) ≤ ssizeMax := by
      have hlen : ([] : Seq).intercalate
          [s.take i.toNat, sep, s.drop (i.toNat + sep.length)] = s := by
        simpa [List.intercalate] using hcat
      rw [Tharkun.Adapter.joinSize_exact, hlen]
      omega
    have hj := BuiltinSeq.joinExact_proven ([] : Seq)
      [s.take i.toNat, sep, s.drop (i.toNat + sep.length)] hsize
    left; refine ⟨s, ?_, rfl⟩
    simp only [Functor.map, Except.map, hpo, hj, bind, Except.bind, List.intercalate]
    simpa [List.append_assoc] using hcat

/-- strsearch:expandtabs-str-bytes -/
def StrsearchExpandtabsStrBytes : Prop :=
  ∀ (b : Seq) (t : Int) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (w0 : (t ≥ (-2147483648 : Int))) (w1 : (t ≤ (2147483647 : Int))) (w2 : (do pure (decide ((BuiltinSeq.objectSize (.bytes (← bytesExpandtabs b t))) ≤ (9223372036854775807 : Int)))) = Except.ok true),
    Tharkun.Adapter.Agree (do pure ((← bytesExpandtabs b t))) (do strExpandtabs b t)

theorem strsearchExpandtabsStrBytes_proven : StrsearchExpandtabsStrBytes := by
  intro b t _ _ w0 w1 w2
  have hM := expandtabsStrBytes_proven b t w0 w1
  by_cases hle : (expandFill t b 0).length ≤ ssizeMax
  · exact Or.inl ⟨expandFill t b 0, (hM.1 hle).2, (hM.1 hle).1⟩
  · exfalso
    have hgt : (expandFill t b 0).length > ssizeMax := by omega
    rw [(hM.2 hgt).2] at w2
    change Except.error (PyExc.overflowError "result too long") = Except.ok true at w2
    exact nomatch w2

/-- strsearch:splitlines-str-bytes -/
def StrsearchSplitlinesStrBytes : Prop :=
  ∀ (b : Seq) (keep : Bool) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (w0 : (0 ≤ (11 : Int) ∧ (11 : Int) < 256 ∧ (11 : Int).toNat ∉ b)) (w1 : (0 ≤ (12 : Int) ∧ (12 : Int) < 256 ∧ (12 : Int).toNat ∉ b)) (w2 : (0 ≤ (28 : Int) ∧ (28 : Int) < 256 ∧ (28 : Int).toNat ∉ b)) (w3 : (0 ≤ (29 : Int) ∧ (29 : Int) < 256 ∧ (29 : Int).toNat ∉ b)) (w4 : (0 ≤ (30 : Int) ∧ (30 : Int) < 256 ∧ (30 : Int).toNat ∉ b)) (w5 : (0 ≤ (133 : Int) ∧ (133 : Int) < 256 ∧ (133 : Int).toNat ∉ b)),
    (bytesSplitlines b keep) = strSplitlines b keep

theorem strsearchSplitlinesStrBytes_proven : StrsearchSplitlinesStrBytes := by
  intro b keep h_b0 h_b1 w0 w1 w2 w3 w4 w5
  have hmain := (splitlinesStrBytes_proven b keep).1
  symm
  apply hmain
  intro x hx
  refine ⟨h_b0 x hx, ?_⟩
  have e0 : x ≠ 11 := fun h => w0.2.2 (by simpa [h] using hx)
  have e1 : x ≠ 12 := fun h => w1.2.2 (by simpa [h] using hx)
  have e2 : x ≠ 28 := fun h => w2.2.2 (by simpa [h] using hx)
  have e3 : x ≠ 29 := fun h => w3.2.2 (by simpa [h] using hx)
  have e4 : x ≠ 30 := fun h => w4.2.2 (by simpa [h] using hx)
  have e5 : x ≠ 133 := fun h => w5.2.2 (by simpa [h] using hx)
  simp only [strOnlyLinebreak, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  omega

/-- int-relations:abs-mul -/
def IntRelationsAbsMul : Prop :=
  ∀ (x : Int) (y : Int),
    (BuiltinSeq.builtinAbs (x * y)) = ((BuiltinSeq.builtinAbs x) * (BuiltinSeq.builtinAbs y))

theorem intRelationsAbsMul_proven : IntRelationsAbsMul := by
  intro x y
  rw [PyLean.BuiltinSeq.absExact_proven, PyLean.BuiltinSeq.absExact_proven,
      PyLean.BuiltinSeq.absExact_proven, ← Int.natCast_mul, ← Int.natAbs_mul]

/-- int-relations:abs-sign-neg -/
def IntRelationsAbsSignNeg : Prop :=
  ∀ (a : Int) (b : Int) (w0 : (a < b)),
    (BuiltinSeq.builtinAbs (a - b)) = (b - a)

theorem intRelationsAbsSignNeg_proven : IntRelationsAbsSignNeg := by
  intro a b h
  rw [PyLean.BuiltinSeq.absExact_proven]
  omega

/-- int-relations:abs-sign-nonneg -/
def IntRelationsAbsSignNonneg : Prop :=
  ∀ (a : Int) (b : Int) (w0 : (a ≥ b)),
    (BuiltinSeq.builtinAbs (a - b)) = (a - b)

theorem intRelationsAbsSignNonneg_proven : IntRelationsAbsSignNonneg := by
  intro a b h
  rw [BuiltinSeq.absExact_proven]
  exact Int.natAbs_of_nonneg (by omega)

/-- int-relations:max-up -/
def IntRelationsMaxUp : Prop :=
  ∀ (a : Int) (b : Int) (w0 : (a ≤ b)),
    (BuiltinCmp.maximum a b []) = b

theorem intRelationsMaxUp_proven : IntRelationsMaxUp := by
  intro a b h
  have hmax := PyLean.BuiltinCmp.extrema_proven.1 a b
  rw [hmax]
  omega

end PyLean.Tharkun
