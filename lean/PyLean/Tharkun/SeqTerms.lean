import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- seq-terms:count-bound-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsCountBoundInt : Prop :=
  ∀ (x : Int) (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax),
    Sequences.listCountBy (· == ·) xs x ≤ (BuiltinSeq.objectSize (.list xs))

theorem seqTermsCountBoundInt_proven : SeqTermsCountBoundInt := by
  intro x xs h_xs0
  simp only [Sequences.listCountBy, BuiltinSeq.objectSize, BytesObj.Seq.listLength]
  exact Int.ofNat_le.mpr (List.length_filter_le _ _)

/-- seq-terms:count-bound-str. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsCountBoundStr : Prop :=
  ∀ (x : Seq) (xs : List Seq) (h_x0 : ∀ _cp ∈ x, _cp ≤ 0x10FFFF) (h_x1 : (x.length : Int) < ssizeMax) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF),
    Sequences.listCountBy (· == ·) xs x ≤ (BytesObj.Seq.listLength xs)

theorem seqTermsCountBoundStr_proven : SeqTermsCountBoundStr := by
  intro x xs h_x0 h_x1 h_xs0 h_xs1
  simp only [Sequences.listCountBy, BytesObj.Seq.listLength]
  exact Int.ofNat_le.mpr (List.length_filter_le _ _)

/-- seq-terms:dict-copy-eq. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsDictCopyEq : Prop :=
  ∀ {k0 k1 : UInt64} (d : DictSet.PyDict DictSet.ExactKeys.Key Int) (h_d0 : d.frozen = false) (h_d1 : DictSet.DictInv (fun x => DictSet.ExactKeys.hashValue k0 k1 x.value) (fun a b => decide (a.value = b.value)) DictSet.ExactKeys.isText d) (g0 : (∃ keys, d.body = .combined keys ∧ keys.nentries * 2 / 3 ≤ d.used) ∨ ∃ fresh, DictSet.dictCopyImpl (DictSet.ExactKeys.protocol k0 k1 (fun _ => "")) d (d.ident + 1) true (.dict d) = .ok fresh),
    Tharkun.Adapter.Agree (DictSet.dictAssoc <$> (do DictSet.dictCopyImpl (DictSet.ExactKeys.protocol k0 k1 (fun _ => "")) d (d.ident + 1) true (.dict d))) (DictSet.dictAssoc <$> (pure (d) : Py _))

theorem seqTermsDictCopyEq_proven : SeqTermsDictCopyEq := by
  intro k0 k1 d h_d0 h_d1 g0
  have honest := DictSet.ExactKeys.exactHonest_proven Int k0 k1 (fun _ => "")
  rcases DictSet.copyRefines_proven _ _ _ _ _ honest d h_d1 (d.ident + 1) false (.dict d) (by omega) with
    herr | ⟨c, hc, _, heq, _⟩
  · rcases g0 with ⟨keys, body, dense⟩ | ⟨fresh, h⟩
    · by_cases empty : d.used = 0 <;>
        simp [DictSet.copyLockHeldUntracked, empty, body, dense] at herr
    · simp [DictSet.dictCopyImpl, DictSet.pyDictCopyC, h_d0, herr] at h
  · left; refine ⟨DictSet.dictAssoc d, ?_, rfl⟩
    simp [DictSet.dictCopyImpl, DictSet.pyDictCopyC, h_d0, hc, Functor.map, Except.map, heq]

/-- seq-terms:dict-copy-get. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsDictCopyGet : Prop :=
  ∀ {k0 k1 : UInt64} (d : DictSet.PyDict DictSet.ExactKeys.Key Int) (k : Seq) (h_d0 : d.frozen = false) (h_d1 : DictSet.DictInv (fun x => DictSet.ExactKeys.hashValue k0 k1 x.value) (fun a b => decide (a.value = b.value)) DictSet.ExactKeys.isText d) (h_k0 : ∀ _cp ∈ k, _cp ≤ 0x10FFFF) (h_k1 : (k.length : Int) < ssizeMax) (g0 : (∃ keys, d.body = .combined keys ∧ keys.nentries * 2 / 3 ≤ d.used) ∨ ∃ fresh, DictSet.dictCopyImpl (DictSet.ExactKeys.protocol k0 k1 (fun _ => "")) d (d.ident + 1) true (.dict d) = .ok fresh),
    Tharkun.Adapter.Agree (do (DictSet.pyDictGetItemWithError (DictSet.ExactKeys.protocol k0 k1 (fun _ => "")) true ⟨0, .text k⟩ (← DictSet.dictCopyImpl (DictSet.ExactKeys.protocol k0 k1 (fun _ => "")) d (d.ident + 1) true (.dict d))).1) (do (DictSet.pyDictGetItemWithError (DictSet.ExactKeys.protocol k0 k1 (fun _ => "")) true ⟨0, .text k⟩ d).1)

theorem seqTermsDictCopyGet_proven : SeqTermsDictCopyGet := by
  intro k0 k1 d k h_d0 h_d1 h_k0 h_k1 g0
  have honest := DictSet.ExactKeys.exactHonest_proven Int k0 k1 (fun _ => "")
  rcases DictSet.copyRefines_proven _ _ _ _ _ honest d h_d1 (d.ident + 1) false (.dict d) (by omega) with
    herr | ⟨c, hc, hcInv, heq, _⟩
  · rcases g0 with ⟨keys, body, dense⟩ | ⟨fresh, h⟩
    · by_cases empty : d.used = 0 <;>
        simp [DictSet.copyLockHeldUntracked, empty, body, dense] at herr
    · simp [DictSet.dictCopyImpl, DictSet.pyDictCopyC, h_d0, herr] at h
  · have get := fun d hd => (DictSet.read_family honest d hd ⟨0, .text k⟩).2.2.2.2.2.1
    have orig := get d h_d1
    have cp := get c hcInv
    rw [heq] at cp
    simp only [DictSet.dictCopyImpl, DictSet.pyDictCopyC, h_d0, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ite_false, hc, bind, Except.bind, cp, orig]
    exact Or.inl ⟨_, rfl, rfl⟩

/-- seq-terms:dict-len-nonneg. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsDictLenNonneg : Prop :=
  ∀ {k0 k1 : UInt64} (d : DictSet.PyDict DictSet.ExactKeys.Key Int) (h_d0 : d.frozen = false) (h_d1 : DictSet.DictInv (fun x => DictSet.ExactKeys.hashValue k0 k1 x.value) (fun a b => decide (a.value = b.value)) DictSet.ExactKeys.isText d),
    (d.used : Int) ≥ (0 : Int)

theorem seqTermsDictLenNonneg_proven : SeqTermsDictLenNonneg := by
  intro k0 k1 d h_d0 h_d1
  omega

/-- seq-terms:index-bound-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsIndexBoundInt : Prop :=
  ∀ (x : Int) (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax) (w0 : (do BuiltinCmp.member xs x) = Except.ok true),
    Tharkun.Adapter.RelAgree (· < ·) (do Sequences.listIndexBy (· == ·) xs x none none) (pure ((BuiltinSeq.objectSize (.list xs))) : Py _)

theorem seqTermsIndexBoundInt_proven : SeqTermsIndexBoundInt := by
  intro x xs h_xs0 w0
  rw [(BuiltinCmp.membership_proven _ xs x).1] at w0
  have hm : x ∈ xs := by simpa only [Except.ok.injEq, decide_eq_true_eq] using w0
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hm
  have hs := Sequences.listIndexLoop_spec (· == ·) xs x ssizeMax (xs.length + 1) 0 (by omega) (by omega)
  have h0 : Sequences.sliceIndex 0 = 0 := by decide
  have hmax : Sequences.sliceIndex ssizeMax = ssizeMax := by decide
  simp only [Sequences.listIndexBy, Option.getD, h0, hmax, show ¬ (ssizeMax < 0) by decide,
    show ¬ ((0 : Int) < 0) by decide, ite_false]
  generalize Sequences.listIndexLoop _ xs x ssizeMax 0 (xs.length + 1) = r at *
  cases r with
  | none =>
    have bad := hs i (by omega) (by omega) (by omega) (by omega)
    simp [Sequences.ix, List.getD, List.getElem?_eq_getElem hi, hx] at bad
  | some j =>
    left; refine ⟨j, _, rfl, rfl, ?_⟩
    exact hs.2.2.2.1

/-- seq-terms:index-bound-str. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsIndexBoundStr : Prop :=
  ∀ (x : Seq) (xs : List Seq) (h_x0 : ∀ _cp ∈ x, _cp ≤ 0x10FFFF) (h_x1 : (x.length : Int) < ssizeMax) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF) (w0 : (do BuiltinCmp.member xs x) = Except.ok true),
    Tharkun.Adapter.RelAgree (· < ·) (do Sequences.listIndexBy (· == ·) xs x none none) (pure ((BytesObj.Seq.listLength xs)) : Py _)

theorem seqTermsIndexBoundStr_proven : SeqTermsIndexBoundStr := by
  intro x xs h_x0 h_x1 h_xs0 h_xs1 w0
  rw [(BuiltinCmp.membership_proven _ xs x).1] at w0
  have hm : x ∈ xs := by simpa only [Except.ok.injEq, decide_eq_true_eq] using w0
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hm
  have hs := Sequences.listIndexLoop_spec (· == ·) xs x ssizeMax (xs.length + 1) 0 (by omega) (by omega)
  have h0 : Sequences.sliceIndex 0 = 0 := by decide
  have hmax : Sequences.sliceIndex ssizeMax = ssizeMax := by decide
  simp only [Sequences.listIndexBy, Option.getD, h0, hmax, show ¬ (ssizeMax < 0) by decide,
    show ¬ ((0 : Int) < 0) by decide, ite_false]
  generalize Sequences.listIndexLoop _ xs x ssizeMax 0 (xs.length + 1) = r at *
  cases r with
  | none =>
    have bad := hs i (by omega) (by omega) (by omega) (by omega)
    simp [Sequences.ix, List.getD, List.getElem?_eq_getElem hi, hx] at bad
  | some j =>
    left; refine ⟨j, _, rfl, rfl, ?_⟩
    exact hs.2.2.2.1

/-- seq-terms:sorted-length-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsSortedLengthInt : Prop :=
  ∀ (xs : List Int) (h_xs0 : (xs.length : Int) < ssizeMax) (g0 : (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.list (← BuiltinSeq.builtinSorted xs))))) (pure ((BuiltinSeq.objectSize (.list xs))) : Py _)

theorem seqTermsSortedLengthInt_proven : SeqTermsSortedLengthInt := by
  intro xs h_xs0 g0
  have h := (BuiltinSeq.sortedExact_proven xs g0).1
  left; refine ⟨(xs.length : Int), ?_, rfl⟩
  simp only [h, BuiltinSeq.objectSize, BytesObj.Seq.listLength, bind, Except.bind, pure, Except.pure,
    (ListSort.intSortStable_proven xs).2.1.length_eq]

/-- seq-terms:sorted-length-str. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsSortedLengthStr : Prop :=
  ∀ (xs : List Seq) (h_xs0 : (xs.length : Int) < ssizeMax) (h_xs1 : ∀ s ∈ xs, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF) (g0 : (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← TypedSort.sortedText xs)))) (pure ((BytesObj.Seq.listLength xs)) : Py _)

theorem seqTermsSortedLengthStr_proven : SeqTermsSortedLengthStr := by
  intro xs h_xs0 h_xs1 g0
  left; refine ⟨(xs.length : Int), ?_, rfl⟩
  rw [TypedSort.sortValues_proven.1, TypedSort.expected, ite_eq_left g0]
  simp only [BytesObj.Seq.listLength, bind, Except.bind, pure, Except.pure,
    (TypedSort.textOrder_proven xs).2.length_eq]

/-- seq-terms:tuple-sorted-length-int. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsTupleSortedLengthInt : Prop :=
  ∀ (t : List Int) (h_t0 : (t.length : Int) < ssizeMax) (g0 : (((t.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do pure ((BuiltinSeq.objectSize (.list (← BuiltinSeq.builtinSorted t))))) (pure ((BytesObj.Seq.tupleLength t)) : Py _)

theorem seqTermsTupleSortedLengthInt_proven : SeqTermsTupleSortedLengthInt := by
  intro t h_t0 g0
  have h := (BuiltinSeq.sortedExact_proven t g0).1
  left; refine ⟨(t.length : Int), ?_, rfl⟩
  simp only [h, BuiltinSeq.objectSize, BytesObj.Seq.listLength, bind, Except.bind, pure, Except.pure,
    (ListSort.intSortStable_proven t).2.1.length_eq]

/-- seq-terms:tuple-sorted-length-str. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def SeqTermsTupleSortedLengthStr : Prop :=
  ∀ (t : List Seq) (h_t0 : (t.length : Int) < ssizeMax) (h_t1 : ∀ s ∈ t, (s.length : Int) < ssizeMax ∧ ∀ c ∈ s, c ≤ 0x10FFFF) (g0 : (((t.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8),
    Tharkun.Adapter.Agree (do pure ((BytesObj.Seq.listLength (← TypedSort.sortedText t)))) (pure ((BytesObj.Seq.tupleLength t)) : Py _)

theorem seqTermsTupleSortedLengthStr_proven : SeqTermsTupleSortedLengthStr := by
  intro t h_t0 h_t1 g0
  left; refine ⟨(t.length : Int), ?_, rfl⟩
  rw [TypedSort.sortValues_proven.1, TypedSort.expected, ite_eq_left g0]
  simp only [BytesObj.Seq.listLength, bind, Except.bind, pure, Except.pure,
    (TypedSort.textOrder_proven t).2.length_eq]

end PyLean.Tharkun
