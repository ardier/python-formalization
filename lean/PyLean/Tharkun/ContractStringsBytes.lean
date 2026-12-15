import PyLean.Tharkun.Model

namespace PyLean.Tharkun
open PyLean.StrSearch

set_option maxRecDepth 8192

/-- contract-strings-bytes:bytes-getitem-int-lower. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractStringsBytesBytesGetitemIntLower : Prop :=
  ∀ (b : Seq) (k : Int) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (w0 : ((-(BuiltinSeq.objectSize (.bytes b))) ≤ k)) (w1 : (k < (BuiltinSeq.objectSize (.bytes b)))),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do ((fun x : Nat => (x : Int)) <$> BytesObj.Bytes.bytesSubscriptObj b (.int k))) (pure ((0 : Int)) : Py _)

theorem contractStringsBytesBytesGetitemIntLower_proven : ContractStringsBytesBytesGetitemIntLower := by
  intro b k h_b0 h_b1 w0 w1
  simp only [BuiltinSeq.objectSize] at w0 w1
  have hi : ¬ (k < ssizeMin ∨ k > ssizeMax) := by unfold ssizeMin ssizeMax at *; omega
  let i := if k < 0 then k + b.length else k
  have h : 0 ≤ i ∧ i < b.length := by unfold i; split <;> omega
  have hiNat : i.toNat < b.length := by omega
  have hk : BytesObj.Bytes.bytesSubscriptObj b (.int k) = .ok b[i.toNat] := by
    simp [BytesObj.Bytes.bytesSubscriptObj, BytesObj.Bytes.Obj.index?, hi, ← show i = (if k < 0 then k + b.length else k) from rfl,
      show ¬ (i < 0 ∨ i ≥ b.length) by omega, List.getD, List.getElem?_eq_getElem (show i.toNat < b.length by omega)]
  left; refine ⟨(b[i.toNat] : Int), _, by rw [hk]; rfl, rfl, ?_⟩
  omega

/-- contract-strings-bytes:bytes-getitem-int-upper. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractStringsBytesBytesGetitemIntUpper : Prop :=
  ∀ (b : Seq) (k : Int) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (w0 : ((-(BuiltinSeq.objectSize (.bytes b))) ≤ k)) (w1 : (k < (BuiltinSeq.objectSize (.bytes b)))),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do ((fun x : Nat => (x : Int)) <$> BytesObj.Bytes.bytesSubscriptObj b (.int k))) (pure ((255 : Int)) : Py _)

theorem contractStringsBytesBytesGetitemIntUpper_proven : ContractStringsBytesBytesGetitemIntUpper := by
  intro b k h_b0 h_b1 w0 w1
  simp only [BuiltinSeq.objectSize] at w0 w1
  have hi : ¬ (k < ssizeMin ∨ k > ssizeMax) := by unfold ssizeMin ssizeMax at *; omega
  let i := if k < 0 then k + b.length else k
  have h : 0 ≤ i ∧ i < b.length := by unfold i; split <;> omega
  have hiNat : i.toNat < b.length := by omega
  have hk : BytesObj.Bytes.bytesSubscriptObj b (.int k) = .ok b[i.toNat] := by
    simp [BytesObj.Bytes.bytesSubscriptObj, BytesObj.Bytes.Obj.index?, hi, ← show i = (if k < 0 then k + b.length else k) from rfl,
      show ¬ (i < 0 ∨ i ≥ b.length) by omega, List.getD, List.getElem?_eq_getElem (show i.toNat < b.length by omega)]
  left; refine ⟨(b[i.toNat] : Int), _, by rw [hk]; rfl, rfl, ?_⟩
  have := h_b0 _ (List.getElem_mem (show i.toNat < b.length by omega))
  omega

/-- contract-strings-bytes:bytes-index-lower. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractStringsBytesBytesIndexLower : Prop :=
  ∀ (b : Seq) (sub : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_sub0 : ∀ _cp ∈ sub, _cp < 256) (h_sub1 : (sub.length : Int) < ssizeMax) (w0 : (do BytesObj.Bytes.bytesContains b (.bytes sub)) = Except.ok true),
    Tharkun.Adapter.RelAgree (· ≥ ·) (do bytesIndex b (.buf sub) none none true) (pure ((0 : Int)) : Py _)

theorem contractStringsBytesBytesIndexLower_proven : ContractStringsBytesBytesIndexLower := by
  intro b sub h_b0 h_b1 h_sub0 h_sub1 w0
  obtain ⟨r, hr, iff⟩ := BytesObj.Bytes.containsSub_proven b sub
  rw [hr] at w0
  obtain ⟨j, hj⟩ := iff.mp (Except.ok.inj w0)
  have he := (findExtreme_proven b sub none none).1
  rw [adjust_default _ (by omega)] at he
  rcases he with ⟨_, hn⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · have := hj.1
    exact False.elim (hn j ⟨by omega, by omega, hj⟩)
  have idx := (findStrBytes_proven b sub none none true h_b0 h_sub0).2.1
  rw [strIndex, ← strFind_eq_any, hi, ite_eq_right (by omega)] at idx
  cases h : bytesIndex b (.buf sub) none none true with
  | error e => rw [h] at idx; cases idx
  | ok v =>
    rw [h] at idx
    have hv : v = i := Option.some.inj idx
    left; refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [BuiltinSeq.objectSize]
    omega

/-- contract-strings-bytes:bytes-index-upper. The hypotheses give exact object invariants, the catalogue
preconditions and any intermediate allocation checks. -/
def ContractStringsBytesBytesIndexUpper : Prop :=
  ∀ (b : Seq) (sub : Seq) (h_b0 : ∀ _cp ∈ b, _cp < 256) (h_b1 : (b.length : Int) < ssizeMax) (h_sub0 : ∀ _cp ∈ sub, _cp < 256) (h_sub1 : (sub.length : Int) < ssizeMax) (w0 : (do BytesObj.Bytes.bytesContains b (.bytes sub)) = Except.ok true),
    Tharkun.Adapter.RelAgree (· ≤ ·) (do bytesIndex b (.buf sub) none none true) (pure (((BuiltinSeq.objectSize (.bytes b)) - (BuiltinSeq.objectSize (.bytes sub)))) : Py _)

theorem contractStringsBytesBytesIndexUpper_proven : ContractStringsBytesBytesIndexUpper := by
  intro b sub h_b0 h_b1 h_sub0 h_sub1 w0
  obtain ⟨r, hr, iff⟩ := BytesObj.Bytes.containsSub_proven b sub
  rw [hr] at w0
  obtain ⟨j, hj⟩ := iff.mp (Except.ok.inj w0)
  have he := (findExtreme_proven b sub none none).1
  rw [adjust_default _ (by omega)] at he
  rcases he with ⟨_, hn⟩ | ⟨i, hi, ⟨_, hb, _⟩, _⟩
  · have := hj.1
    exact False.elim (hn j ⟨by omega, by omega, hj⟩)
  have idx := (findStrBytes_proven b sub none none true h_b0 h_sub0).2.1
  rw [strIndex, ← strFind_eq_any, hi, ite_eq_right (by omega)] at idx
  cases h : bytesIndex b (.buf sub) none none true with
  | error e => rw [h] at idx; cases idx
  | ok v =>
    rw [h] at idx
    have hv : v = i := Option.some.inj idx
    left; refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [BuiltinSeq.objectSize]
    omega

end PyLean.Tharkun
