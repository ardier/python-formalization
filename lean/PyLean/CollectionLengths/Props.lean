import PyLean.TypedSort
import PyLean.ListSort.FalliblePerm2
import PyLean.ListSort.FallibleSort
import PyLean.DictSet.Getnewargs315
import PyLean.DictSet.SetAlgebra

/-! Length observations for the LP64 CPython 3.15.2 models. The bounds are
sufficient conditions for the component models' allocation checks. They do
not assume that a physical allocation can never fail. -/

namespace PyLean.CollectionLengths
open BytesObj.Seq ListSort DictSet

/-- builtin_sorted (Python/bltinmodule.c:2745-2773), one positional argument.
PySequence_List (Objects/abstract.c:2081-2101) on an exact list, followed by
list_sort_impl (Objects/listobject.c:1263-1299, :2965-3229). No mutation.
Discard the private copy on failure, including partial sorts. -/
def sorted {α : Type} (lt : PLt α) (xs : List α) : Py (List α) := do
  let fresh ← listExtendFast LObj.empty xs
  match listSortImplF lt fresh.items false with
  | (_, some e) => .error e
  | (ys, none) => .ok ys

def SortedResult : Prop :=
  ∀ (α : Type) (lt : PLt α) (xs : List α),
    (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8 →
    (listSortImplF lt xs false).1.Perm xs ∧
    sorted lt xs = match listSortImplF lt xs false with
      | (_, some e) => .error e
      | (ys, none) => .ok ys

theorem sortedResult_proven : SortedResult := by
  intro α lt xs h
  refine ⟨sortPermOnError_proven α lt xs false, ?_⟩
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [sorted, listExtendFast, ite_eq_right (by simp), ite_eq_left (by rfl),
      listPreallocateExact, ite_eq_left h]
    rfl

theorem pure_sort {α : Type} (f : α → α → Bool) (xs : List α) :
    (listSortImplF (pureLt f) xs false).2 = none := by
  simp [listSortImplF, listSortCntF_pure]

/-- set_table_resize (Objects/setobject.c:483-563) doubles while the current
capacity is at most m. Includes the 8-entry inline case. -/
private theorem capacity (m f n : Nat) : setNewSize m f n ≤ max n (m * 2) := by
  induction f generalizing n with
  | zero => exact Nat.le_max_left _ _
  | succ f ih =>
    rw [setNewSize]
    split
    · have h := ih (n * 2)
      rw [Nat.shiftLeft_eq]
      simp only [Nat.pow_one]
      omega
    · omega

private theorem fits (m : Nat) (h : m < 2^58) : ¬ SetResizeRefused m := by
  have hc := capacity m 64 PySet_MINSIZE
  unfold PySet_MINSIZE at hc
  unfold SetResizeRefused PySet_MINSIZE
  omega

/-- set_copy_impl (Objects/setobject.c:1570-1602). The empty receiver
requests twice the live count at :828-898. The generic merge theorem also
allows an insertion resize at :324-326. Both fit under the same test. -/
def SetCopyLength : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (hf : K → Int) (eqv : K → K → Bool),
    HonestSet P hf eqv → ∀ so, SetWF hf eqv so → so.peers = [] → so.used * 2 < 2^58 →
      ∃ r, setCopy P (so.ident + 1) so = (.ok r, so) ∧ r.used = so.used ∧
        (setEntries r).Perm (setEntries so)

theorem setCopyLength_proven : SetCopyLength := by
  intro K inst P hf eqv H so w hp room
  rcases setCopyRefines_proven K P hf eqv H so (so.ident + 1) w hp (by omega) with
      ⟨_, _, fail⟩ | ⟨r, hr, wr, perm, _⟩
  · rcases fail with fail | ⟨n, hn, fail⟩
    · exact (fits _ (by omega) fail).elim
    · unfold SetTooBig at fail
      exact (fits _ (by unfold setGrowMin; split <;> omega) fail).elim
  · exact ⟨r, hr, wr.used.trans (perm.length_eq.trans w.used.symm), perm⟩

section
variable {K V : Type} [DecidableEq K] {P : Proto K (PyDict K V)} {hf : K → Int}
  {eqv : K → K → Bool}

/-- calculate_log2_keysize, estimate_log2_keysize and GROWTH_RATE
(Objects/dictobject.c:584-628). Only a 64-bit shift is refused by dictResize. -/
private theorem logFits (n : Nat) (h : n ≤ 2^63) : calculateLog2Keysize n < 64 := by
  unfold calculateLog2Keysize PyDict_MINSIZE bitLength
  split
  · omega
  · rename_i hn
    apply Nat.lt_of_not_ge
    intro hbad
    have hl := Nat.log2_self_le hn
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show 63 ≤ Nat.log2 (max n 8 - 1) by omega)
    omega

private theorem mergeOK (H : Honest P hf eqv) (a b : PyDict K V)
    (ha : DictInv hf eqv P.isStr a) (hb : DictInv hf eqv P.isStr b)
    (ne : b.ident ≠ a.ident) (room : (a.used + b.used) * 3 ≤ 2^63) :
    ∃ r, dictDictMerge P b 1 a = (.ok (), r) := by
  rcases dictDictMerge_spec H a b ha hb ne with ⟨s, he, reason⟩ | ⟨r, hr, _⟩
  · have hs := dictDictMerge_err_used H a b ha hb _ _ he
    rcases reason with h | h
    · exact (Nat.not_le_of_lt (logFits (growthRate s.used) (by unfold growthRate; omega)) h).elim
    · unfold estimateLog2Keysize at h
      exact (Nat.not_le_of_lt (logFits _ (by omega)) h).elim
  · exact ⟨r, hr⟩

/-- copy_lock_held_untracked (Objects/dictobject.c:4444-4545).
A sparse combined table merges into a fresh empty table. -/
private theorem copyOK (H : Honest P hf eqv) (d : PyDict K V)
    (hd : DictInv hf eqv P.isStr d) (id : Nat) (ne : id ≠ d.ident) (room : d.used * 3 ≤ 2^63) :
    ∃ c, copyLockHeldUntracked P d id false true (.dict d) = .ok c ∧
      DictInv hf eqv P.isStr c ∧ dictAssoc c = dictAssoc d ∧ c.ident = id := by
  rcases copy_refines H d hd id false (.dict d) ne with he | ⟨c, hc, wc, ac, ic, _⟩
  · obtain ⟨k, hb, _⟩ := hd.wf
    obtain ⟨r, hr⟩ := mergeOK H { ident := id, nextId := d.nextId, frozen := false } d
      (dictInv_fresh _ _ _) hd (Ne.symm ne) (by simpa using room)
    simp [copyLockHeldUntracked, hb, dictMerge, hr] at he
    split at he <;> first | contradiction | (split at he <;> contradiction)
  · exact ⟨c, hc, wc, ac, ic⟩

omit [DecidableEq K] in
private theorem updateSize (eqv : K → K → Bool) (l : List (K × V)) (es : List (K × V × Int)) :
    (assocUpdateFrom eqv l es).length ≤ l.length + es.length := by
  induction es generalizing l with
  | nil => simp [assocUpdateFrom]
  | cons x rest ih =>
    obtain ⟨k, v, h⟩ := x
    simp only [assocUpdateFrom, List.length_cons]
    have := ih (assocSet eqv l k v)
    have := assocSet_length_le (eqv := eqv) l k v
    omega

/-- _PyDict_Or (Objects/dictobject.c:5150-5166). Exact dicts take the table
route in dict_update_arg (:3990-4005), so NotImplemented is unreachable. -/
def union (P : Proto K (PyDict K V)) (a b : PyDict K V) : Py (PyDict K V) := do
  let some r ← pyDictOr P true true a (a.ident + b.ident + 1) true (.dict a) (.exact b)
    | .error .modelFuel
  return r

end

def DictCopyLength : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ d, DictInv hf eqv P.isStr d → d.frozen = false → d.used * 3 ≤ 2^63 →
      ∃ c, dictCopyImpl P d (d.ident + 1) true (.dict d) = .ok c ∧ c.used = d.used ∧
        dictAssoc c = dictAssoc d

theorem dictCopyLength_proven : DictCopyLength := by
  intro K V inst P hf eqv H d hd hm room
  obtain ⟨c, hc, wc, ac, _⟩ := copyOK H d hd (d.ident + 1) (by omega) room
  refine ⟨c, by simp [dictCopyImpl, pyDictCopyC, hm, hc], ?_, ac⟩
  rw [← dictInv_assoc_length wc, ac, dictInv_assoc_length hd]

def UnionLength : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ a b, DictInv hf eqv P.isStr a → DictInv hf eqv P.isStr b →
      a.frozen = false → (a.used + b.used) * 3 ≤ 2^63 →
      ∃ r, union P a b = .ok r ∧ r.used ≤ a.used + b.used ∧
        dictAssoc r = assocUpdateFrom eqv (dictAssoc a) (dictItems b)

theorem unionLength_proven : UnionLength := by
  intro K V inst P hf eqv H a b ha hb hm room
  let id := a.ident + b.ident + 1
  obtain ⟨c, hc, wc, ac, ic⟩ := copyOK H a ha id (by unfold id; omega) (by omega)
  have size : c.used = a.used := by rw [← dictInv_assoc_length wc, ac, dictInv_assoc_length ha]
  obtain ⟨r, hr⟩ := mergeOK H c b wc hb (by unfold id at ic; omega) (by omega)
  rcases orRefines_proven K V P hf eqv H a b ha hb id (.dict a) (by unfold id; omega)
      (by unfold id; omega) with he | ⟨d, hd, wd, _, _, ad, _⟩
  · have eq : dictUpdateArg P (.exact b) c = dictDictMerge P b 1 c := rfl
    simp [pyDictOr, anydictCopyUntracked, hm, hc, eq, hr] at he
  · refine ⟨d, ?_, ?_, ad⟩
    · unfold id at hd
      simp only [union, hd, bind, Except.bind, pure, Except.pure]
    · obtain ⟨k, hk, _, hu⟩ := hb.wf
      rw [← dictInv_assoc_length wd, ad]
      have h := updateSize eqv (dictAssoc a) (dictItems b)
      have len : (dictItems b).length = b.used := by rw [dictItems_spec b k hk, List.length_map, ← hu]
      rw [dictInv_assoc_length ha, len] at h
      exact h

end PyLean.CollectionLengths
