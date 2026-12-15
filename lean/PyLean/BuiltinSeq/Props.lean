import PyLean.BuiltinSeq.Model

namespace PyLean.BuiltinSeq
open PyLean LongObj BytesObj.Seq UnicodeObj

def LenExact : Prop :=
  (∀ b : List Nat, (b.length : Int) ≤ ssizeMax → builtinLen (.bytes b) = b.length) ∧
  (∀ s : Str, (s.length : Int) ≤ ssizeMax → builtinLen (.str s) = s.length) ∧
  (∀ xs : List Int, (xs.length : Int) ≤ ssizeMax → builtinLen (.list xs) = xs.length)

theorem lenExact_proven : LenExact := by
  unfold LenExact
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro x h
    simp only [builtinLen, objectSize, listLength]
    unfold ssizeMax at h
    rw [fromCInt_spec (by omega), Long.toInt_ofInt]

def AbsExact : Prop := ∀ n : Int, builtinAbs n = n.natAbs

theorem absExact_proven : AbsExact := by
  intro n
  simp only [builtinAbs, numberAbsolute, longAbs_spec, Long.toInt_ofInt]

/-- Allocation checks use the even-rounded capacity of list_preallocate_exact. -/
def SortedExact : Prop :=
  ∀ xs : List Int, (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8 →
    builtinSorted xs = .ok (ListSort.listSort (fun a b => decide (a < b)) xs) ∧
    ∃ ys, builtinSorted xs = .ok ys ∧ ys.Pairwise (· ≤ ·) ∧ ys.Perm xs

theorem sequence_ok (xs : List Int) (h : (((xs.length : Int) + 1) / 2) * 2 ≤ ssizeMax / 8) :
    ∃ out, sequenceList xs = .ok out ∧ out.items = xs := by
  cases xs with
  | nil => exact ⟨LObj.empty, rfl, rfl⟩
  | cons a t =>
    have ok : listPreallocateExact (a :: t).length =
        .ok ((((a :: t).length : Int) + 1) / 2 * 2) := by
      unfold listPreallocateExact
      exact ite_eq_left h
    unfold sequenceList
    rw [listExtendFast, ite_eq_right (by simp), ite_eq_left (by rfl), ok]
    exact ⟨_, rfl, rfl⟩

theorem sortedExact_proven : SortedExact := by
  intro xs h
  obtain ⟨out, he, hv⟩ := sequence_ok xs h
  have hs : builtinSorted xs = .ok (ListSort.listSort (fun a b => decide (a < b)) xs) := by
    simp only [builtinSorted, he, bind, Except.bind, hv, pure, Except.pure]
  exact ⟨hs, _, hs, (ListSort.intSortStable_proven xs).1, (ListSort.intSortStable_proven xs).2.1⟩

theorem collect_ok {α : Type} (xs : List α) :
    collect (xs.map (fun x => .ok (some x)) ++ [.ok none]) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.cons_append, collect, ih]; rfl

def ReversedExact : Prop :=
  ∀ (α : Type) (xs : List α), (xs.length : Int) ≤ ssizeMax → collectReverse xs = .ok xs.reverse

theorem reversedExact_proven : ReversedExact := by
  intro α xs h
  rw [collectReverse, (listIterYields_proven α xs h).2, collect_ok]

def JoinExact : Prop :=
  ∀ (sep : Str) (xs : List Str), (joinSize sep.length 0 (xs.map JItem.exact) : Int) ≤ ssizeMax →
    builtinJoin sep xs = .ok (sep.intercalate xs)

theorem joinExact_proven : JoinExact := by
  intro sep xs h
  cases xs with
  | nil => rfl
  | cons s t =>
    cases t with
    | nil => simp [builtinJoin, pyUnicodeJoin, sequenceFast, joinArray, bind, Except.bind]
    | cons u t =>
      obtain ⟨m, hm⟩ := joinSpec_proven.2.2.2.1 sep ((s :: u :: t).map JItem.exact)
        (by simp) (by simp [JItem.isStr]) h
      have ht : ((s :: u :: t).map JItem.exact).map JItem.text = s :: u :: t := by
        simp [List.map_map, Function.comp_def, JItem.text]
      simp only [builtinJoin, pyUnicodeJoin, sequenceFast, bind, Except.bind, hm, ht]
end PyLean.BuiltinSeq
