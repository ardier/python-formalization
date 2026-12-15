import PyLean.BuiltinSeq
import PyLean.UnicodeObj.ObjectKinds

namespace PyLean.TypedSort
open UnicodeObj ListSort

/-- list_sort_impl, Objects/listobject.c:2965-3229, no key, reverse false.
Both the single-byte fast path and rich comparison order exact str by code
point (unicodeobject.c:10960-11073). Attaching membership proofs only narrows
the comparator domain to objects present in the input. -/
def textSort (xs : List Str) : List Str :=
  (listSort (fun a b => decide (unicodeCompare a.val b.val < 0)) xs.attach).map Subtype.val

theorem trans {a b c : Str} (ab : unicodeCompare a b < 0) (bc : unicodeCompare b c < 0) :
    unicodeCompare a c < 0 := by
  induction a generalizing b c with
  | nil =>
    cases c with
    | nil => cases b <;> simp [unicodeCompare] at bc
    | cons => simp [unicodeCompare]
  | cons x xs ih =>
    cases b with
    | nil => simp [unicodeCompare] at ab
    | cons y ys =>
      cases c with
      | nil => simp [unicodeCompare] at bc
      | cons z zs =>
        simp only [unicodeCompare] at ab bc ⊢
        split at ab <;> split at bc <;> split <;>
          first | exact ih ab bc | (repeat split at * <;> omega) | omega

/-- The order on any one input is represented by integer ranks. This is a
proof device only. The comparison used by textSort reads the two strings. -/
def rank (xs : List Str) (s : Str) : Int :=
  (xs.filter fun x => decide (unicodeCompare x s < 0)).length

theorem rank_mono (xs : List Str) {a b : Str} (h : unicodeCompare a b < 0) :
    rank xs a ≤ rank xs b ∧ (a ∈ xs → rank xs a < rank xs b) := by
  unfold rank
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    have self := (compareOrder_proven a a).2.mpr rfl
    simp only [List.mem_cons, decide_eq_true_eq]
    split <;> split <;> try simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
    · refine ⟨by omega, ?_⟩
      rintro (rfl | mem)
      · omega
      · have := ih.2 mem; omega
    · exact absurd (trans (by assumption) h) (by assumption)
    · omega
    · refine ⟨by omega, ?_⟩
      rintro (rfl | mem)
      · omega
      · exact ih.2 mem

theorem rank_exact (xs : List Str) (a b : {x // x ∈ xs}) :
    unicodeCompare a.val b.val < 0 ↔ rank xs a.val < rank xs b.val := by
  refine ⟨fun h => (rank_mono xs h).2 a.property, ?_⟩
  intro lt
  have cmp := compareOrder_proven a.val b.val
  by_cases eq : unicodeCompare a.val b.val = 0
  · rw [cmp.2.mp eq] at lt; omega
  by_cases rev : unicodeCompare b.val a.val < 0
  · have := (rank_mono xs rev).1; omega
  omega

def TextOrder : Prop :=
  ∀ xs : List Str, (textSort xs).Pairwise (fun a b => unicodeCompare a b ≤ 0) ∧ (textSort xs).Perm xs

theorem textOrder_proven : TextOrder := by
  intro xs
  let k := fun x : {x // x ∈ xs} => rank xs x.val
  have eq : (fun a b : {x // x ∈ xs} => decide (unicodeCompare a.val b.val < 0)) = ltOf k := by
    funext a b; simp [ltOf, k, rank_exact xs a b]
  obtain ⟨sorted, perm, _⟩ := sortIsStableSort_proven _ k xs.attach
  unfold textSort
  rw [eq, List.pairwise_map]
  refine ⟨sorted.imp ?_, by simpa using perm.map Subtype.val⟩
  intro a b le
  have rev : ¬ unicodeCompare b.val a.val < 0 := fun h => (Int.not_lt.mpr le) ((rank_exact xs b a).mp h)
  have := (compareOrder_proven a.val b.val).1
  omega
end PyLean.TypedSort
