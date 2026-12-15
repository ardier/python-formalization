import PyLean.BuiltinCmp.Model
namespace PyLean.BuiltinCmp
open LongObj CoreLibs.CollAbc StrSearch

theorem better_eq (high : Bool) (x y : Int) :
    better high x y = if high then decide (y < x) else decide (x < y) := by
  unfold better
  rw [longRichcompareExact_proven.1 0 1 x y _ (by simp)]
  cases high <;> rfl

theorem scan_spec (high : Bool) (x : Int) (xs : List Int) :
    scan high x xs ∈ x :: xs ∧
    ∀ z ∈ x :: xs, if high then z ≤ scan high x xs else scan high x xs ≤ z := by
  induction xs generalizing x with
  | nil => simp [scan]
  | cons y ys ih =>
    rw [scan, better_eq]
    split
    · have h := ih y
      simp only [List.mem_cons, forall_eq_or_imp] at h ⊢
      cases high <;> simp_all <;> grind
    · have h := ih x
      simp only [List.mem_cons, forall_eq_or_imp] at h ⊢
      cases high <;> simp_all <;> grind

def Extrema : Prop :=
  (∀ x y, maximum x y [] = max x y) ∧
  (∀ high, extreme high [] = .error (.valueError
    (if high then "max() iterable argument is empty" else "min() iterable argument is empty"))) ∧
  ∀ high x xs, ∃ v, extreme high (x :: xs) = .ok v ∧ v ∈ x :: xs ∧
    ∀ z ∈ x :: xs, if high then z ≤ v else v ≤ z

theorem extrema_proven : Extrema := by
  refine ⟨?_, fun high => by cases high <;> rfl, fun high x xs => ⟨_, rfl, scan_spec high x xs⟩⟩
  intro x y
  simp only [maximum, scan, better_eq, ↓reduceIte, decide_eq_true_eq]
  split <;> omega

theorem mem_eq {α : Type} [DecidableEq α] (E : EqOps α)
    (h : ∀ a b, E.same a b = .ok (decide (a = b))) (xs : List α) (x : α) :
    listContains E x xs = .ok (decide (x ∈ xs)) := by
  induction xs with
  | nil => simp [listContains]
  | cons y ys ih =>
    by_cases he : y = x
    · subst y; simp [listContains, h, bind, Except.bind, pure, Except.pure]
    · simp [listContains, h, he, Ne.symm he, bind, Except.bind, ih]

def Membership : Prop :=
  ∀ (α : Type) [DecidableEq α] (xs : List α) (x : α),
    member xs x = .ok (decide (x ∈ xs)) ∧
    ∀ same : α → α → Bool, (∀ a b, same a b → a = b) →
      listContains ⟨same, fun a b => .ok (decide (a = b))⟩ x xs = member xs x

theorem membership_proven : Membership := by
  intro α inst xs x
  have hm : member xs x = .ok (decide (x ∈ xs)) := mem_eq _ (by intros; rfl) xs x
  refine ⟨hm, fun same hs => ?_⟩
  rw [hm]
  apply mem_eq
  intro a b
  simp only [EqOps.same]
  split
  · rw [hs a b (by assumption)]; simp [pure, Except.pure]
  · rfl

def TextMembership : Prop :=
  ∀ s sub : Seq, (s.length : Int) ≤ ssizeMax →
    contains s sub = decide (strFind s sub none none true ≥ 0) ∧
    (contains s sub = true ↔ ∃ i, InRange s sub 0 s.length i)

theorem textMembership_proven : TextMembership := by
  intro s sub hs
  have he : contains s sub = decide (strFind s sub none none true ≥ 0) := by
    rw [contains, strFind_eq_any, anyFindSlice, adjust_default _ hs]
    simp only [Int.sub_zero, window_full', Int.ofNat_lt, ↓reduceIte]
    split
    · decide
    split
    · decide
    split
    · have h := anyFindSlice_cases s sub (argStart none) (argEnd none) true
      rw [anyFindSlice, adjust_default _ hs] at h
      simp_all only [Int.sub_zero, window_full', Int.ofNat_lt, ↓reduceIte, Int.zero_add]
      split <;> simp_all <;> omega
    · rw [stringlibFind_eq (by omega)]
      cases findL sub s <;> simp [optOff]
  refine ⟨he, ?_⟩
  rw [he, decide_eq_true_eq]
  have h := (findExtreme_proven s sub none none).1
  rw [adjust_default _ hs] at h
  rcases h with ⟨hf, hn⟩ | ⟨i, hf, hi, _⟩
  · simp [hf, hn]
  · exact ⟨fun _ => ⟨i, hi⟩, fun _ => by omega⟩
end PyLean.BuiltinCmp
