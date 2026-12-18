import PyLean.ListSort.Model
import PyLean.ListSort.Perm
import PyLean.ListSort.Bound
import PyLean.ListSort.PreSort
import PyLean.Binary64.FloatSmall
import PyLean.Binary64.Lemmas
import PyLean.Binary64.Props2

/-!
The remaining `Objects/listobject.c` rows of CPython 3.15.2: `merge_force_collapse`
(:2751-2764) and `unsafe_float_compare` (:2885-2896).
-/

namespace PyLean.ListSort

open PyLean

/-- `unsafe_float_compare(v, w, ms)`, listobject.c:2885-2896: for exact floats, the C double
`PyFloat_AS_DOUBLE(v) < PyFloat_AS_DOUBLE(w)` (`F64.lt`), which is `float_richcompare`'s `<`
(`ieeeRel .lt`) for every pair of floats, NaNs and infinities included. -/
def unsafeFloatCompare (v w : PyLean.Binary64.F64) : Bool :=
  PyLean.Binary64.F64.lt v w

def UnsafeFloatCompareSpec : Prop :=
  ∀ v w : PyLean.Binary64.F64,
    unsafeFloatCompare v w = PyLean.Binary64.F64.lt v w ∧
    unsafeFloatCompare v w = PyLean.Binary64.ieeeRel .lt v w ∧
    PyLean.Binary64.float_richcompare v (.float w) .lt = some (unsafeFloatCompare v w) ∧
    (v.isNaN = true → unsafeFloatCompare v w = false) ∧
    (w.isNaN = true → unsafeFloatCompare v w = false) ∧
    (v.isFinite = true → w.isFinite = true →
      unsafeFloatCompare v w = decide (v.toRat < w.toRat)) ∧
    (v.isInf = true → w.isFinite = true → unsafeFloatCompare v w = v.sign) ∧
    (v.isFinite = true → w.isInf = true → unsafeFloatCompare v w = !w.sign)

theorem unsafeFloatCompareSpec_proven : UnsafeFloatCompareSpec := by
  intro v w
  have hlt : PyLean.Binary64.F64.lt v w = PyLean.Binary64.extLt v w :=
    PyLean.Binary64.lt_ext v w
  have hrich := (PyLean.Binary64.floatCompareFloats_proven).1 v w .lt
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [unsafeFloatCompare, PyLean.Binary64.ieeeRel, hlt]
  · rw [hrich]
    simp [unsafeFloatCompare, PyLean.Binary64.ieeeRel, hlt]
  · intro hv
    simp [unsafeFloatCompare, PyLean.Binary64.F64.lt, hv]
  · intro hw
    simp [unsafeFloatCompare, PyLean.Binary64.F64.lt, hw]
  · intro hv hw
    simp [unsafeFloatCompare, PyLean.Binary64.F64.lt, hv, hw,
      PyLean.Binary64.F64.isNaN_false_of_finite hv, PyLean.Binary64.F64.isInf_false_of_finite hv,
      PyLean.Binary64.F64.isNaN_false_of_finite hw, PyLean.Binary64.F64.isInf_false_of_finite hw]
  · intro hv hw
    simp [unsafeFloatCompare, PyLean.Binary64.F64.lt, hv, hw,
      PyLean.Binary64.not_nan_of_inf hv, PyLean.Binary64.F64.isNaN_false_of_finite hw,
      PyLean.Binary64.F64.isInf_false_of_finite hw]
  · intro hv hw
    simp [unsafeFloatCompare, PyLean.Binary64.F64.lt, hv, hw,
      PyLean.Binary64.F64.isNaN_false_of_finite hv, PyLean.Binary64.F64.isInf_false_of_finite hv,
      PyLean.Binary64.not_nan_of_inf hw]

/-- `merge_force_collapse(ms)`, listobject.c:2751-2764, for every merge function (the data part of
`merge_at`): the pending stack is reduced to at most one run (`min n 1`, the loop `while
ms->n > 1`), a stack of at most one run is returned untouched, the first merge is the C choice
`:2757-2760` (`n = ms->n - 2`; with three or more runs, if `p[n-1].len < p[n+1].len` then
`--n`, i.e. merge the top two runs u and v when v is shorter than the third-from-top t, else merge
t and u), and with `mergeAtArr` every merge keeps the array a permutation of the input. -/
def ForceCollapseSpec : Prop :=
  (∀ {σ : Type} (mergeFn : Nat → Nat → Nat → σ → σ) (stk : List Slice) (s : σ),
    (forceCollapse mergeFn stk s).1.length = min stk.length 1 ∧
    (stk.length ≤ 1 → forceCollapse mergeFn stk s = (stk, s)) ∧
    (∀ t u v rest, stk = t :: u :: v :: rest →
      (v.len < t.len → forceCollapse mergeFn stk s =
        forceCollapse mergeFn (t :: ⟨v.base, v.len + u.len, v.power⟩ :: rest)
          (mergeFn v.base v.len u.len s)) ∧
      (¬ v.len < t.len → forceCollapse mergeFn stk s =
        forceCollapse mergeFn (⟨u.base, u.len + t.len, u.power⟩ :: v :: rest)
          (mergeFn u.base u.len t.len s))) ∧
    (∀ t u, stk = [t, u] → forceCollapse mergeFn stk s =
      forceCollapse mergeFn [⟨u.base, u.len + t.len, u.power⟩] (mergeFn u.base u.len t.len s))) ∧
  (∀ (α : Type) (lt : α → α → Bool) (stk : List Slice) (arr : List α) (ms : MS),
    ((forceCollapse (fun b na nb (st : List α × MS) => mergeAtArr lt b na nb st) stk
      (arr, ms)).2.1).Perm arr)

theorem forceCollapseSpec_proven : ForceCollapseSpec := by
  refine ⟨?_, ?_⟩
  · intro σ mergeFn stk s
    refine ⟨forceCollapse_len mergeFn stk.length stk s (Nat.le_refl _), ?_, ?_, ?_⟩
    · intro h
      match stk with
      | [] => simp [forceCollapse]
      | [t] => simp [forceCollapse]
      | t :: u :: v :: rest => simp at h
    · intro t u v rest hstk
      subst hstk
      rw [forceCollapse]
      split <;> constructor
      · intro _; rfl
      · intro h; exact absurd h (by simp_all)
      · intro h; exact absurd h (by simp_all)
      · intro _; rfl
    · intro t u hstk
      subst hstk
      rw [forceCollapse]
  · intro α lt stk arr ms
    exact forceCollapse_pres (mergeAtArr lt) (fun s => s.1.Perm arr)
      (fun b na nb s hs => (mergeAtArr_perm lt b na nb s).trans hs)
      stk.length stk (arr, ms) (Nat.le_refl _) (List.Perm.refl _)

end PyLean.ListSort
