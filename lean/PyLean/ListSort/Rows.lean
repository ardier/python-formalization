import PyLean.ListSort.Model
import PyLean.ListSort.Perm
import PyLean.ListSort.Bound
import PyLean.ListSort.PreSort
import PyLean.Binary64.FloatSmall
import PyLean.Binary64.Lemmas
import PyLean.Binary64.Props2
import PyLean.ListSort.FalliblePerm2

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

/-- `merge_force_collapse(ms)`, listobject.c:2751-2764, with `merge_at`'s return code: `mergeFn`
performs the data part of `merge_at` and reports `(state, ok)` where `ok = false` is
`merge_at < 0` (a comparison raised, :2650-2651 / :2661 / merge_lo / merge_hi). The C stack is
updated before `merge_at` can fail (:2641-2647: the combined length, the slide when i is third
from last, and `--ms->n`), and on failure `merge_force_collapse` returns -1 immediately
(:2760-2761) without further merges. The returned Bool is success (C returns 0 when true). -/
def forceCollapseC {σ : Type} (mergeFn : Nat → Nat → Nat → σ → σ × Bool) :
    List Slice → σ → List Slice × σ × Bool
  | t :: u :: v :: rest, s =>
    if v.len < t.len then
      let stk' := t :: ⟨v.base, v.len + u.len, v.power⟩ :: rest
      let (s', ok) := mergeFn v.base v.len u.len s
      if ok then forceCollapseC mergeFn stk' s' else (stk', s', false)
    else
      let stk' := ⟨u.base, u.len + t.len, u.power⟩ :: v :: rest
      let (s', ok) := mergeFn u.base u.len t.len s
      if ok then forceCollapseC mergeFn stk' s' else (stk', s', false)
  | [t, u], s =>
    let stk' := [⟨u.base, u.len + t.len, u.power⟩]
    let (s', ok) := mergeFn u.base u.len t.len s
    if ok then forceCollapseC mergeFn stk' s' else (stk', s', false)
  | stk, s => (stk, s, true)
termination_by stk => stk.length

/-- `merge_force_collapse` for every merge function: a stack of at most one run is returned
untouched with success; the first merge is the C choice (:2757-2760), with the stack updated
before the merge and a failed merge (`merge_at < 0`) returning immediately with failure and the
reduced stack; every successful run ends with at most one run (`min stk.length 1`), and any
failure returns 1 <= length < stk.length; with the fallible `mergeAtArrF` (a comparison that may
raise) the array is always a permutation of the input, on success and failure alike. -/
def ForceCollapseSpec : Prop :=
  (∀ {σ : Type} (mergeFn : Nat → Nat → Nat → σ → σ × Bool) (stk : List Slice) (s : σ),
    (stk.length ≤ 1 → forceCollapseC mergeFn stk s = (stk, s, true)) ∧
    (∀ t u v rest, stk = t :: u :: v :: rest →
      (v.len < t.len →
        let stk' := t :: ⟨v.base, v.len + u.len, v.power⟩ :: rest
        let (s', ok) := mergeFn v.base v.len u.len s
        ((ok = true → forceCollapseC mergeFn stk s = forceCollapseC mergeFn stk' s') ∧
         (ok = false → forceCollapseC mergeFn stk s = (stk', s', false)) ∧
         (ok = false → (forceCollapseC mergeFn stk s).1.length = stk.length - 1 ∧
           (forceCollapseC mergeFn stk s).1.length > 1))) ∧
      (¬ v.len < t.len →
        let stk' := ⟨u.base, u.len + t.len, u.power⟩ :: v :: rest
        let (s', ok) := mergeFn u.base u.len t.len s
        ((ok = true → forceCollapseC mergeFn stk s = forceCollapseC mergeFn stk' s') ∧
         (ok = false → forceCollapseC mergeFn stk s = (stk', s', false)) ∧
         (ok = false → (forceCollapseC mergeFn stk s).1.length = stk.length - 1 ∧
           (forceCollapseC mergeFn stk s).1.length > 1)))) ∧
    (∀ t u, stk = [t, u] →
      let stk' := [⟨u.base, u.len + t.len, u.power⟩]
      let (s', ok) := mergeFn u.base u.len t.len s
      ((ok = true → forceCollapseC mergeFn stk s = forceCollapseC mergeFn stk' s') ∧
       (ok = false → forceCollapseC mergeFn stk s = (stk', s', false)))) ∧
    ((forceCollapseC mergeFn stk s).2.2 = true →
      (forceCollapseC mergeFn stk s).1.length = min stk.length 1) ∧
    ((forceCollapseC mergeFn stk s).2.2 = false →
      1 ≤ (forceCollapseC mergeFn stk s).1.length ∧
      (forceCollapseC mergeFn stk s).1.length < stk.length)) ∧
  (∀ (α : Type) (lt : PLt α) (stk : List Slice) (arr : List α) (ms : MS),
    let mergeFn : Nat → Nat → Nat → FRes α → FRes α × Bool := fun b na nb st =>
      let st' := mergeAtArrF lt b na nb st
      (st', st'.2.2.isNone)
    (forceCollapseC mergeFn stk (arr, ms, none)).2.1.1.Perm arr)

theorem forceCollapseC_ok_len {σ : Type} (mf : Nat → Nat → Nat → σ → σ × Bool) :
    ∀ (n : Nat) (stk : List Slice) (s : σ), stk.length ≤ n →
      (forceCollapseC mf stk s).2.2 = true →
      (forceCollapseC mf stk s).1.length = min stk.length 1 := by
  intro n
  induction n with
  | zero => intro stk s h; match stk with | [] => simp [forceCollapseC]
  | succ n ih =>
    intro stk s h hok
    match stk with
    | t :: u :: v :: rest =>
      rw [forceCollapseC] at hok ⊢
      dsimp only at hok ⊢
      by_cases hlt : v.len < t.len
      · simp only [hlt, ite_true] at hok ⊢
        split at hok
        · rename_i hok'
          simp only [hok', ite_true] at hok ⊢
          exact ih _ _ (by simp at h ⊢; omega) hok
        · rename_i hok'
          simp only [hok', Bool.false_eq_true, ite_false] at hok
      · simp only [hlt, ite_false] at hok ⊢
        split at hok
        · rename_i hok'
          simp only [hok', ite_true] at hok ⊢
          exact ih _ _ (by simp at h ⊢; omega) hok
        · rename_i hok'
          simp only [hok', Bool.false_eq_true, ite_false] at hok
    | [t, u] =>
      rw [forceCollapseC] at hok ⊢
      dsimp only at hok ⊢
      split at hok
      · rename_i hok'
        simp only [hok', ite_true] at hok ⊢
        rw [ih _ _ (by simp at h ⊢; omega) hok]; simp
      · rename_i hok'
        simp only [hok', Bool.false_eq_true, ite_false] at hok
    | [t] => simp [forceCollapseC] at hok ⊢
    | [] => simp [forceCollapseC] at hok ⊢

theorem forceCollapseC_fail_bounds {σ : Type} (mf : Nat → Nat → Nat → σ → σ × Bool) :
    ∀ (n : Nat) (stk : List Slice) (s : σ), stk.length ≤ n →
      (forceCollapseC mf stk s).2.2 = false →
      1 ≤ (forceCollapseC mf stk s).1.length ∧
      (forceCollapseC mf stk s).1.length < stk.length := by
  intro n
  induction n with
  | zero => intro stk s h hf; match stk with | [] => simp [forceCollapseC] at hf
  | succ n ih =>
    intro stk s h hf
    match stk with
    | t :: u :: v :: rest =>
      rw [forceCollapseC] at hf ⊢
      dsimp only at hf ⊢
      by_cases hlt : v.len < t.len
      · simp only [hlt, ite_true] at hf ⊢
        split at hf
        · rename_i hok'
          simp only [hok', ite_true] at hf ⊢
          have hlen' : (t :: (⟨v.base, v.len + u.len, v.power⟩ : Slice) :: rest).length ≤ n := by
            simp only [List.length_cons] at h ⊢; omega
          have hb := ih _ _ hlen' hf
          simp only [List.length_cons] at hb ⊢
          omega
        · rename_i hok'
          simp only [hok', Bool.false_eq_true, ite_false] at hf ⊢
          simp at h ⊢
      · simp only [hlt, ite_false] at hf ⊢
        split at hf
        · rename_i hok'
          simp only [hok', ite_true] at hf ⊢
          have hlen' : ((⟨u.base, u.len + t.len, u.power⟩ : Slice) :: v :: rest).length ≤ n := by
            simp only [List.length_cons] at h ⊢; omega
          have hb := ih _ _ hlen' hf
          simp only [List.length_cons] at hb ⊢
          omega
        · rename_i hok'
          simp only [hok', Bool.false_eq_true, ite_false] at hf ⊢
          simp at h ⊢
    | [t, u] =>
      rw [forceCollapseC] at hf ⊢
      dsimp only at hf ⊢
      split at hf
      · rename_i hok'
        simp only [hok', ite_true] at hf ⊢
        simp [forceCollapseC] at hf
      · rename_i hok'
        simp only [hok', Bool.false_eq_true, ite_false] at hf ⊢
        simp at h ⊢
    | [t] => simp [forceCollapseC] at hf
    | [] => simp [forceCollapseC] at hf

theorem forceCollapseC_perm {α : Type} (lt : PLt α) :
    ∀ (n : Nat) (stk : List Slice) (st : FRes α), stk.length ≤ n →
      let mf : Nat → Nat → Nat → FRes α → FRes α × Bool := fun b na nb st =>
        let st' := mergeAtArrF lt b na nb st
        (st', st'.2.2.isNone)
      (forceCollapseC mf stk st).2.1.1.Perm st.1 := by
  intro n
  induction n with
  | zero => intro stk st h; match stk with | [] => simp [forceCollapseC]
  | succ n ih =>
    intro stk st h
    match stk with
    | t :: u :: v :: rest =>
      simp only [forceCollapseC]
      split
      · split
        · rename_i hok
          have hlen' : (t :: (⟨v.base, v.len + u.len, v.power⟩ : Slice) :: rest).length ≤ n := by
            simp only [List.length_cons] at h ⊢; omega
          have hperm := ih _ (mergeAtArrF lt v.base v.len u.len st) hlen'
          exact hperm.trans (mergeAtArrF_perm lt v.base v.len u.len st)
        · exact mergeAtArrF_perm lt v.base v.len u.len st
      · split
        · rename_i hok
          have hlen' : ((⟨u.base, u.len + t.len, u.power⟩ : Slice) :: v :: rest).length ≤ n := by
            simp only [List.length_cons] at h ⊢; omega
          have hperm := ih _ (mergeAtArrF lt u.base u.len t.len st) hlen'
          exact hperm.trans (mergeAtArrF_perm lt u.base u.len t.len st)
        · exact mergeAtArrF_perm lt u.base u.len t.len st
    | [t, u] =>
      simp only [forceCollapseC]
      split
      · rename_i hok
        have hlen' : ([⟨u.base, u.len + t.len, u.power⟩] : List Slice).length ≤ n := by
          simp only [List.length_cons, List.length_nil] at h ⊢; omega
        have hperm := ih _ (mergeAtArrF lt u.base u.len t.len st) hlen'
        simpa only [forceCollapseC] using
          hperm.trans (mergeAtArrF_perm lt u.base u.len t.len st)
      · exact mergeAtArrF_perm lt u.base u.len t.len st
    | [t] => simp [forceCollapseC]
    | [] => simp [forceCollapseC]

theorem forceCollapseSpec_proven : ForceCollapseSpec := by
  refine ⟨?_, ?_⟩
  · intro σ mf stk s
    refine ⟨?_, ?_, ?_, forceCollapseC_ok_len mf stk.length stk s (Nat.le_refl _),
      forceCollapseC_fail_bounds mf stk.length stk s (Nat.le_refl _)⟩
    · intro h
      match stk with
      | [] => simp [forceCollapseC]
      | [t] => simp [forceCollapseC]
      | t :: u :: v :: rest => simp at h
    · intro t u v rest hstk
      subst hstk
      constructor
      · intro hlt
        rcases hM : mf v.base v.len u.len s with ⟨s', ok⟩
        constructor
        · intro hok
          simp [forceCollapseC, hlt, hM, hok]
        · constructor
          · intro hok
            simp [forceCollapseC, hlt, hM, hok]
          · intro hok
            simp [forceCollapseC, hlt, hM, hok]
      · intro hge
        rcases hM : mf u.base u.len t.len s with ⟨s', ok⟩
        constructor
        · intro hok
          simp [forceCollapseC, hge, hM, hok]
        · constructor
          · intro hok
            simp [forceCollapseC, hge, hM, hok]
          · intro hok
            simp [forceCollapseC, hge, hM, hok]
    · intro t u hstk
      subst hstk
      rcases hM : mf u.base u.len t.len s with ⟨s', ok⟩
      constructor
      · intro hok
        simp [forceCollapseC, hM, hok]
      · intro hok
        simp [forceCollapseC, hM, hok]
  · intro α lt stk arr ms
    exact forceCollapseC_perm lt stk.length stk (arr, ms, none) (Nat.le_refl _)

end PyLean.ListSort
