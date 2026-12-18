import PyLean.RangeSlice.Spec
import PyLean.RangeSlice.Model

/-!
The remaining `Objects/rangeobject.c` rows of CPython 3.15.2: `range_item`
(:405-416) and `range_repr` (:698-717). -/

namespace PyLean.RangeSlice

open PyLean

/-- **`range_item` (`sq_item`).** For every well-formed range and every `Py_ssize_t`
`i` (`ssizeMin <= i <= ssizeMax`), `range_item` is `compute_range_item` of the exact
int `i`: it answers `computeItem` at `i` (or `L + i` for negative `i`) inside
`-L <= i < L`, and `IndexError('range object index out of range')` otherwise. -/
def RangeItemSpec : Prop :=
  ∀ (r : Range) (i : Int), r.WF → ssizeMin ≤ i ∧ i ≤ ssizeMax →
    rangeItem r i = computeRangeItem r i ∧
    rangeItem r i =
      let j := if i < 0 then r.length + i else i
      if j < 0 ∨ j ≥ r.length then .error (.indexError "range object index out of range")
      else .ok (if r.step = 1 then r.start + j else r.start + j * r.step)

theorem rangeItemSpec_proven : RangeItemSpec := by
  intro r i _ _
  constructor
  · rfl
  · unfold rangeItem pyLongFromSsize computeRangeItem computeItem
    rfl

/-- `range(5)[2] == 2` and `range(5)[7]` raises `IndexError` through `range_item`. -/
theorem rangeItem_example :
    rangeItem (range1 5) 2 = .ok 2 ∧
    rangeItem (range1 5) 7 = .error (.indexError "range object index out of range") := by
  decide

/-- **`range_repr`.** For every well-formed range: `repr` formats `range(start, stop)`
when `step == 1` and `range(start, stop, step)` otherwise, rendering each int field in
decimal; a field with more than 4300 digits (the default int/str digit limit) raises
`ValueError` with CPython's message, the first such field in evaluation order (start,
then stop, then step only when it is printed) being the one reported. -/
def RangeReprSpec : Prop :=
  ∀ (r : Range), r.WF →
    rangeRepr r =
      if intStrTooLong r.start then .error intStrLimitError
      else if intStrTooLong r.stop then .error intStrLimitError
      else if r.step ≠ 1 ∧ intStrTooLong r.step then .error intStrLimitError
      else if r.step = 1 then .ok ("range(" ++ toString r.start ++ ", " ++ toString r.stop ++ ")")
      else .ok ("range(" ++ toString r.start ++ ", " ++ toString r.stop ++ ", " ++ toString r.step ++ ")")

theorem clampSsize_eq_one_iff (x : Int) : clampSsize x = 1 ↔ x = 1 := by
  unfold clampSsize
  split
  · rename_i h
    constructor
    · intro hh; exact absurd hh (by unfold ssizeMin; decide)
    · intro hx; subst hx; exact absurd h (by unfold ssizeMin; decide)
  · rename_i h1
    split
    · rename_i h2
      constructor
      · intro hh; exact absurd hh (by unfold ssizeMax; decide)
      · intro hx; subst hx; exact absurd h2 (by unfold ssizeMax; decide)
    · exact Iff.rfl

theorem intDecimalString_tooLong (n : Int) (h : intStrTooLong n = true) :
    intDecimalString n = .error intStrLimitError := by
  simp [intDecimalString, h]

theorem intDecimalString_ok (n : Int) (h : intStrTooLong n = false) :
    intDecimalString n = .ok (toString n) := by
  simp [intDecimalString, h]

theorem rangeReprSpec_proven : RangeReprSpec := by
  intro r _
  obtain ⟨start, stop, step, len⟩ := r
  by_cases hs : step = 1
  · subst hs
    unfold rangeRepr
    have hc : clampSsize 1 = 1 := by unfold clampSsize ssizeMin ssizeMax; decide
    rw [hc]
    simp only [beq_self_eq_true, ite_true]
    by_cases h1 : intStrTooLong start
    · rw [intDecimalString_tooLong _ (by simpa using h1)]
      simp [h1, Except.bind, bind, pure, Except.pure]
    · rw [intDecimalString_ok _ (by simpa using h1)]
      by_cases h2 : intStrTooLong stop
      · rw [intDecimalString_tooLong _ (by simpa using h2)]
        simp [h1, h2, Except.bind, bind, pure, Except.pure]
      · rw [intDecimalString_ok _ (by simpa using h2)]
        simp [h1, h2, Except.bind, bind, pure, Except.pure]
  · unfold rangeRepr
    have hc : clampSsize step ≠ 1 := fun h => hs ((clampSsize_eq_one_iff step).1 h)
    have hcf : (clampSsize step == 1) = false := beq_eq_false_iff_ne.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    by_cases h1 : intStrTooLong start
    · rw [intDecimalString_tooLong _ (by simpa using h1)]
      simp [h1, hs, Except.bind, bind, pure, Except.pure]
    · rw [intDecimalString_ok _ (by simpa using h1)]
      by_cases h2 : intStrTooLong stop
      · rw [intDecimalString_tooLong _ (by simpa using h2)]
        simp [h1, h2, hs, Except.bind, bind, pure, Except.pure]
      · rw [intDecimalString_ok _ (by simpa using h2)]
        by_cases h3 : intStrTooLong step
        · rw [intDecimalString_tooLong _ (by simpa using h3)]
          simp [h1, h2, h3, hs, Except.bind, bind, pure, Except.pure]
        · rw [intDecimalString_ok _ (by simpa using h3)]
          simp [h1, h2, h3, hs, Except.bind, bind, pure, Except.pure]

/-- `repr(range(1, 10)) == 'range(1, 10)'` and `repr(range(1, 10, 2)) == 'range(1, 10, 2)'`. -/
theorem rangeRepr_example :
    rangeRepr (makeRangeObject 1 10 1) = .ok "range(1, 10)" ∧
    rangeRepr (makeRangeObject 1 10 2) = .ok "range(1, 10, 2)" := by
  decide

end PyLean.RangeSlice
