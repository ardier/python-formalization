import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.TypeObj.ExcCore
import PyLean.Bltin.Scenario

/-!
`filter_new`, Python/bltinmodule.c:569-598, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

`filter_new` is the `tp_new` of the `filter` type: a call `filter(func, seq)` reaches it
through `type_call` with `type == &PyFilter_Type`, so the first disjunct of :575 holds and
the keyword refusal of :575-577 (`_PyArg_NoKeywords`, the library's `argNoKeywords`) always
runs. Then the arity check of :579-580 (`PyArg_UnpackTuple(args, "filter", 2, 2, &func,
&seq)`, the library's `unpackTuple`), `PyObject_GetIter(seq)` of :583-585 (the library's
`pyGetIter`; an exception from `__iter__`, or the not-iterable `TypeError`, propagates),
and the allocation of :588-597 (`type->tp_alloc`, then `lz->func = Py_NewRef(func)`,
`lz->it = it`). `func` is never checked for callability here: `filter(1, [1, 2])`
constructs a filter object; the `TypeError` for a non-callable `func` only appears when
the iterator is advanced, which is `filter_iternext`, not this body.

The model's allocator never fails, so the `tp_alloc` NULL branch of :589-592
(`Py_DECREF(it)` and return NULL) is not modelled. `TypeObj` has no `filterobject`
payload, so, as `Bltin.Iter` does for `calliterobject`, the model allocates a `.plain`
object of a fresh `filter` type cell and keeps the pair in the object's slot values; the
type declares no `__slots__` members, so the pair is not observable through the object,
and the object's only observable is its type name, `filter`.
-/

namespace PyLean.Bltin.FilterNew

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## Heap-reading helpers for the allocation in `filterAlloc` -/

/-- Reading the cell just pushed onto a heap. -/
theorem getD_push_last (as : Array Cell) (c : Cell) :
    (as.push c).getD as.size default = c := by
  have hsize : as.size < (as.push c).size := by simp [Array.size_push]
  rw [Array.getD, dite_eq_left hsize]
  simp only [Array.push, Array.getInternal, List.concat_eq_append, List.get_eq_getElem,
    List.getElem_append, Array.length_toList]
  <;> simp

/-- Pushing a cell leaves the earlier cells where they were. -/
theorem getD_push_of_lt (as : Array Cell) (c : Cell) (i : Nat) (h : i < as.size) :
    (as.push c).getD i default = as.getD i default := by
  have h1 : i < (as.push c).size := by simp [Array.size_push]; omega
  rw [Array.getD, dite_eq_left h1, Array.getD, dite_eq_left h]
  simp only [Array.getInternal, Array.toList_push, List.get_eq_getElem]
  exact List.getElem_append_left (by simp [Array.length_toList]; exact h)

/-! ## The model -/

/-- The `TypeData` of the model's `filter` type: the C `PyFilter_Type`, `tp_name` `filter`. -/
def filterTypeData : TypeData := {
  name := "filter", qualname := "filter", base := some B.object, bases := [B.object] }

/-- The type cell `type->tp_alloc` allocates from: a fresh `filter` type per call, as
`Bltin.Iter` does for `callable_iterator`; the type's identity is not observable beyond
its name. -/
def filterTypeCell : Cell := .ty B.type filterTypeData

/-- The object cell `tp_alloc` gives: a `.plain` object of type `t` holding the pair
`lz->func`, `lz->it` in its slot values. -/
def filterObjCell (func it : Val) (t : Addr) : Cell :=
  .val { cls := t, body := .plain, slotVals := [("filter_func", func), ("filter_it", it)] }

/-- `type->tp_alloc(type, 0)` of :588 and the field stores of :594-595: a fresh `filter`
type cell, then the object. The model's allocator never fails, so the NULL branch of
:589-592 is not modelled. -/
def filterAlloc (func it : Val) : M Val := do
  let t ← allocCell filterTypeCell
  let a ← allocCell (filterObjCell func it t)
  pure (.obj a)

/-- `filter_new`, Python/bltinmodule.c:569-598, for a call of the exact `filter` type
(the difftest's probe `filter(...)`; then `type == &PyFilter_Type` of :575 holds): the
keyword refusal of :575-577, the arity check of :579-580, `PyObject_GetIter(seq)` of
:583-585, and the allocation and field stores of :588-597. -/
def filterNew (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  -- :575-577  if ((type == &PyFilter_Type || type->tp_init == PyFilter_Type.tp_init) &&
  --               !_PyArg_NoKeywords("filter", kwds))
  --     return NULL;
  argNoKeywords "filter" kw
  -- :579-580  if (!PyArg_UnpackTuple(args, "filter", 2, 2, &func, &seq))
  --     return NULL;
  unpackTuple "filter" 2 2 args.length
  match args with
  | [func, seq] => do
    -- :583-585  it = PyObject_GetIter(seq);
    -- if (it == NULL)
    --     return NULL;
    let it ← pyGetIter rt seq
    -- :588-592  lz = (filterobject *)type->tp_alloc(type, 0);
    -- if (lz == NULL) { Py_DECREF(it); return NULL; }  -- the allocator never fails
    -- :594-595  lz->func = Py_NewRef(func);
    -- lz->it = it;
    filterAlloc func it
  -- unreachable: `unpackTuple "filter" 2 2` has already required exactly two arguments
  | _ => gap%

/-! ## The property -/

/-- What `filter_new` promises, over every runtime and every world.

* Any keyword is the `TypeError` of `_PyArg_NoKeywords` (:575-577), before anything else
  runs: `filter()`, `filter(x)` and `filter(x, y)` with keywords all refuse them.
* The arity of `PyArg_UnpackTuple(args, "filter", 2, 2, ...)` (:579-580): no argument is
  the `TypeError` "filter expected 2 arguments, got 0", one "...got 1", three or more
  "...got N".
* An exception from `PyObject_GetIter(seq)` (:583-585) -- the not-iterable `TypeError`, or
  whatever `__iter__` raises, or the `TypeError` for an `__iter__` result that is not an
  iterator -- propagates unchanged.
* Otherwise (:588-597) a **new** object: at or above the heap `PyObject_GetIter` left, of
  type `filter`, a `.plain` object with no instance dict, holding exactly the pair
  `(func, it)`, where `it` is the iterator `PyObject_GetIter` gave; `func` is stored as
  given, callable or not -- `filter_new` never checks it.

A model that always raised, or that returned one of its arguments, or that built the
object without the pair it was given, would not satisfy this. -/
def FilterNewValue : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ (args : List Val) (kw : Kw), kw.isEmpty = false →
      filterNew rt args kw w = (typeErr (noKwMsg "filter") : M Val) w) ∧
    (filterNew rt [] [] w = (typeErr "filter expected 2 arguments, got 0" : M Val) w) ∧
    (∀ a, filterNew rt [a] [] w = (typeErr "filter expected 2 arguments, got 1" : M Val) w) ∧
    (∀ a b c rest, filterNew rt (a :: b :: c :: rest) [] w =
      (typeErr s!"filter expected 2 arguments, got {(a :: b :: c :: rest).length}"
        : M Val) w) ∧
    (∀ func seq e w₁, pyGetIter rt seq w = .err e w₁ →
      filterNew rt [func, seq] [] w = .err e w₁) ∧
    (∀ func seq it w₁, pyGetIter rt seq w = .ok it w₁ →
      ∃ (a : Addr) (w₂ : World) (o : Obj),
        filterNew rt [func, seq] [] w = .ok (.obj a) w₂ ∧
        w₁.heap.size ≤ a ∧
        w₂.get a = .val o ∧
        o.dict = none ∧
        o.slotVals = [("filter_func", func), ("filter_it", it)] ∧
        o.body = .plain ∧
        o.keyHashes = [] ∧
        typeName w₂ (.obj a) = "filter")

theorem filterNewValue_proven : FilterNewValue := by
  intro rt w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- :575-577  any keyword is refused before anything else runs
    intro args kw hkw
    simp [filterNew, argNoKeywords, typeErr, raiseC, hkw]
  · -- :579-580  no argument
    simp [filterNew, argNoKeywords, unpackTuple, typeErr, raiseC] <;> rfl
  · -- :579-580  one argument
    intro a
    simp [filterNew, argNoKeywords, unpackTuple, typeErr, raiseC] <;> rfl
  · -- :579-580  three or more arguments
    intro a b c rest
    simp [filterNew, argNoKeywords, unpackTuple, typeErr, raiseC] <;> rfl
  · -- :583-585  an exception from PyObject_GetIter propagates unchanged
    intro func seq e w₁ h
    simp [filterNew, argNoKeywords, unpackTuple, h]
  · -- :588-597  success: a new filter object holding exactly the pair
    intro func seq it w₁ h
    have red : filterNew rt [func, seq] [] w = (pyGetIter rt seq >>= filterAlloc func) w := by
      simp [filterNew, argNoKeywords, unpackTuple]
    have step : (pyGetIter rt seq >>= filterAlloc func) w = filterAlloc func it w₁ := by
      rw [M.bind_app, h]
    rw [red, step]
    have alloc : filterAlloc func it w₁ =
        .ok (.obj (w₁.heap.size + 1))
          { w₁ with heap := (w₁.heap.push filterTypeCell).push (filterObjCell func it w₁.heap.size) } := by
      simp [filterAlloc, allocCell, M.bind_app, M.pure_app, Array.size_push]
    rw [alloc]
    refine ⟨w₁.heap.size + 1,
      { w₁ with heap := (w₁.heap.push filterTypeCell).push (filterObjCell func it w₁.heap.size) },
      { cls := w₁.heap.size, dict := none,
        slotVals := [("filter_func", func), ("filter_it", it)], body := .plain, keyHashes := [] },
      rfl, Nat.le_succ _, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · -- the object read back from the world
      have hsz : (w₁.heap.push filterTypeCell).size = w₁.heap.size + 1 :=
        Array.size_push filterTypeCell
      simp only [World.get]
      rw [← hsz, getD_push_last]
      rfl
    · -- the type is named `filter`
      have hsz : (w₁.heap.push filterTypeCell).size = w₁.heap.size + 1 :=
        Array.size_push filterTypeCell
      have hlt : w₁.heap.size < (w₁.heap.push filterTypeCell).size := by rw [hsz]; omega
      have h1 : typeOf { w₁ with heap := (w₁.heap.push filterTypeCell).push (filterObjCell func it w₁.heap.size) } (.obj (w₁.heap.size + 1)) = w₁.heap.size := by
        simp only [typeOf, World.get]
        rw [← hsz, getD_push_last]
        rfl
      have h2 : tdata { w₁ with heap := (w₁.heap.push filterTypeCell).push (filterObjCell func it w₁.heap.size) } (typeOf { w₁ with heap := (w₁.heap.push filterTypeCell).push (filterObjCell func it w₁.heap.size) } (.obj (w₁.heap.size + 1))) = filterTypeData := by
        rw [h1]
        simp only [tdata, World.get]
        rw [getD_push_of_lt _ _ (w₁.heap.size) hlt, getD_push_last]
        rfl
      simp only [typeName, tpName, h2]
      rfl

/-! ## Registry -/

def entries : List Entry := [
  { id := "bltin-filter-new-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["filter_new"]
    statement := "filter_new, the tp_new of the filter type, over every runtime and world: any keyword argument is the TypeError of _PyArg_NoKeywords, 'filter() takes no keyword arguments', before anything else runs; with no keywords, an argument count other than 2 is the TypeError of PyArg_UnpackTuple, 'filter expected 2 arguments, got N' (N = 0, 1, or 3 or more); an exception from PyObject_GetIter(seq) -- the not-iterable TypeError, or whatever __iter__ raises, or the TypeError for an __iter__ result that is not an iterator -- propagates unchanged; otherwise the result is a new object at or above the heap PyObject_GetIter left, of type 'filter', a plain object with no instance dict, holding exactly the pair (func, it) with it the iterator PyObject_GetIter gave, func stored as given and never checked for callability."
    source := "Doc/library/functions.rst (filter); Python/bltinmodule.c:569-598 (filter_new)"
    status := .proven, prop := ``FilterNewValue, thm := some ``filterNewValue_proven }
]

/-! ## Difftest -/

/-- Difftest cases `{"mod": "bltin", "fn": "filter_new", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `filter(...)` run `filterNew`; the classes,
instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "filter_new" => some (Scenario.runJson (fun n =>
      if n == "filter" then some filterNew else none) j)
  | _ => none

end PyLean.Bltin.FilterNew
