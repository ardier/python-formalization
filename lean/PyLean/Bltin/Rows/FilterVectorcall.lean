import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.TypeObj.ExcCore
import PyLean.Bltin.Scenario

/-!
`filter_vectorcall`, Python/bltinmodule.c:601-630, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

`filter_vectorcall` is the `tp_vectorcall` of the `filter` type: a call `filter(func, seq)`
reaches it with `type == &PyFilter_Type`, so the keyword refusal of :605-607
(`_PyArg_NoKwnames`, the library's `argNoKwnames`) always runs. Then the argument count of
:609-612 (`PyVectorcall_NARGS` then `_PyArg_CheckPositional("filter", nargs, 2, 2)`),
`PyObject_GetIter(args[1])` of :614-617 (the library's `pyGetIter`; an exception from
`__iter__`, or the not-iterable `TypeError`, propagates), and the allocation of :619-629
(`tp->tp_alloc`, then `lz->func = Py_NewRef(args[0])`, `lz->it = it`). `args[0]` is never
checked for callability here: `filter(1, [1, 2])` constructs a filter object; the `TypeError`
for a non-callable `func` only appears when the iterator is advanced, which is
`filter_iternext`, not this body.

The difftest probe calls the exact `filter` type, so `_PyType_CAST(type)` (:604, not modelled
in the library) is the identity and `tp == &PyFilter_Type` of :605 holds; the probe passes no
`PY_VECTORCALL_ARGUMENTS_OFFSET`, so `PyVectorcall_NARGS(nargsf)` (:609, the library's
`vectorcallNargs`) is `args.length`.

The model's allocator never fails, so the `tp_alloc` NULL branch of :621-624
(`Py_DECREF(it)` and return NULL) is not modelled. `TypeObj` has no `filterobject` payload, so,
as `Bltin.Rows.FilterNew` does for `filter_new`, the model allocates a `.plain` object of a
fresh `filter` type cell and keeps the pair in the object's slot values; the type declares no
`__slots__` members, so the pair is not observable through the object, and the object's only
observable is its type name, `filter`.
-/

namespace PyLean.Bltin.FilterVectorcall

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

/-- The type cell `tp->tp_alloc` allocates from: a fresh `filter` type per call, as
`Bltin.Rows.FilterNew` does; the type's identity is not observable beyond its name. -/
def filterTypeCell : Cell := .ty B.type filterTypeData

/-- The object cell `tp_alloc` gives: a `.plain` object of type `t` holding the pair
`lz->func`, `lz->it` in its slot values. -/
def filterObjCell (func it : Val) (t : Addr) : Cell :=
  .val { cls := t, body := .plain, slotVals := [("filter_func", func), ("filter_it", it)] }

/-- `tp->tp_alloc(tp, 0)` of :619 and the field stores of :626-627: a fresh `filter` type cell,
then the object. The model's allocator never fails, so the NULL branch of :621-624 is not
modelled. -/
def filterAlloc (func it : Val) : M Val := do
  let t ← allocCell filterTypeCell
  let a ← allocCell (filterObjCell func it t)
  pure (.obj a)

/-- `filter_vectorcall`, Python/bltinmodule.c:601-630, for a call of the exact `filter` type
(the difftest's probe `filter(...)`; then `type == &PyFilter_Type` of :605 holds): the keyword
refusal of :605-607, the argument count of :609-612, `PyObject_GetIter(args[1])` of
:614-617, and the allocation and field stores of :619-629. -/
def filterVectorcall (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  -- :604  PyTypeObject *tp = _PyType_CAST(type);
  --       the probe calls the exact `filter` type, so `tp == &PyFilter_Type`.
  -- :605-607  if (tp == &PyFilter_Type && !_PyArg_NoKwnames("filter", kwnames)) {
  --               return NULL;
  --           }
  argNoKwnames "filter" kw
  -- :609  Py_ssize_t nargs = PyVectorcall_NARGS(nargsf);
  --       (no PY_VECTORCALL_ARGUMENTS_OFFSET in the probe, so nargs = args.length)
  let nargs := args.length
  -- :610-612  if (!_PyArg_CheckPositional("filter", nargs, 2, 2)) {
  --               return NULL;
  --           }
  if nargs < 2 then
    typeErr s!"filter expected 2 arguments, got {nargs}"
  else if nargs > 2 then
    typeErr s!"filter expected 2 arguments, got {nargs}"
  -- :614-617  PyObject *it = PyObject_GetIter(args[1]);
  --           if (it == NULL) {
  --               return NULL;
  --           }
  match args with
  | [func, seq] => do
    let it ← pyGetIter rt seq
    -- :619  filterobject *lz = (filterobject *)tp->tp_alloc(tp, 0);
    -- :621-624  if (lz == NULL) { Py_DECREF(it); return NULL; }  -- the allocator never fails
    -- :626-627  lz->func = Py_NewRef(args[0]);
    --           lz->it = it;
    -- :629  return (PyObject *)lz;
    filterAlloc func it
  -- unreachable: `_PyArg_CheckPositional` has already required exactly two arguments
  | _ => gap%

/-! ## The property -/

/-- What `filter_vectorcall` promises, over every runtime and every world.

* Any keyword is the `TypeError` of `_PyArg_NoKwnames` (:605-607), before anything else runs:
  `filter()`, `filter(x)` and `filter(x, y)` with keywords all refuse them.
* The argument count of `_PyArg_CheckPositional("filter", nargs, 2, 2)` (:609-612): no argument
  is the `TypeError` "filter expected 2 arguments, got 0", one "...got 1", three or more
  "...got N".
* An exception from `PyObject_GetIter(args[1])` (:614-617) -- the not-iterable `TypeError`, or
  whatever `__iter__` raises, or the `TypeError` for an `__iter__` result that is not an
  iterator -- propagates unchanged.
* Otherwise (:619-629) a **new** object: at or above the heap `PyObject_GetIter` left, of type
  `filter`, a `.plain` object with no instance dict, holding exactly the pair `(args[0], it)`,
  where `it` is the iterator `PyObject_GetIter` gave; `args[0]` is stored as given, callable or
  not -- `filter_vectorcall` never checks it.

A model that always raised, or that returned one of its arguments, or that built the object
without the pair it was given, would not satisfy this. -/
def FilterVectorcallValue : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ (args : List Val) (kw : Kw), kw.isEmpty = false →
      filterVectorcall rt args kw w = (typeErr "filter() takes no keyword arguments" : M Val) w) ∧
    (filterVectorcall rt [] [] w = (typeErr "filter expected 2 arguments, got 0" : M Val) w) ∧
    (∀ a, filterVectorcall rt [a] [] w = (typeErr "filter expected 2 arguments, got 1" : M Val) w) ∧
    (∀ a b c rest, filterVectorcall rt (a :: b :: c :: rest) [] w =
      (typeErr s!"filter expected 2 arguments, got {(a :: b :: c :: rest).length}"
        : M Val) w) ∧
    (∀ func seq e w₁, pyGetIter rt seq w = .err e w₁ →
      filterVectorcall rt [func, seq] [] w = .err e w₁) ∧
    (∀ func seq it w₁, pyGetIter rt seq w = .ok it w₁ →
      ∃ (a : Addr) (w₂ : World) (o : Obj),
        filterVectorcall rt [func, seq] [] w = .ok (.obj a) w₂ ∧
        w₁.heap.size ≤ a ∧
        w₂.get a = .val o ∧
        o.dict = none ∧
        o.slotVals = [("filter_func", func), ("filter_it", it)] ∧
        o.body = .plain ∧
        o.keyHashes = [] ∧
        typeName w₂ (.obj a) = "filter")

theorem filterVectorcallValue_proven : FilterVectorcallValue := by
  intro rt w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- :605-607  any keyword is refused before anything else runs
    intro args kw hkw
    simp [filterVectorcall, argNoKwnames, typeErr, raiseC, hkw]
  · -- :610-612  no argument
    simp [filterVectorcall, argNoKwnames, typeErr, raiseC] <;> rfl
  · -- :610-612  one argument
    intro a
    simp [filterVectorcall, argNoKwnames, typeErr, raiseC] <;> rfl
  · -- :610-612  three or more arguments
    intro a b c rest
    simp [filterVectorcall, argNoKwnames, typeErr, raiseC] <;> rfl
  · -- :614-617  an exception from PyObject_GetIter propagates unchanged
    intro func seq e w₁ h
    simp [filterVectorcall, argNoKwnames, h]
  · -- :619-629  success: a new filter object holding exactly the pair
    intro func seq it w₁ h
    have red : filterVectorcall rt [func, seq] [] w = (pyGetIter rt seq >>= filterAlloc func) w := by
      simp [filterVectorcall, argNoKwnames]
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
  { id := "bltin-filter-vectorcall-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["filter_vectorcall"]
    statement := "filter_vectorcall, the tp_vectorcall of the filter type, over every runtime and world: any keyword argument is the TypeError of _PyArg_NoKwnames, 'filter() takes no keyword arguments', before anything else runs; with no keywords, an argument count other than 2 is the TypeError of _PyArg_CheckPositional, 'filter expected 2 arguments, got N' (N = 0, 1, or 3 or more); an exception from PyObject_GetIter(args[1]) -- the not-iterable TypeError, or whatever __iter__ raises, or the TypeError for an __iter__ result that is not an iterator -- propagates unchanged; otherwise the result is a new object at or above the heap PyObject_GetIter left, of type 'filter', a plain object with no instance dict, holding exactly the pair (args[0], it) with it the iterator PyObject_GetIter gave, args[0] stored as given and never checked for callability."
    source := "Doc/library/functions.rst (filter); Python/bltinmodule.c:601-630 (filter_vectorcall)"
    status := .proven, prop := ``FilterVectorcallValue, thm := some ``filterVectorcallValue_proven }
]

/-! ## Difftest -/

/-- Difftest cases `{"mod": "bltin", "fn": "filter_vectorcall", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `filter(...)` run `filterVectorcall`; the classes,
instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "filter_vectorcall" => some (Scenario.runJson (fun n =>
      if n == "filter" then some filterVectorcall else none) j)
  | _ => none

end PyLean.Bltin.FilterVectorcall
