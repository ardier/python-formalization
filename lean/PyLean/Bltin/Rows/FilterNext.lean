import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.TypeObj.Wrappers
import PyLean.Bltin.Scenario

/-!
`filter_next`, Python/bltinmodule.c:652-685, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

`filter_next` is the `tp_iternext` of the `filter` type: it is reached when a `filter`
object is advanced (`next(f)` for `f = filter(func, seq)`). The body (:654-661) reads the
filter object's fields -- `lz->it` (the iterator) and `lz->func` (the test) -- and computes
the fast-path flag `checktrue = lz->func == Py_None || lz->func == &PyBool_Type` (:659), then
takes the iterator's raw `tp_iternext` slot `iternext = *Py_TYPE(it)->tp_iternext` (:661).

The `for (;;)` loop (:662-684) draws `item = iternext(it)` (:663); `NULL` returns `NULL`
(:664-665). With `checktrue` it tests the item directly, `ok = PyObject_IsTrue(item)`
(:667-668); otherwise it calls the test, `good = PyObject_CallOneArg(lz->func, item)`
(:670-671), whose `NULL` returns `NULL` (:672-675), and tests the result,
`ok = PyObject_IsTrue(good)` (:676). A truthy `ok` returns the item (:679-680); otherwise
the item is dropped and a negative `ok` (a raised `__bool__`/`__call__`/`__next__`) returns
`NULL` (:681-683), else the loop draws the next item.

`_filterobject_CAST` (:654) is not modelled in the library, so the model takes the outcome
of that cast -- the pair `(lz->func, lz->it)` -- as its input, as `callees.md` allows. The
`Py_DECREF`s (:673, :677, :681) are reference counts with no observable effect here. The
difftest reaches this body through `next(filter(func, seq))`; the difftest wrapper below
supplies the iterator with `PyObject_GetIter` (`pyGetIter`), which is `filter_new`'s step,
not this body's.
-/

namespace PyLean.Bltin.FilterNext

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- The test of one item, Python/bltinmodule.c:667-678. With `checktrue` (:659) the item is
tested directly, `ok = PyObject_IsTrue(item)` (:668, the library's `rt.isTrue`,
Objects/object.c:2139); otherwise the test is called on it, `good =
PyObject_CallOneArg(lz->func, item)` (:671, the library's `pyCallOneArg`, Objects/call.c:386),
and the result is tested, `ok = PyObject_IsTrue(good)` (:676). A raised `__bool__` or a
raising test propagates as the `M` failure (C's `ok < 0` / `good == NULL`). -/
def filterTest (rt : Rt) (func : Val) (checktrue : Bool) (item : Val) : M Bool :=
  match checktrue with
  | true => rt.isTrue item                                       -- :668  ok = PyObject_IsTrue(item)
  | false => pyCallOneArg rt func item >>= fun good => rt.isTrue good  -- :671,676

/-- The `for (;;)` loop of `filter_next`, Python/bltinmodule.c:662-684, over the three
outcomes `callIterNext` distinguishes for `item = iternext(it)` (:663, `iternext` is
`*Py_TYPE(it)->tp_iternext`, :661). The fuel bounds the number of items drawn; running out
is `.fuel`, not a Python outcome.

* an item (:663): the test of :667-678 decides. `ok > 0` returns the item (:679-680);
  `ok < 0` (the test raised) returns `NULL` (:681-683); `ok == 0` drops the item and draws
  the next (:681, loop).
* `NULL` (:664): `filter_next` returns `NULL`. The library's `callIterNext` reports a C
  iterator's end as `none` (no exception object) and a Python iterator's end as the
  `StopIteration` it raised; either way the advancing caller turns the end into a pending
  `StopIteration`, so the model raises it (:664-665). Any other exception is returned
  unchanged (:664-665). -/
def filterLoop (rt : Rt) (f : SlotFn) (func it : Val) (checktrue : Bool) : Nat → M Val
  | 0 => raise .fuel
  | fuel + 1 => fun w =>
    match callIterNext rt f it w with                       -- :663  item = iternext(it)
    | .ok none w₁ =>                                        -- :664-665  item == NULL → return NULL
      (raise (.exc B.StopIteration "" none) : M Val) w₁
    | .err e w₁ => .err e w₁                                -- :664-665  item == NULL → return NULL
    | .ok (some item) w₁ =>
      match filterTest rt func checktrue item w₁ with       -- :667-678  the test
      | .err e w₂ => .err e w₂                              -- :672-675, :681-683  ok < 0 → return NULL
      | .ok true w₂ => .ok item w₂                          -- :679-680  ok > 0 → return item
      | .ok false w₂ => filterLoop rt f func it checktrue fuel w₂  -- :681  drop, draw next

/-- `filter_next`, Python/bltinmodule.c:652-685. `self` is the `filter` object; the model
takes the outcome of `_filterobject_CAST` (:654) -- the pair `(lz->func, lz->it)` -- as its
input. `checktrue` (:659) is the fast path for `func` being `Py_None` or `&PyBool_Type`;
`iternext` (:661) is the iterator's raw `tp_iternext` slot, obtained here with `slotOf`
(`Py_TYPE(it)` is `typeOf w it`). -/
def filterNext (rt : Rt) (func it : Val) : M Val := do
  let checktrue := func.is .none || func.is (.obj B.bool)    -- :659  lz->func == Py_None || == &PyBool_Type
  let w ← getW
  match slotOf w (typeOf w it) .tp_iternext with             -- :661  iternext = *Py_TYPE(it)->tp_iternext
  | some f => filterLoop rt f func it checktrue iterFuel     -- :662-684
  | none => gap%   -- unreachable: lz->it is an iterator, so tp_iternext is set

/-! ## The property -/

/-- What `filter_next` promises, over every runtime and every world.

The test of one item (:667-678) is `PyObject_IsTrue` of the item when `checktrue` (:659,
`func` is `None` or `bool`), and otherwise `PyObject_IsTrue` of `PyObject_CallOneArg(func,
item)`; a raising test or a raising `__bool__` propagates. The loop (:662-684) returns the
first item whose test is truthy, propagates a `tp_iternext` exception that is not the end of
iteration, and ends in `StopIteration` when the iterator ends with no matching item.

A model that always raised, or that always returned the first item, or that ignored `func`
and always used `PyObject_IsTrue(item)`, would not satisfy this. -/
def FilterNextValue : Prop :=
  -- the test, checktrue branch (:667-668): PyObject_IsTrue(item)
  (∀ (rt : Rt) (func item : Val) (w : World),
    (∀ e w1, rt.isTrue item w = .err e w1 →
      filterTest rt func true item w = .err e w1) ∧
    (∀ w1, rt.isTrue item w = .ok true w1 →
      filterTest rt func true item w = .ok true w1) ∧
    (∀ w1, rt.isTrue item w = .ok false w1 →
      filterTest rt func true item w = .ok false w1)) ∧
  -- the test, function branch (:670-677): PyObject_IsTrue(PyObject_CallOneArg(func, item))
  (∀ (rt : Rt) (func item : Val) (w : World),
    (∀ e w1, pyCallOneArg rt func item w = .err e w1 →
      filterTest rt func false item w = .err e w1) ∧
    (∀ good w1, pyCallOneArg rt func item w = .ok good w1 →
      (∀ e w2, rt.isTrue good w1 = .err e w2 →
        filterTest rt func false item w = .err e w2) ∧
      (∀ w2, rt.isTrue good w1 = .ok true w2 →
        filterTest rt func false item w = .ok true w2) ∧
      (∀ w2, rt.isTrue good w1 = .ok false w2 →
        filterTest rt func false item w = .ok false w2))) ∧
  -- filter_next (:659, :661): checktrue and the iterator's tp_iternext slot
  (∀ (rt : Rt) (func it : Val) (w : World),
    (∀ (f : SlotFn), slotOf w (typeOf w it) .tp_iternext = some f →
      filterNext rt func it w =
        filterLoop rt f func it (func.is .none || func.is (.obj B.bool)) iterFuel w)) ∧
  -- the loop with no fuel left is the model's fuel, not a Python outcome
  (∀ (rt : Rt) (f : SlotFn) (func it : Val) (checktrue : Bool) (w : World),
    filterLoop rt f func it checktrue 0 w = (raise .fuel : M Val) w) ∧
  -- one pass of the loop (:662-684), by the outcome of callIterNext and the test
  (∀ (rt : Rt) (f : SlotFn) (func it : Val) (checktrue : Bool) (m : Nat) (w : World),
    (∀ w1, callIterNext rt f it w = .ok none w1 →
      filterLoop rt f func it checktrue (m + 1) w =
        (raise (.exc B.StopIteration "" none) : M Val) w1) ∧
    (∀ e w1, callIterNext rt f it w = .err e w1 →
      filterLoop rt f func it checktrue (m + 1) w = .err e w1) ∧
    (∀ item w1, callIterNext rt f it w = .ok (some item) w1 →
      (∀ e w2, filterTest rt func checktrue item w1 = .err e w2 →
        filterLoop rt f func it checktrue (m + 1) w = .err e w2) ∧
      (∀ w2, filterTest rt func checktrue item w1 = .ok true w2 →
        filterLoop rt f func it checktrue (m + 1) w = .ok item w2) ∧
      (∀ w2, filterTest rt func checktrue item w1 = .ok false w2 →
        filterLoop rt f func it checktrue (m + 1) w =
          filterLoop rt f func it checktrue m w2)))

theorem filterNextValue_proven : FilterNextValue := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the test, checktrue branch
    intro rt func item w
    refine ⟨?_, ?_, ?_⟩
    · intro e w1 h; simp [filterTest, h]
    · intro w1 h; simp [filterTest, h]
    · intro w1 h; simp [filterTest, h]
  · -- the test, function branch
    intro rt func item w
    refine ⟨?_, ?_⟩
    · intro e w1 h; simp [filterTest, h]
    · intro good w1 h
      refine ⟨?_, ?_, ?_⟩
      · intro e w2 h2; simp [filterTest, h, h2]
      · intro w2 h2; simp [filterTest, h, h2]
      · intro w2 h2; simp [filterTest, h, h2]
  · -- filter_next: checktrue and the tp_iternext slot
    intro rt func it w f hs
    simp [filterNext, hs]
  · -- the loop with no fuel left
    intro rt f func it checktrue w
    rfl
  · -- one pass of the loop
    intro rt f func it checktrue m w
    refine ⟨?_, ?_, ?_⟩
    · intro w1 h; simp [filterLoop, h]
    · intro e w1 h; simp [filterLoop, h]
    · intro item w1 h
      refine ⟨?_, ?_, ?_⟩
      · intro e w2 h2; simp [filterLoop, h, h2]
      · intro w2 h2; simp [filterLoop, h, h2]
      · intro w2 h2; simp [filterLoop, h, h2]

/-! ## Registry -/

def entries : List Entry := [
  { id := "bltin-filter-next-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["filter_next"]
    statement := "filter_next, the tp_iternext of the filter type, over every runtime and world: the test of one item is PyObject_IsTrue of the item when func is None or bool (the checktrue fast path), and otherwise PyObject_IsTrue of PyObject_CallOneArg(func, item), with a raising test or __bool__ propagating; the loop returns the first item whose test is truthy, propagates a tp_iternext exception that is not the end of iteration, and ends in StopIteration when the iterator ends with no matching item."
    source := "Doc/library/functions.rst (filter); Python/bltinmodule.c:652-685 (filter_next)"
    status := .proven, prop := ``FilterNextValue, thm := some ``filterNextValue_proven }
]

/-! ## Difftest -/

/-- The difftest model for a `filter_next` probe `filter_next(func, seq)`: the iterator is
`PyObject_GetIter(seq)` (`pyGetIter`, `filter_new`'s step, which supplies `lz->it`), then
`filterNext` runs this body. -/
def filterNextDifftest (rt : Rt) (args : List Val) (_kw : Kw) : M Val := do
  match args with
  | [func, seq] => do
    let it ← pyGetIter rt seq
    filterNext rt func it
  | _ => typeErr "filter_next() takes exactly 2 arguments"

/-- Difftest cases `{"mod": "bltin", "fn": "filter_next", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `filter_next(...)` run `filterNextDifftest`;
the classes, instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "filter_next" => some (Scenario.runJson (fun n =>
      if n == "filter_next" then some filterNextDifftest else none) j)
  | _ => none

end PyLean.Bltin.FilterNext