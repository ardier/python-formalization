import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.Bltin.Scenario
-- add the library modules whose models you call (see callees.md)

/-!
`filter_reduce`, Python/bltinmodule.c:688-692, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

`filter_reduce` is the `__reduce__` method of the `filter` type. The body (:690-691) casts
`self` to a `filterobject` (`_filterobject_CAST`) and returns
`Py_BuildValue("O(OO)", Py_TYPE(lz), lz->func, lz->it)` -- the 2-tuple `(type, (func, it))`
that the pickle protocol (`Doc/library/pickle.rst`, `object.__reduce__`) uses to rebuild the
object by calling `type(func, it)`.

`_filterobject_CAST` is not modelled in the library, so, as `callees.md` allows, the model
takes the outcome of that cast -- the `Py_TYPE(lz)`, `lz->func`, `lz->it` the body reads -- as
its input. `Py_BuildValue`'s `O` format does not convert its arguments, and the model's
allocator never fails, so the body has no failure path and no loop.
-/

namespace PyLean.Bltin.FilterReduce

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- `filter_reduce`, Python/bltinmodule.c:688-692. `self` is the `filter` object; the model
takes the outcome of `_filterobject_CAST` (:690) -- the `Py_TYPE(lz)`, `lz->func`, `lz->it`
the body reads -- as its input. The result is `Py_BuildValue("O(OO)", ...)`, the 2-tuple
`(lzType, (func, it))` (:691). The body calls no runtime hook, so, as the library's other
`__reduce__` models (`TypeObj.methReduce`, `TypeObj.wrapperReduce`) do, it takes no `Rt`. -/
def filterReduce (lzType func it : Val) : M Val := do
  -- :690  filterobject *lz = _filterobject_CAST(self);
  --       `_filterobject_CAST` is not modelled; the model takes its outcome -- the type,
  --       func and it the body reads -- as its input (callees.md).
  pure (.tuple [lzType, .tuple [func, it]])  -- :691  return Py_BuildValue("O(OO)", Py_TYPE(lz), lz->func, lz->it);

/-! ## The property -/

/-- What `filter_reduce` promises, over every world.

The body (:690-691) is branch-free: it reads the filter object's type, test and iterator and
returns the 2-tuple `(Py_TYPE(lz), (lz->func, lz->it))` that `Py_BuildValue("O(OO)", ...)`
builds. It never raises (the `O` format does not convert, and allocation failure is not
modelled). A model that always raised, or that returned one of its arguments, or that built a
tuple of a different shape, would not satisfy this. -/
def FilterReduceValue : Prop :=
  ∀ (lzType func it : Val) (w : World),
    filterReduce lzType func it w = .ok (.tuple [lzType, .tuple [func, it]]) w

theorem filterReduceValue_proven : FilterReduceValue := by
  intro lzType func it w
  -- the body is the single `Py_BuildValue` of :691; unfold it and reduce the `M.pure`
  simp [filterReduce]

/-! ## Registry -/

def entries : List Entry := [
  { id := "bltin-filter-reduce", pyFile := "Python/bltinmodule.c"
    pyFns := ["filter_reduce"]
    statement := "filter_reduce, the __reduce__ of the filter type, over every world: the result is the 2-tuple (Py_TYPE(lz), (lz->func, lz->it)) -- the filter object's type together with the pair of its test and its iterator -- which Py_BuildValue(\"O(OO)\", ...) builds and the pickle protocol rebuilds via type(func, it); the body is branch-free and never raises."
    source := "Python/bltinmodule.c:688-692 (filter_reduce); Doc/library/pickle.rst (object.__reduce__)"
    status := .proven, prop := ``FilterReduceValue, thm := some ``filterReduceValue_proven }
]

/-! ## Difftest -/

/-- The `TypeData` of the model's `filter` type: the C `PyFilter_Type`, `tp_name` `filter`. -/
def filterTypeData : TypeData := {
  name := "filter", qualname := "filter", base := some B.object, bases := [B.object] }

/-- The type cell `Py_TYPE(lz)` refers to: the `filter` type. -/
def filterTypeCell : Cell := .ty B.type filterTypeData

/-- Difftest model for a `filter_reduce(func, seq)` probe: `it` is `PyObject_GetIter(seq)`
(`pyGetIter`, the `filter_new` step that supplies `lz->it`), `Py_TYPE(lz)` is the `filter`
type, and `filterReduce` runs this body. -/
def filterReduceDifftest (rt : Rt) (args : List Val) (_kw : Kw) : M Val := do
  match args with
  | [func, seq] => do
    let it ← pyGetIter rt seq
    let t ← allocCell filterTypeCell
    filterReduce (.obj t) func it
  | _ => typeErr "filter_reduce() takes exactly 2 arguments"

/-- Difftest cases `{"mod": "bltin", "fn": "filter_reduce", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `filter_reduce(...)` run `filterReduceDifftest`;
the classes, instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "filter_reduce" => some (Scenario.runJson (fun n =>
      if n == "filter_reduce" then some filterReduceDifftest else none) j)
  | _ => none

end PyLean.Bltin.FilterReduce