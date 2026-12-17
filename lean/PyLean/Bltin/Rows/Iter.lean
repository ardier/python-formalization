import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.TypeObj.Wrappers
import PyLean.Bltin.Scenario

/-!
`builtin_iter`, Python/bltinmodule.c:1898-1914, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body is the argument-count check `_PyArg_CheckPositional("iter", nargs, 1, 2)` (:1902),
then the two-branch dispatch of :1904-1913: with one argument `PyObject_GetIter(v)`
(:1906, the library's `pyGetIter`, Objects/abstract.c:2813); with two, `PyCallable_Check(v)`
(:1907, the library's `pyCallableCheck`, Objects/object.c:2179) and, when `v` is callable,
`PyCallIter_New(v, sentinel)` (:1913), a new `calliterobject` holding the pair. A `v` that is
not callable raises `TypeError` "iter(v, w): v must be callable" (:1908-1909, a
`PyErr_SetString`, which `TypeObj`'s `typeErr` mirrors).

`builtin_iter` is registered `METH_FASTCALL` (its signature :1898 takes no `kwnames`), so the
call machinery rejects any keyword with "iter() takes no keyword arguments"
(Objects/methodobject.c) before the body; `iterCall` is that calling convention followed by
the body.

`PyCallIter_New` (Objects/iterobject.c) allocates a `calliterobject` and stores the callable
and the sentinel. `TypeObj` has no `calliterobject` payload, so the model allocates a `.plain`
object of a `callable_iterator` type cell and keeps the pair in the object's slot values (the
type declares no `__slots__` members, so the pair is not observable through the object); the
model's allocator never fails, so the NULL (`MemoryError`) outcome is not modelled. The
iterator's own behaviour (`calliter_iternext`, calling the callable until the sentinel) is the
library's `Bytecode.IterObj` model, not this body's.
-/

namespace PyLean.Bltin.Iter

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## Heap-reading helpers for the allocation in `pyCallIterNew` -/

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

/-- The `TypeData` of the model's `callable_iterator` type. -/
def callIterTypeData : TypeData := {
  name := "callable_iterator", qualname := "callable_iterator", base := some B.object, bases := [B.object] }

/-- The type cell `PyCallIter_New` allocates its object from. -/
def callIterTypeCell : Cell := .ty B.type callIterTypeData

/-- The object cell `PyCallIter_New` allocates: a `.plain` object of type `t` holding the
pair in its slot values, which the type declares no descriptor for. -/
def callIterObjCell (callable sentinel : Val) (t : Addr) : Cell :=
  .val { cls := t, body := .plain, slotVals := [("it_callable", callable), ("it_sentinel", sentinel)] }

/-- `PyCallIter_New(callable, sentinel)`, Objects/iterobject.c: a new `calliterobject`
holding the pair. `TypeObj` has no `calliterobject` payload, so the object is a `.plain` object
of a `callable_iterator` type cell (a fresh one per call; the type's identity is not observable
beyond its name), and the pair is kept in the object's slot values. The model's allocator never
fails, so the NULL (`MemoryError`) outcome of `tp_alloc` is not modelled. -/
def pyCallIterNew (callable sentinel : Val) : M Val := do
  let t ← allocCell callIterTypeCell
  let a ← allocCell (callIterObjCell callable sentinel t)
  pure (.obj a)

/-- `builtin_iter`, Python/bltinmodule.c:1898-1914, the body for a call whose keywords the
calling convention has already refused: `v = args[0]` (:1904); with one argument
`PyObject_GetIter(v)` (:1905-1906, `pyGetIter`); with two, `PyCallable_Check(v)` (:1907) and
`PyCallIter_New(v, args[1])` (:1912-1913), else the `PyErr_SetString` of :1908-1909. The
argument count is `_PyArg_CheckPositional("iter", nargs, 1, 2)` (:1902, Python/getargs.c). -/
def builtinIter (rt : Rt) (args : List Val) : M Val := do
  -- :1902  if (!_PyArg_CheckPositional("iter", nargs, 1, 2)) return NULL;
  match args with
  | [] => typeErr "iter expected at least 1 argument, got 0"               -- :1902-1903 (min 1)
  | [v] => pyGetIter rt v                                                   -- :1904-1906
  | [v, s] => do                                                             -- :1907-1913
    let w ← getW
    if !pyCallableCheck w v then                                              -- :1907
      typeErr "iter(v, w): v must be callable"                                -- :1908-1910
    pyCallIterNew v s                                                          -- :1912-1913
  | _ => typeErr s!"iter expected at most 2 arguments, got {args.length}"    -- :1902-1903 (max 2)

/-- `builtin_iter`'s calling convention followed by its body: it is `METH_FASTCALL` (the
signature :1898 takes no `kwnames`), so any keyword raises `TypeError` "iter() takes no keyword
arguments" (Objects/methodobject.c) before the body runs. -/
def iterCall (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do typeErr "iter() takes no keyword arguments"
  builtinIter rt args

/-! ## The property -/

/-- What `builtin_iter`'s docstring promises -- "Get an iterator from an object. In the first
form, the argument must supply its own iterator, or be a sequence. In the second form, the
callable is called until it returns the sentinel." -- over every runtime and every world.

* `iter(v)` is exactly `PyObject_GetIter(v)` (`pyGetIter`): the iterator the object supplies,
  a sequence iterator, or the callee's exception, in the world the call leaves.
* `iter(v, w)` with `v` callable is a **new** object -- at or above the old heap -- of type
  `callable_iterator`, a `.plain` object with no instance dict, holding exactly the pair
  `(v, w)`; no user code runs and nothing else changes.
* `iter(v, w)` with `v` not callable is the `TypeError` "iter(v, w): v must be callable", and
  `v` is untouched.
* `iter()` is the `TypeError` "iter expected at least 1 argument, got 0"; three or more
  arguments are the `TypeError` "iter expected at most 2 arguments, got N"; any keyword is the
  `TypeError` "iter() takes no keyword arguments".

A model that always raised, or that returned one of its arguments, or that built the iterator
without the pair it was given, would not satisfy this. -/
def IterValue : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ (args : List Val) (kw : Kw), kw.isEmpty = false →
      iterCall rt args kw w = (typeErr "iter() takes no keyword arguments" : M Val) w) ∧
    (∀ (v : Val), iterCall rt [v] [] w = pyGetIter rt v w) ∧
    (∀ (v s : Val), pyCallableCheck w v = false →
      iterCall rt [v, s] [] w = (typeErr "iter(v, w): v must be callable" : M Val) w) ∧
    (∀ (v s : Val), pyCallableCheck w v = true →
      ∃ (a : Addr) (w₁ : World) (o : Obj),
        iterCall rt [v, s] [] w = .ok (.obj a) w₁ ∧
        w.heap.size ≤ a ∧
        w₁.get a = .val o ∧
        o.dict = none ∧
        o.slotVals = [("it_callable", v), ("it_sentinel", s)] ∧
        o.body = .plain ∧
        o.keyHashes = [] ∧
        typeName w₁ (.obj a) = "callable_iterator") ∧
    (iterCall rt [] [] w = (typeErr "iter expected at least 1 argument, got 0" : M Val) w) ∧
    (∀ (a b c : Val) (rest : List Val),
      iterCall rt (a :: b :: c :: rest) [] w =
        (typeErr s!"iter expected at most 2 arguments, got {(a :: b :: c :: rest).length}"
          : M Val) w)

theorem iterValue_proven : IterValue := by
  intro rt w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- a keyword is refused before the body
    intro args kw hkw
    simp [iterCall, hkw, typeErr, raiseC]
  · -- iter(v) is exactly PyObject_GetIter(v)
    intro v
    simp [iterCall, builtinIter]
  · -- iter(v, w) with v not callable
    intro v s h
    simp [iterCall, builtinIter, getW_app, M.bind_app, h, typeErr, raiseC]
  · -- iter(v, w) with v callable: a new callable_iterator holding the pair
    intro v s h
    have red : iterCall rt [v, s] [] w = pyCallIterNew v s w := by
      simp [iterCall, builtinIter, getW_app, M.bind_app, h]
    have alloc : pyCallIterNew v s w =
        .ok (.obj (w.heap.size + 1))
          { w with heap := (w.heap.push callIterTypeCell).push (callIterObjCell v s (w.heap.size)) } := by
      simp [pyCallIterNew, allocCell, M.bind_app, M.pure_app, Array.size_push]
    rw [red, alloc]
    refine ⟨w.heap.size + 1,
      { w with heap := (w.heap.push callIterTypeCell).push (callIterObjCell v s (w.heap.size)) },
      { cls := w.heap.size, dict := none,
        slotVals := [("it_callable", v), ("it_sentinel", s)], body := .plain, keyHashes := [] },
      rfl, Nat.le_succ _, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · -- the object read back from the world
      have hsz : (w.heap.push callIterTypeCell).size = w.heap.size + 1 :=
        Array.size_push callIterTypeCell
      simp only [World.get]
      rw [← hsz, getD_push_last]
      rfl
    · -- the type is named `callable_iterator`
      have hsz : (w.heap.push callIterTypeCell).size = w.heap.size + 1 :=
        Array.size_push callIterTypeCell
      have hlt : w.heap.size < (w.heap.push callIterTypeCell).size := by rw [hsz]; omega
      have h1 : typeOf { w with heap := (w.heap.push callIterTypeCell).push (callIterObjCell v s (w.heap.size)) } (.obj (w.heap.size + 1)) = w.heap.size := by
        simp only [typeOf, World.get]
        rw [← hsz, getD_push_last]
        rfl
      have h2 : tdata { w with heap := (w.heap.push callIterTypeCell).push (callIterObjCell v s (w.heap.size)) } (typeOf { w with heap := (w.heap.push callIterTypeCell).push (callIterObjCell v s (w.heap.size)) } (.obj (w.heap.size + 1))) = callIterTypeData := by
        rw [h1]
        simp only [tdata, World.get]
        rw [getD_push_of_lt _ _ (w.heap.size) hlt, getD_push_last]
        rfl
      simp only [typeName, tpName, h2]
      rfl
  · -- iter() with no argument
    simp [iterCall, builtinIter, typeErr, raiseC]
  · -- iter(a, b, c, ...) with three or more
    intro a b c rest
    simp [iterCall, builtinIter, typeErr, raiseC]

/-! ## Registry -/

def entries : List Entry := [
  { id := "bltin-iter-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_iter"]
    statement := "iter(v) is exactly PyObject_GetIter(v) (the iterator v supplies through __iter__, a sequence iterator for a sequence, or the callee's TypeError 'T' object is not iterable); iter(v, w) with v callable is a new callable_iterator object -- at or above the old heap, a plain object with no instance dict -- holding exactly the pair (v, w), with no user code run; iter(v, w) with v not callable raises TypeError 'iter(v, w): v must be callable' and leaves v untouched; iter() raises TypeError 'iter expected at least 1 argument, got 0', three or more arguments raise TypeError 'iter expected at most 2 arguments, got N', and any keyword raises TypeError 'iter() takes no keyword arguments'."
    source := "Doc/library/functions.rst (iter); docstring of builtin_iter: 'Get an iterator from an object. In the first form, the argument must supply its own iterator, or be a sequence. In the second form, the callable is called until it returns the sentinel.'"
    status := .proven, prop := ``IterValue, thm := some ``iterValue_proven }
]

/-! ## Difftest -/

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_iter", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `iter(...)` run `iterCall`; the classes,
instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_iter" => some (Scenario.runJson (fun n =>
      if n == "iter" then some iterCall else none) j)
  | _ => none

end PyLean.Bltin.Iter