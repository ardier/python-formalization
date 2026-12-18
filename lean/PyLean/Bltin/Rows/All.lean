import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.Bltin.Scenario

/-!
`builtin_all`, Python/bltinmodule.c:386-421, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body is `it = PyObject_GetIter(iterable)` (:393, the library's `pyGetIter`,
Objects/abstract.c:2813; a `NULL` there is returned at :394-395), then
`iternext = *Py_TYPE(it)->tp_iternext` (:396, the library's `callIterNext`,
Objects/abstract.c:2873, which keeps the three outcomes the C body tests: an item, `NULL`
with no exception set, `NULL` with an exception set). The `for (;;)` loop (:398-412) tests
`item == NULL` (break, :400-401), `cmp = PyObject_IsTrue(item)` (:402, the library's
`pyIsTrue`, Objects/object.c:2139) with `cmp < 0` returning `NULL` (:404-407) and
`cmp == 0` returning `False` (:408-411). After the loop (:413-420) a pending exception is
cleared when it matches `StopIteration` (`PyErr_ExceptionMatches`, the library's
`excMatches`, and `PyErr_Clear`), any other exception returns `NULL`, and otherwise
`Py_RETURN_TRUE`.

The `Py_DECREF`s (:403, :405, :409, :413) are reference counts with no observable effect in
the model. `builtin_all` is registered with the clinic's one-object-argument convention, so
the call machinery rejects keywords and a wrong argument count before the body; `builtinAll`
is that calling convention followed by the body.
-/

namespace PyLean.Bltin.All

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- The `for (;;)` loop of `builtin_all`, Python/bltinmodule.c:398-412, over the three
outcomes `callIterNext` distinguishes. `f` is `*Py_TYPE(it)->tp_iternext` (:396). The fuel
bounds the number of items; running out is `.fuel`, not a Python outcome.

* an item (`:399-401`): `cmp = PyObject_IsTrue(item)` (`:402`, `rt.isTrue`); `cmp < 0`
  (the call raised) returns `NULL` (`:404-407`), `cmp == 0` returns `False` (`:408-411`),
  `cmp == 1` continues;
* `NULL` with no exception (`:400-401` break): the loop ends with `PyErr_Occurred()` false
  (`:414`), so `Py_RETURN_TRUE` (`:420`);
* `NULL` with exception `e` (`:400-401` break): `PyErr_Occurred()` is true (`:414`); a
  `StopIteration` (or subclass, `excMatches`, `:415`) is cleared (`PyErr_Clear`, `:416`) and
  `Py_RETURN_TRUE` (`:420`), any other exception returns `NULL` (`:418`). -/
def allLoop (rt : Rt) (f : SlotFn) (it : Val) : Nat → M Val
  | 0 => raise .fuel
  | fuel + 1 => fun w =>
    match callIterNext rt f it w with                      -- :399  item = iternext(it)
    | .ok (some item) w₁ =>                                 -- :399  item != NULL
      match rt.isTrue item w₁ with                          -- :402  cmp = PyObject_IsTrue(item)
      | .ok false w₂ => .ok (.bool false) w₂                -- :408-410  cmp == 0 → Py_RETURN_FALSE
      | .ok true w₂ => allLoop rt f it fuel w₂              -- :398  cmp == 1 → continue
      | .err e w₂ => .err e w₂                              -- :404-406  cmp < 0 → return NULL
    | .ok none w₁ => .ok (.bool true) w₁                    -- :400-401 break; :414 no error; :420 True
    | .err e w₁ =>                                          -- :400-401 break; :414 error set
      if excMatches w₁ e B.StopIteration then               -- :415  PyErr_ExceptionMatches(StopIteration)
        .ok (.bool true) w₁                                 -- :416  PyErr_Clear(); :420 Py_RETURN_TRUE
      else .err e w₁                                        -- :418  return NULL

/-- `builtin_all`, Python/bltinmodule.c:386-421, the body for an argument list the calling
convention has already checked: `it = PyObject_GetIter(iterable)` (:393-395, a `NULL` is
returned), `iternext = *Py_TYPE(it)->tp_iternext` (:396), then the loop (:398-420,
`allLoop`). -/
def allImpl (rt : Rt) (iterable : Val) : M Val := do
  let it ← rt.getIter iterable                              -- :393  it = PyObject_GetIter(iterable)
  let w ← getW
  match slotOf w (typeOf w it) .tp_iternext with             -- :396  iternext = *Py_TYPE(it)->tp_iternext
  | some f => allLoop rt f it iterFuel                       -- :398-420
  | none => gap%   -- unreachable: pyGetIter returned an iterator, so tp_iternext is set

/-- `builtin_all`'s calling convention followed by its body: the clinic's one-object-argument
convention rejects any keyword with "all() takes no keyword arguments" and a wrong argument
count with "all() takes exactly one argument (N given)" (Objects/methodobject.c, the clinic
wrapper of :385-387) before the body runs. -/
def builtinAll (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do typeErr "all() takes no keyword arguments"
  match args with
  | [iterable] => allImpl rt iterable
  | _ => typeErr s!"all() takes exactly one argument ({args.length} given)"

/-! ## The property -/

/-- What `builtin_all`'s docstring promises -- "Return True if bool(x) is True for all values
x in the iterable. If the iterable is empty, return True." (Python/bltinmodule.c:380-382) --
over every runtime and every world.

The result is pinned by the iteration over `tp_iternext`:

* the calling convention refuses any keyword ("all() takes no keyword arguments") and a wrong
  argument count ("all() takes exactly one argument (N given)") before the body runs;
* a non-iterable argument is `PyObject_GetIter`'s exception, unchanged (:393-395);
* otherwise the loop (:398-420) returns `False` as soon as `PyObject_IsTrue` of an item is `0`
  (:408-411), propagates a `PyObject_IsTrue` failure (:404-407) and a `tp_iternext` exception
  that is not `StopIteration` (:414-418), and returns `True` when the iterator ends (:400-401,
  :420) -- exhaustion with no exception pending, or a `StopIteration` that
  `PyErr_ExceptionMatches` accepts and `PyErr_Clear` drops (:415-416).

A model that always raised, or that always returned `True`, or that always returned `False`,
would not satisfy this. -/
def AllValue : Prop :=
  (∀ (rt : Rt) (w : World),
    (∀ (args : List Val) (kw : Kw), kw ≠ [] →
      builtinAll rt args kw w = (typeErr "all() takes no keyword arguments" : M Val) w) ∧
    (builtinAll rt [] [] w = (typeErr "all() takes exactly one argument (0 given)" : M Val) w) ∧
    (∀ (a b : Val) (rest : List Val),
      builtinAll rt (a :: b :: rest) [] w =
        (typeErr s!"all() takes exactly one argument ({(a :: b :: rest).length} given)"
          : M Val) w) ∧
    (∀ (iterable : Val),
      (∀ (e : PyErr) (w1 : World),
        rt.getIter iterable w = .err e w1 → builtinAll rt [iterable] [] w = .err e w1) ∧
      (∀ (it : Val) (w1 : World) (f : SlotFn),
        rt.getIter iterable w = .ok it w1 →
        slotOf w1 (typeOf w1 it) .tp_iternext = some f →
        builtinAll rt [iterable] [] w = allLoop rt f it iterFuel w1))) ∧
  (∀ (rt : Rt) (f : SlotFn) (it : Val) (w : World),
    allLoop rt f it 0 w = (raise .fuel : M Val) w) ∧
  (∀ (rt : Rt) (f : SlotFn) (it : Val) (m : Nat) (w : World),
    (∀ w1, callIterNext rt f it w = .ok none w1 →
      allLoop rt f it (m + 1) w = .ok (.bool true) w1) ∧
    (∀ e w1, callIterNext rt f it w = .err e w1 →
      (excMatches w1 e B.StopIteration = true →
        allLoop rt f it (m + 1) w = .ok (.bool true) w1) ∧
      (excMatches w1 e B.StopIteration = false →
        allLoop rt f it (m + 1) w = .err e w1)) ∧
    (∀ item w1, callIterNext rt f it w = .ok (some item) w1 →
      (∀ e w2, rt.isTrue item w1 = .err e w2 →
        allLoop rt f it (m + 1) w = .err e w2) ∧
      (∀ w2, rt.isTrue item w1 = .ok false w2 →
        allLoop rt f it (m + 1) w = .ok (.bool false) w2) ∧
      (∀ w2, rt.isTrue item w1 = .ok true w2 →
        allLoop rt f it (m + 1) w = allLoop rt f it m w2)))

theorem allValue_proven : AllValue := by
  constructor
  · -- the calling convention and the body, for every runtime and world
    intro rt w
    constructor
    · -- any keyword is refused before the body
      intro args kw hkw
      have hk : kw.isEmpty = false := by
        cases kw with
        | nil => exact (hkw rfl).elim
        | cons _ _ => rfl
      simp [builtinAll, hk, typeErr, raiseC]
    · constructor
      · -- no argument
        simp [builtinAll, typeErr, raiseC]
        rfl
      · constructor
        · -- two or more arguments
          intro a b rest
          simp [builtinAll, typeErr, raiseC]
        · -- one argument: PyObject_GetIter, then the loop
          intro iterable
          constructor
          · -- a failed PyObject_GetIter is returned unchanged (:393-395)
            intro e w1 h
            simp [builtinAll, allImpl, h]
          · -- a successful PyObject_GetIter runs the loop over tp_iternext (:396-420)
            intro it w1 f h hf
            simp [builtinAll, allImpl, h, hf]
  · constructor
    · -- the loop with no fuel left is the model's fuel, not a Python outcome
      intro rt f it w
      rfl
    · -- one pass of the loop, by the outcome of `callIterNext` and `rt.isTrue`
      intro rt f it m w
      constructor
      · -- NULL with no exception (:400-401 break, :414 no error, :420 True)
        intro w1 h
        simp [allLoop, h]
      · constructor
        · -- NULL with an exception: StopIteration is cleared, any other propagates
          intro e w1 h
          constructor
          · -- an exception matching StopIteration (:415-416 PyErr_Clear, :420 True)
            intro hmatch
            simp [allLoop, h, hmatch]
          · -- any other exception (:418 return NULL)
            intro hnomatch
            simp [allLoop, h, hnomatch]
        · -- an item: PyObject_IsTrue decides (:402-411) or the loop continues
          intro item w1 h
          constructor
          · -- PyObject_IsTrue raised (:404-406 return NULL)
            intro e w2 htrue
            simp [allLoop, h, htrue]
          · constructor
            · -- PyObject_IsTrue is 0 (:408-411 Py_RETURN_FALSE)
              intro w2 htrue
              simp [allLoop, h, htrue]
            · -- PyObject_IsTrue is 1 (:398 continue with one less fuel)
              intro w2 htrue
              simp [allLoop, h, htrue]

/-! ## Registry -/

def entries : List Entry := [
  { id := "bltin-all-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_all"]
    statement := "all() refuses keywords ('all() takes no keyword arguments') and a wrong argument count ('all() takes exactly one argument (N given)'); a non-iterable argument raises PyObject_GetIter's TypeError unchanged; otherwise all returns False as soon as PyObject_IsTrue of an item is 0, propagates a PyObject_IsTrue failure and a tp_iternext exception that is not StopIteration, and returns True when the iterator ends (exhaustion with no exception, or a StopIteration that PyErr_ExceptionMatches accepts and PyErr_Clear drops)."
    source := "Doc/library/functions.rst (all); docstring, Python/bltinmodule.c:380-382"
    status := .proven, prop := ``AllValue, thm := some ``allValue_proven }
]

/-! ## Difftest -/

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_all", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `all(...)` run `builtinAll`; the classes,
instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_all" => some (Scenario.runJson (fun n =>
      if n == "all" then some builtinAll else none) j)
  | _ => none

end PyLean.Bltin.All