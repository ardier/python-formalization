import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.Bltin.Scenario

/-!
`builtin_any`, Python/bltinmodule.c:435-470, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body is `it = PyObject_GetIter(iterable)` (:442, the library's `pyGetIter`,
Objects/abstract.c:2813; a `NULL` there is returned at :443-444), then
`iternext = *Py_TYPE(it)->tp_iternext` (:445, the library's `callIterNext`,
Objects/abstract.c:2873, which keeps the three outcomes the C body tests: an item, `NULL`
with no exception set, `NULL` with an exception set). The `for (;;)` loop (:447-461) tests
`item == NULL` (break, :449-450), `cmp = PyObject_IsTrue(item)` (:451, the library's
`pyIsTrue`, Objects/object.c:2139) with `cmp < 0` returning `NULL` (:453-456) and
`cmp > 0` returning `True` (:457-460). After the loop (:462-469) a pending exception is
cleared when it matches `StopIteration` (`PyErr_ExceptionMatches`, the library's
`excMatches`, and `PyErr_Clear`), any other exception returns `NULL`, and otherwise
`Py_RETURN_FALSE`.

The `Py_DECREF`s (:452, :454, :458, :462) are reference counts with no observable effect in
the model. `builtin_any` is registered with the clinic's one-object-argument convention, so
the call machinery rejects keywords and a wrong argument count before the body; `builtinAny`
is that calling convention followed by the body.
-/

namespace PyLean.Bltin.Any

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- The `for (;;)` loop of `builtin_any`, Python/bltinmodule.c:447-461, over the three
outcomes `callIterNext` distinguishes. `f` is `*Py_TYPE(it)->tp_iternext` (:445). The fuel
bounds the number of items; running out is `.fuel`, not a Python outcome.

* an item (`:448-450`): `cmp = PyObject_IsTrue(item)` (`:451`, `rt.isTrue`); `cmp < 0`
  (the call raised) returns `NULL` (`:453-456`), `cmp > 0` returns `True` (`:457-460`),
  `cmp == 0` continues;
* `NULL` with no exception (`:449-450` break): the loop ends with `PyErr_Occurred()` false
  (`:463`), so `Py_RETURN_FALSE` (`:469`);
* `NULL` with exception `e` (`:449-450` break): `PyErr_Occurred()` is true (`:463`); a
  `StopIteration` (or subclass, `excMatches`, `:464`) is cleared (`PyErr_Clear`, `:465`) and
  `Py_RETURN_FALSE` (`:469`), any other exception returns `NULL` (`:467`). -/
def anyLoop (rt : Rt) (f : SlotFn) (it : Val) : Nat → M Val
  | 0 => raise .fuel
  | fuel + 1 => fun w =>
    match callIterNext rt f it w with                      -- :448  item = iternext(it)
    | .ok (some item) w₁ =>                                 -- :448  item != NULL
      match rt.isTrue item w₁ with                          -- :451  cmp = PyObject_IsTrue(item)
      | .err e w₂ => .err e w₂                              -- :453-455  cmp < 0 → return NULL
      | .ok true w₂ => .ok (.bool true) w₂                  -- :457-459  cmp > 0 → Py_RETURN_TRUE
      | .ok false w₂ => anyLoop rt f it fuel w₂             -- :447  cmp == 0 → continue
    | .ok none w₁ => .ok (.bool false) w₁                   -- :449-450 break; :463 no error; :469 False
    | .err e w₁ =>                                          -- :449-450 break; :463 error set
      if excMatches w₁ e B.StopIteration then               -- :464  PyErr_ExceptionMatches(StopIteration)
        .ok (.bool false) w₁                                 -- :465  PyErr_Clear(); :469 Py_RETURN_FALSE
      else .err e w₁                                        -- :467  return NULL

/-- `builtin_any`, Python/bltinmodule.c:435-470, the body for an argument list the calling
convention has already checked: `it = PyObject_GetIter(iterable)` (:442-444, a `NULL` is
returned), `iternext = *Py_TYPE(it)->tp_iternext` (:445), then the loop (:447-469,
`anyLoop`). -/
def anyImpl (rt : Rt) (iterable : Val) : M Val := do
  let it ← rt.getIter iterable                              -- :442  it = PyObject_GetIter(iterable)
  let w ← getW
  match slotOf w (typeOf w it) .tp_iternext with             -- :445  iternext = *Py_TYPE(it)->tp_iternext
  | some f => anyLoop rt f it iterFuel                       -- :447-469
  | none => gap%   -- unreachable: pyGetIter returned an iterator, so tp_iternext is set

/-- `builtin_any`'s calling convention followed by its body: the clinic's one-object-argument
convention rejects any keyword with "any() takes no keyword arguments" and a wrong argument
count with "any() takes exactly one argument (N given)" (Objects/methodobject.c, the clinic
wrapper of :434-436) before the body runs. -/
def builtinAny (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do typeErr "any() takes no keyword arguments"
  match args with
  | [iterable] => anyImpl rt iterable
  | _ => typeErr s!"any() takes exactly one argument ({args.length} given)"

/-! ## The property -/

/-- What `builtin_any`'s docstring promises -- "Return True if bool(x) is True for any x in
the iterable. If the iterable is empty, return False." (Python/bltinmodule.c:429-431) --
over every runtime and every world.

The result is pinned by the iteration over `tp_iternext`:

* the calling convention refuses any keyword ("any() takes no keyword arguments") and a wrong
  argument count ("any() takes exactly one argument (N given)") before the body runs;
* a non-iterable argument is `PyObject_GetIter`'s exception, unchanged (:442-444);
* otherwise the loop (:447-469) returns `True` as soon as `PyObject_IsTrue` of an item is
  nonzero (:457-460), propagates a `PyObject_IsTrue` failure (:453-456) and a `tp_iternext`
  exception that is not `StopIteration` (:463-467), and returns `False` when the iterator ends
  (:449-450, :469) -- exhaustion with no exception pending, or a `StopIteration` that
  `PyErr_ExceptionMatches` accepts and `PyErr_Clear` drops (:464-465).

A model that always raised, or that always returned `True`, or that always returned `False`,
would not satisfy this. -/
def AnyValue : Prop :=
  (∀ (rt : Rt) (w : World),
    (∀ (args : List Val) (kw : Kw), kw ≠ [] →
      builtinAny rt args kw w = (typeErr "any() takes no keyword arguments" : M Val) w) ∧
    (builtinAny rt [] [] w = (typeErr "any() takes exactly one argument (0 given)" : M Val) w) ∧
    (∀ (a b : Val) (rest : List Val),
      builtinAny rt (a :: b :: rest) [] w =
        (typeErr s!"any() takes exactly one argument ({(a :: b :: rest).length} given)"
          : M Val) w) ∧
    (∀ (iterable : Val),
      (∀ (e : PyErr) (w1 : World),
        rt.getIter iterable w = .err e w1 → builtinAny rt [iterable] [] w = .err e w1) ∧
      (∀ (it : Val) (w1 : World) (f : SlotFn),
        rt.getIter iterable w = .ok it w1 →
        slotOf w1 (typeOf w1 it) .tp_iternext = some f →
        builtinAny rt [iterable] [] w = anyLoop rt f it iterFuel w1))) ∧
  (∀ (rt : Rt) (f : SlotFn) (it : Val) (w : World),
    anyLoop rt f it 0 w = (raise .fuel : M Val) w) ∧
  (∀ (rt : Rt) (f : SlotFn) (it : Val) (m : Nat) (w : World),
    (∀ w1, callIterNext rt f it w = .ok none w1 →
      anyLoop rt f it (m + 1) w = .ok (.bool false) w1) ∧
    (∀ e w1, callIterNext rt f it w = .err e w1 →
      (excMatches w1 e B.StopIteration = true →
        anyLoop rt f it (m + 1) w = .ok (.bool false) w1) ∧
      (excMatches w1 e B.StopIteration = false →
        anyLoop rt f it (m + 1) w = .err e w1)) ∧
    (∀ item w1, callIterNext rt f it w = .ok (some item) w1 →
      (∀ e w2, rt.isTrue item w1 = .err e w2 →
        anyLoop rt f it (m + 1) w = .err e w2) ∧
      (∀ w2, rt.isTrue item w1 = .ok true w2 →
        anyLoop rt f it (m + 1) w = .ok (.bool true) w2) ∧
      (∀ w2, rt.isTrue item w1 = .ok false w2 →
        anyLoop rt f it (m + 1) w = anyLoop rt f it m w2)))

theorem anyValue_proven : AnyValue := by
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
      simp [builtinAny, hk, typeErr, raiseC]
    · constructor
      · -- no argument
        simp [builtinAny, typeErr, raiseC]
        rfl
      · constructor
        · -- two or more arguments
          intro a b rest
          simp [builtinAny, typeErr, raiseC]
        · -- one argument: PyObject_GetIter, then the loop
          intro iterable
          constructor
          · -- a failed PyObject_GetIter is returned unchanged (:442-444)
            intro e w1 h
            simp [builtinAny, anyImpl, h]
          · -- a successful PyObject_GetIter runs the loop over tp_iternext (:445-469)
            intro it w1 f h hf
            simp [builtinAny, anyImpl, h, hf]
  · constructor
    · -- the loop with no fuel left is the model's fuel, not a Python outcome
      intro rt f it w
      rfl
    · -- one pass of the loop, by the outcome of `callIterNext` and `rt.isTrue`
      intro rt f it m w
      constructor
      · -- NULL with no exception (:449-450 break, :463 no error, :469 False)
        intro w1 h
        simp [anyLoop, h]
      · constructor
        · -- NULL with an exception: StopIteration is cleared, any other propagates
          intro e w1 h
          constructor
          · -- an exception matching StopIteration (:464-465 PyErr_Clear, :469 False)
            intro hmatch
            simp [anyLoop, h, hmatch]
          · -- any other exception (:467 return NULL)
            intro hnomatch
            simp [anyLoop, h, hnomatch]
        · -- an item: PyObject_IsTrue decides (:451-460) or the loop continues
          intro item w1 h
          constructor
          · -- PyObject_IsTrue raised (:453-455 return NULL)
            intro e w2 htrue
            simp [anyLoop, h, htrue]
          · constructor
            · -- PyObject_IsTrue is nonzero (:457-459 Py_RETURN_TRUE)
              intro w2 htrue
              simp [anyLoop, h, htrue]
            · -- PyObject_IsTrue is 0 (:447 continue with one less fuel)
              intro w2 htrue
              simp [anyLoop, h, htrue]

/-! ## Registry -/

def entries : List Entry := [
  { id := "bltin-any-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_any"]
    statement := "any() refuses keywords ('any() takes no keyword arguments') and a wrong argument count ('any() takes exactly one argument (N given)'); a non-iterable argument raises PyObject_GetIter's TypeError unchanged; otherwise any returns True as soon as PyObject_IsTrue of an item is nonzero, propagates a PyObject_IsTrue failure and a tp_iternext exception that is not StopIteration, and returns False when the iterator ends (exhaustion with no exception, or a StopIteration that PyErr_ExceptionMatches accepts and PyErr_Clear drops)."
    source := "Doc/library/functions.rst (any); docstring, Python/bltinmodule.c:429-431"
    status := .proven, prop := ``AnyValue, thm := some ``anyValue_proven }
]

/-! ## Difftest -/

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_any", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `any(...)` run `builtinAny`; the classes,
instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_any" => some (Scenario.runJson (fun n =>
      if n == "any" then some builtinAny else none) j)
  | _ => none

end PyLean.Bltin.Any
