import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Wrappers
import PyLean.Bltin.Scenario

/-!
`callable`, Python/bltinmodule.c:527-531, CPython 3.15.2, over the object model of `TypeObj`.
-/

namespace PyLean.Bltin.Callable

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_callable`, Python/bltinmodule.c:527-531:
`return PyBool_FromLong((long)PyCallable_Check(obj));`. `PyCallable_Check` (Objects/object.c:2179-2184,
`pyCallableCheck`) reads `Py_TYPE(x)->tp_call` and runs no Python code; `PyBool_FromLong` returns
`True` or `False` (Objects/boolobject.c). -/
def builtinCallable (obj : Val) : M Val := do
  let w ← getW
  pure (.bool (pyCallableCheck w obj))

/-- `callable(obj)`: "Return whether the object is callable (i.e., some kind of function). Note that
classes are callable, as are instances of classes with a __call__() method." (the docstring,
:520-523). For every object in every world: the result is a `bool`, `True` exactly when the type of
`obj` has a `tp_call` slot (a class has one through its metaclass, an instance of a class that
defines `__call__` through `slot_tp_call`), nothing is raised, no Python code runs, and the world is
unchanged. -/
def CallableValue : Prop :=
  ∀ (o : Val) (w : World),
    (∀ f, slotOf w (typeOf w o) .tp_call = some f → builtinCallable o w = .ok (.bool true) w) ∧
    (slotOf w (typeOf w o) .tp_call = none → builtinCallable o w = .ok (.bool false) w)

theorem callableValue_proven : CallableValue := by
  intro o w
  constructor
  · intro f h
    simp [builtinCallable, pyCallableCheck, h]
  · intro h
    simp [builtinCallable, pyCallableCheck, h]

/-- The interpreter's `callable` (`callBuiltin`, TypeObj/Call.lean) is `builtinCallable` after the
clinic's one-argument check, so the `typeobj` difftest of `callable` checks this model too. -/
theorem callBuiltin_callable (rt : Rt) (self : Option Val) (o : Val) (kw : Kw) (owner : Option Addr) :
    callBuiltin rt .callable self [o] kw owner =
      (checkBuiltinArgs .callable self [o] kw owner >>= fun _ => builtinCallable o) := by
  funext w
  simp only [callBuiltin, builtinCallable, pyCallableCheck, M.bind_app, getW_app]

def entries : List Entry := [
  { id := "bltin-callable-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_callable"]
    statement := "callable(obj) is True exactly when type(obj) has a tp_call slot (classes through their metaclass, instances of classes defining __call__), False otherwise; it never raises, runs no Python code and changes nothing."
    source := "docstring, Python/bltinmodule.c:520-523"
    status := .proven, prop := ``CallableValue, thm := some ``callableValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_callable", "codes": .., "main": ..}`: a `typeobj`
scenario whose top-level probes of `callable(...)` run `builtinCallable`. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_callable" => some (Scenario.runJson (fun n =>
      if n == "callable" then some (fun _ args _ =>
        match args with
        | [o] => builtinCallable o
        | _ => typeErr s!"callable() takes exactly one argument ({args.length} given)")
      else none) j)
  | _ => none

end PyLean.Bltin.Callable
