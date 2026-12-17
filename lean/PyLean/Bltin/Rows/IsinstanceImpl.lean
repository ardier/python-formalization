import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.Bltin.Scenario

/-!
`builtin_isinstance_impl`, Python/bltinmodule.c:3130-3140, CPython 3.15.2, together with
the clinic wrapper `builtin_isinstance` (clinic/bltinmodule.c.h:1338-1354), over the
`TypeObj` object model (`Rt`, `World`, `M`).

`isinstance(obj, class_or_tuple)` is one call to `PyObject_IsInstance` (the library's
`pyIsInstance`), whose result `PyBool_FromLong` turns into a `bool`. Everything
interesting — a metaclass `__instancecheck__`, an object `__class__`, a tuple of classes,
a union, a non-class second argument — happens inside `PyObject_IsInstance`; an exception
raised on any of those paths propagates through `M` the way C propagates `NULL`.
-/

namespace PyLean.Bltin.IsinstanceImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_isinstance_impl`, Python/bltinmodule.c:3130-3140.
`retval = PyObject_IsInstance(obj, class_or_tuple);` (:3136); `if (retval < 0) return NULL;`
(:3137-3138) is the error path of `M`, taken by the bind below; `return
PyBool_FromLong(retval);` (:3139) is `.bool` of the result. -/
def builtinIsinstanceImpl (rt : Rt) (obj cls : Val) : M Val := do
  let b ← pyIsInstance rt obj cls      -- Python/bltinmodule.c:3136-3138
  pure (.bool b)                        -- Python/bltinmodule.c:3139

/-- `builtin_isinstance`, the clinic wrapper, clinic/bltinmodule.c.h:1338-1354.
`_PyArg_CheckPositional("isinstance", nargs, 2, 2)` (:1345) rejects a count other than 2;
`obj = args[0]` (:1348), `class_or_tuple = args[1]` (:1349);
`builtin_isinstance_impl(module, obj, class_or_tuple)` (:1350). `isinstance` is a
`METH_FASTCALL` method without `METH_KEYWORDS`, so the vectorcall machinery rejects any
keyword before the wrapper runs. -/
def builtinIsinstance (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do
    typeErr "isinstance() takes no keyword arguments"
  match args with
  | [obj, cls] => builtinIsinstanceImpl rt obj cls   -- clinic/bltinmodule.c.h:1350
  | _ => typeErr s!"isinstance expected 2 arguments, got {args.length}"
    -- clinic/bltinmodule.c.h:1345, `_PyArg_CheckPositional` with min = max = 2

/-- What the docstring promises of `builtin_isinstance_impl`, over every world and every
runtime: it is `PyBool_FromLong` of `PyObject_IsInstance`, so the result is the `bool` the
instance check computed — `True` or `False`, never another value — and an exception raised
on the `PyObject_IsInstance` path propagates unchanged. -/
def IsinstanceValue : Prop :=
  ∀ (rt : Rt) (obj cls : Val) (w : World),
    (∀ b w₁, pyIsInstance rt obj cls w = .ok b w₁ →
      builtinIsinstanceImpl rt obj cls w = .ok (.bool b) w₁) ∧
    (∀ e w₁, pyIsInstance rt obj cls w = .err e w₁ →
      builtinIsinstanceImpl rt obj cls w = .err e w₁)

theorem isinstanceValue_proven : IsinstanceValue := by
  intro rt obj cls w
  refine ⟨?_, ?_⟩
  · intro b w₁ h
    simp [builtinIsinstanceImpl, h]
  · intro e w₁ h
    simp [builtinIsinstanceImpl, h]

def entries : List Entry := [
  { id := "bltin-isinstance-impl-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_isinstance_impl"]
    statement := "For every object, every class_or_tuple, every world and every runtime, builtin_isinstance_impl is PyBool_FromLong(PyObject_IsInstance(obj, class_or_tuple)): the result is the True/False bool of the instance check and never another value, and an exception raised on the PyObject_IsInstance path propagates unchanged."
    source := "docstring, Python/bltinmodule.c:3122-3126"
    status := .proven, prop := ``IsinstanceValue, thm := some ``isinstanceValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_isinstance_impl", ...}`: a `typeobj`
scenario whose top-level `isinstance(...)` probes run `builtinIsinstance`. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_isinstance_impl" => some (Scenario.runJson (fun n =>
      if n == "isinstance" then some builtinIsinstance else none) j)
  | _ => none

end PyLean.Bltin.IsinstanceImpl
