import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.Bltin.Scenario

/-!
`builtin_issubclass_impl`, Python/bltinmodule.c:3158-3168, CPython 3.15.2, together with
the clinic wrapper `builtin_issubclass` (clinic/bltinmodule.c.h:1373-1389), over the
`TypeObj` object model (`Rt`, `World`, `M`).

`issubclass(cls, class_or_tuple)` is one call to `PyObject_IsSubclass` (the library's
`pyIsSubclass`), whose result `PyBool_FromLong` turns into a `bool`. Everything
interesting — a metaclass `__subclasscheck__`, a tuple of classes, a union, a non-class
argument — happens inside `PyObject_IsSubclass`; an exception raised on any of those paths
propagates through `M` the way C propagates `NULL`.
-/

namespace PyLean.Bltin.IssubclassImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_issubclass_impl`, Python/bltinmodule.c:3158-3168.
`retval = PyObject_IsSubclass(cls, class_or_tuple);` (:3164); `if (retval < 0) return NULL;`
(:3165-3166) is the error path of `M`, taken by the bind below; `return
PyBool_FromLong(retval);` (:3167) is `.bool` of the result. -/
def builtinIssubclassImpl (rt : Rt) (cls cot : Val) : M Val := do
  let b ← pyIsSubclass rt cls cot      -- Python/bltinmodule.c:3164-3166
  pure (.bool b)                        -- Python/bltinmodule.c:3167

/-- `builtin_issubclass`, the clinic wrapper, clinic/bltinmodule.c.h:1373-1389.
`_PyArg_CheckPositional("issubclass", nargs, 2, 2)` (:1380) rejects a count other than 2;
`cls = args[0]` (:1383), `class_or_tuple = args[1]` (:1384);
`builtin_issubclass_impl(module, cls, class_or_tuple)` (:1385). `issubclass` is a
`METH_FASTCALL` method without `METH_KEYWORDS`, so the vectorcall machinery rejects any
keyword before the wrapper runs. -/
def builtinIssubclass (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do
    typeErr "issubclass() takes no keyword arguments"
  match args with
  | [cls, cot] => builtinIssubclassImpl rt cls cot   -- clinic/bltinmodule.c.h:1385
  | _ => typeErr s!"issubclass expected 2 arguments, got {args.length}"
    -- clinic/bltinmodule.c.h:1380, `_PyArg_CheckPositional` with min = max = 2

/-- What the docstring promises of `builtin_issubclass_impl`, over every world and every
runtime: it is `PyBool_FromLong` of `PyObject_IsSubclass`, so the result is the `bool` the
subclass check computed — `True` or `False`, never another value — and an exception raised
on the `PyObject_IsSubclass` path propagates unchanged. -/
def IssubclassValue : Prop :=
  ∀ (rt : Rt) (cls cot : Val) (w : World),
    (∀ b w₁, pyIsSubclass rt cls cot w = .ok b w₁ →
      builtinIssubclassImpl rt cls cot w = .ok (.bool b) w₁) ∧
    (∀ e w₁, pyIsSubclass rt cls cot w = .err e w₁ →
      builtinIssubclassImpl rt cls cot w = .err e w₁)

theorem issubclassValue_proven : IssubclassValue := by
  intro rt cls cot w
  refine ⟨?_, ?_⟩
  · intro b w₁ h
    simp [builtinIssubclassImpl, h]
  · intro e w₁ h
    simp [builtinIssubclassImpl, h]

def entries : List Entry := [
  { id := "bltin-issubclass-impl-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_issubclass_impl"]
    statement := "For every runtime, every cls and class_or_tuple, every world, builtin_issubclass_impl is PyBool_FromLong(PyObject_IsSubclass(cls, class_or_tuple)): the result is the True/False bool of the subclass check and never another value, and an exception raised on the PyObject_IsSubclass path propagates unchanged."
    source := "docstring, Python/bltinmodule.c:3150-3154"
    status := .proven, prop := ``IssubclassValue, thm := some ``issubclassValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_issubclass_impl", ...}`: a `typeobj`
scenario whose top-level `issubclass(...)` probes run `builtinIssubclass`. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_issubclass_impl" => some (Scenario.runJson (fun n =>
      if n == "issubclass" then some builtinIssubclass else none) j)
  | _ => none

end PyLean.Bltin.IssubclassImpl
