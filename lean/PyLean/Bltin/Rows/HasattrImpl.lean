import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.Bltin.Scenario

/-!
`builtin_hasattr_impl`, Python/bltinmodule.c:1390-1403, CPython 3.15.2.
-/

namespace PyLean.Bltin.HasattrImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_hasattr_impl`, Python/bltinmodule.c:1390-1403: the clinic's two
positional-only arguments, then `PyObject_GetOptionalAttr(obj, name, &v)` (:1395).
A negative result is an exception and is returned (:1396); `v == NULL` means the lookup
reported the attribute missing and gives `False` (:1398-1399); otherwise the value is
decref'd and the result is `True` (:1401-1402). The lookup's model is
`pyGetOptionalAttr` (Objects/object.c:1393); the name check it makes on a non-`str`
name is `attrName` (Objects/object.c:1397-1402). -/
def builtinHasattr (rt : Rt) (obj name : Val) : M Val := do
  let n ← attrName name                    -- :1395 (name must be a str)
  match ← pyGetOptionalAttr rt obj n with  -- :1395 PyObject_GetOptionalAttr
  | none => pure (.bool false)             -- :1398-1399 Py_RETURN_FALSE
  | some _ => pure (.bool true)            -- :1401-1402 Py_DECREF(v); Py_RETURN_TRUE

/-- `hasattr(obj, name)`: "Return whether the object has an attribute with the given name.
This is done by calling getattr(obj, name) and catching AttributeError." (docstring,
Python/bltinmodule.c:1384-1386). Over every world and every `rt`: `PyObject_GetOptionalAttr`
answers `some v` exactly when the attribute is found (the lookup may run user code, raise,
or change the world), and then `hasattr` is `True` in that same world without inspecting
`v`; it answers `none` exactly when the lookup reports the attribute missing (including
after it caught an `AttributeError`) and then `hasattr` is `False`; any other exception
propagates unchanged with the world the lookup left; a name that is not a `str` raises the
lookup's `TypeError` naming its type. -/
def HasattrValue : Prop :=
  ∀ (rt : Rt) (obj name : Val) (w : World),
    (∀ n, strOf w name = some n →
      (∀ v w₁, pyGetOptionalAttr rt obj n w = .ok (some v) w₁ →
        builtinHasattr rt obj name w = .ok (.bool true) w₁) ∧
      (∀ w₁, pyGetOptionalAttr rt obj n w = .ok none w₁ →
        builtinHasattr rt obj name w = .ok (.bool false) w₁) ∧
      (∀ e w₁, pyGetOptionalAttr rt obj n w = .err e w₁ →
        builtinHasattr rt obj name w = .err e w₁)) ∧
    (strOf w name = none →
      builtinHasattr rt obj name w =
        (typeErr s!"attribute name must be string, not '{trunc 200 (typeName w name)}'" : M Val) w)

theorem hasattrValue_proven : HasattrValue := by
  intro rt obj name w
  constructor
  · intro n hn
    constructor
    · intro v w₁ h
      simp [builtinHasattr, attrName, hn, h]
    · constructor
      · intro w₁ h
        simp [builtinHasattr, attrName, hn, h]
      · intro e w₁ h
        simp [builtinHasattr, attrName, hn, h]
  · intro hn
    simp [builtinHasattr, attrName, hn, typeErr, raiseC]

/-- The clinic wrapper around `builtin_hasattr_impl`: `hasattr` takes exactly two
positional-only arguments and no keywords (Python/bltinmodule.c:1377-1390). -/
def hasattrCall (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do typeErr "hasattr() takes no keyword arguments"
  match args with
  | [o, n] => builtinHasattr rt o n
  | _ => typeErr s!"hasattr expected 2 arguments, got {args.length}"

def entries : List Entry := [
  { id := "bltin-hasattr-impl", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_hasattr_impl"]
    statement := "hasattr(obj, name) is True when PyObject_GetOptionalAttr finds the attribute (whatever the found value is) and False when it reports it missing (after an AttributeError or for a type with no lookup); any other exception from the lookup propagates with the world it left, and a non-str name raises TypeError naming its type."
    source := "docstring, Python/bltinmodule.c:1384-1386"
    status := .proven, prop := ``HasattrValue, thm := some ``hasattrValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_hasattr_impl", "codes": .., "main": ..}`:
a `typeobj` scenario whose top-level probes of `hasattr(...)` run `hasattrCall`. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_hasattr_impl" => some (Scenario.runJson (fun n =>
      if n == "hasattr" then some hasattrCall else none) j)
  | _ => none

end PyLean.Bltin.HasattrImpl
