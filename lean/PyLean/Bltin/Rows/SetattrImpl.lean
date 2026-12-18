import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.Bltin.Scenario

/-!
`builtin_setattr_impl`, Python/bltinmodule.c:1816-1823, CPython 3.15.2.

The body is one call: `PyObject_SetAttr(obj, name, value)` (:1820), whose model in
`PyLean.TypeObj` is `pySetAttr` (Objects/object.c:1509, dispatching on `tp_setattro`).
Before any slot runs, `PyObject_SetAttr` checks that the name is a `str`
(Objects/object.c:1524-1528), which is `attrName`; a `str` subclass passes (`strOf`).
Success is `Py_RETURN_NONE` (:1822), and a failure is `return NULL` (:1821): the exception
propagates exactly as `PyObject_SetAttr` left it.

The clinic signature `obj: object / name: object / value: object /`
(Python/bltinmodule.c:1802-1808) makes the three parameters positional-only with no
defaults, and the builtin takes no keywords: the wrapper rejects keywords, then
`_PyArg_CheckPositional` counts the arguments (clinic/bltinmodule.c.h:783).
-/

namespace PyLean.Bltin.SetattrImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_setattr_impl`, Python/bltinmodule.c:1816-1823, for an argument list the
clinic has already unpacked: `obj.name = value`. The name must be a `str`
(`attrName`, PyObject_SetAttr's own pre-slot check, Objects/object.c:1524-1528), the value is
passed through unchanged to `tp_setattro`, and the result is `None` on success. -/
def setattrImpl (rt : Rt) (obj name value : Val) : M Val := do
  let n ← attrName name               -- Objects/object.c:1524-1528 (PyObject_SetAttr)
  pySetAttr rt obj n (some value)     -- :1820 PyObject_SetAttr(obj, name, value);
                                      -- :1821 `!= 0 -> return NULL`, i.e. M's error bind
  pure .none                          -- :1822 Py_RETURN_NONE

/-- `setattr(obj, name, value)`: the clinic wrapper of `setattrImpl` plus the body.
`obj`, `name` and `value` are three positional-only parameters without defaults
(Python/bltinmodule.c:1802-1808) and the `METH_FASTCALL` entry point takes no
keywords, so a keyword is a `TypeError` before anything else, and the count check
(`_PyArg_CheckPositional`, clinic/bltinmodule.c.h:783) names the missing or extra
arguments. -/
def builtinSetattr (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do
    typeErr "setattr() takes no keyword arguments"
  match args with
  | [obj, name, value] => setattrImpl rt obj name value
  | _ => typeErr s!"setattr expected 3 arguments, got {args.length}"

/-- What the docstring (Python/bltinmodule.c:1810-1812) promises: **`setattr(x, name,
v)` is exactly `x.name = v`**, which is `PyObject_SetAttr(x, name, v)` (`pySetAttr`),
followed by `None`. Over every world and every `rt`:

* for three arguments with a `str` name (a `str` subclass included), the result and the
  resulting world are those of `pySetAttr` with the value itself and the name's text:
  `.none` when the assignment succeeded, and the assignment's own exception unchanged
  when it failed (the class's `__setattr__`, a descriptor's `__set__`, or any user code
  they call may raise, and its exception is the builtin's);
* for a name that is not a `str` the assignment is never attempted: `TypeError`
  "attribute name must be string, not '<type>'" (the check `PyObject_SetAttr` makes
  first, Objects/object.c:1524-1528);
* any keyword, and any number of positional arguments other than three, are the
  `TypeError`s of the clinic/`METH_FASTCALL` wrapper, before any attribute is touched. -/
def SetattrIsAssignment : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ (obj name value : Val),
      builtinSetattr rt [obj, name, value] [] w =
        match strOf w name with
        | none =>
          (typeErr s!"attribute name must be string, not '{trunc 200 (typeName w name)}'" : M Val) w
        | some n =>
          match pySetAttr rt obj n (some value) w with
          | .ok _ w₁ => .ok .none w₁
          | .err e w₁ => .err e w₁) ∧
    (∀ (args : List Val) (kw : Kw), kw ≠ [] →
      builtinSetattr rt args kw w =
        (typeErr "setattr() takes no keyword arguments" : M Val) w) ∧
    (∀ (args : List Val), args.length ≠ 3 →
      builtinSetattr rt args [] w =
        (typeErr s!"setattr expected 3 arguments, got {args.length}" : M Val) w)

theorem setattrIsAssignment_proven : SetattrIsAssignment := by
  intro rt w
  refine ⟨?_, ?_, ?_⟩
  · intro obj name value
    cases hs : strOf w name with
    | some n =>
      simp only [builtinSetattr, List.isEmpty_nil, ite_true, setattrImpl, attrName,
        M.bind_app, getW_app, M.pure_app, hs]
      cases h : pySetAttr rt obj n (some value) w <;> rfl
    | none =>
      simp [builtinSetattr, List.isEmpty_nil, setattrImpl, attrName, M.bind_app, getW_app,
        hs, typeErr, raiseC]
  · intro args kw hkw
    have hk : kw.isEmpty = false := by
      cases kw with
      | nil => exact (hkw rfl).elim
      | cons _ _ => rfl
    simp [builtinSetattr, hk, typeErr, raiseC]
  · intro args hlen
    match args with
    | [] => simp [builtinSetattr, typeErr, raiseC]
    | [_] => simp [builtinSetattr, typeErr, raiseC]
    | [_, _] => simp [builtinSetattr, typeErr, raiseC]
    | _ :: _ :: _ :: _ :: _ => simp [builtinSetattr, typeErr, raiseC]
    | [_, _, _] => exact (hlen rfl).elim

def entries : List Entry := [
  { id := "bltin-setattr-impl", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_setattr_impl"]
    statement := "setattr(x, name, v) is exactly the attribute assignment PyObject_SetAttr(x, name, v) followed by None, with PyObject_SetAttr modelled by pySetAttr (tp_setattro dispatch, including the 'object has no attributes' and 'only read-only attributes' TypeErrors and user __setattr__/descriptors): the value is passed unchanged, a successful assignment gives None and a failing one gives its exception unchanged; a name that is not a str is the TypeError 'attribute name must be string, not ...' before any slot runs; and any keyword or any argument count other than three is a TypeError of the three positional-only parameters."
    source := "docstring, Python/bltinmodule.c:1810-1812 ('setattr(x, 'y', v) is equivalent to ``x.y = v``')"
    status := .proven, prop := ``SetattrIsAssignment, thm := some ``setattrIsAssignment_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_setattr_impl", ...}`: a `typeobj`
scenario whose top-level probes of `setattr(...)` run `builtinSetattr`; classes,
instances and the other statements run as `PyLean.TypeObj` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_setattr_impl" =>
    some (Scenario.runJson (fun n => if n == "setattr" then some builtinSetattr else none) j)
  | _ => none

end PyLean.Bltin.SetattrImpl
