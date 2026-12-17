import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Wrappers
import PyLean.Bltin.Scenario

/-!
`builtin_delattr_impl`, Python/bltinmodule.c:1839-1846, CPython 3.15.2.

The body is one call: `PyObject_DelAttr(obj, name)` (:1842), whose model in
`PyLean.TypeObj` is `pyDelAttr` (TypeObj/Wrappers.lean:20, `PyObject_SetAttr` with NULL,
dispatching on `tp_setattro`). Before any slot runs, CPython checks that the name is a
`str` (the check `PyObject_SetAttr` makes on a non-`str` name), which is `attrName`; a
`str` subclass passes (`strOf`). Success is `Py_RETURN_NONE` (:1845), and a failure is
`return NULL` (:1843): the exception propagates exactly as `PyObject_DelAttr` left it.

The clinic signature `obj: object / name: object /` (Python/bltinmodule.c:1826-1832)
makes the two parameters positional-only with no defaults, and the builtin takes no
keywords: the `METH_FASTCALL` wrapper rejects keywords, then `_PyArg_CheckPositional`
("delattr", nargs, 2, 2) (clinic/bltinmodule.c.h:816) counts the arguments.
-/

namespace PyLean.Bltin.DelattrImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_delattr_impl`, Python/bltinmodule.c:1839-1846, for an argument list the
clinic has already unpacked: `del obj.name`. The name must be a `str` (the check
`PyObject_SetAttr` makes before any slot runs), the deletion is `PyObject_DelAttr`
(`pyDelAttr`), and the result is `None` on success. -/
def delattrImpl (rt : Rt) (obj name : Val) : M Val := do
  let n ← attrName name               -- `name` must be a str: the check PyObject_SetAttr
                                      -- makes on a non-`str` name, before any slot runs
  pyDelAttr rt obj n                  -- :1842 PyObject_DelAttr(obj, name); a negative result
                                      -- is :1843 `return NULL`, i.e. M's error bind
  pure .none                          -- :1845 Py_RETURN_NONE

/-- `delattr(obj, name)`: the clinic wrapper of `delattrImpl` plus the body. `obj` and
`name` are two positional-only parameters without defaults
(Python/bltinmodule.c:1826-1832) and the `METH_FASTCALL` entry point takes no keywords,
so a keyword is a `TypeError` before anything else, and the count check
(`_PyArg_CheckPositional`, clinic/bltinmodule.c.h:816) gives the argument-count error. -/
def builtinDelattr (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do
    typeErr "delattr() takes no keyword arguments"   -- METH_FASTCALL: no keywords accepted
  match args with
  | [obj, name] => delattrImpl rt obj name           -- c.h:819-821 obj=args[0], name=args[1]
  | _ => typeErr s!"delattr expected 2 arguments, got {args.length}"
                                      -- c.h:816 _PyArg_CheckPositional("delattr", nargs, 2, 2)

/-- What the docstring (Python/bltinmodule.c:1833-1835) promises: **`delattr(x, name)`
is exactly `del x.name`**, which is `PyObject_DelAttr(x, name)` (`pyDelAttr`, i.e.
`rt.setAttr` with no value), followed by `None`. Over every world and every `rt`:

* for two arguments with a `str` name (a `str` subclass included), the result and the
  resulting world are those of `pyDelAttr` with the name's text: `.none` when the
  deletion succeeded, and the deletion's own exception unchanged when it failed (the
  class's `__delattr__`, a descriptor's `__delete__`, or any user code they call may
  raise, and its exception is the builtin's);
* for a name that is not a `str` the deletion is never attempted: `TypeError`
  "attribute name must be string, not '<type>'" (the check `PyObject_SetAttr` makes
  first);
* any keyword, and any number of positional arguments other than two, are the
  `TypeError`s of the clinic/`METH_FASTCALL` wrapper, before any attribute is touched. -/
def DelattrIsDelete : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ (obj name : Val),
      builtinDelattr rt [obj, name] [] w =
        match strOf w name with
        | none =>
          (typeErr s!"attribute name must be string, not '{trunc 200 (typeName w name)}'" : M Val) w
        | some n =>
          match pyDelAttr rt obj n w with
          | .ok _ w₁ => .ok .none w₁
          | .err e w₁ => .err e w₁) ∧
    (∀ (args : List Val) (kw : Kw), kw ≠ [] →
      builtinDelattr rt args kw w =
        (typeErr "delattr() takes no keyword arguments" : M Val) w) ∧
    (∀ (args : List Val), args.length ≠ 2 →
      builtinDelattr rt args [] w =
        (typeErr s!"delattr expected 2 arguments, got {args.length}" : M Val) w)

theorem delattrIsDelete_proven : DelattrIsDelete := by
  intro rt w
  refine ⟨?_, ?_, ?_⟩
  · intro obj name
    cases hs : strOf w name with
    | some n =>
      simp only [builtinDelattr, List.isEmpty_nil, ite_true, delattrImpl, attrName,
        M.bind_app, getW_app, M.pure_app, hs]
      cases h : pyDelAttr rt obj n w <;> rfl
    | none =>
      simp [builtinDelattr, List.isEmpty_nil, delattrImpl, attrName, M.bind_app, getW_app,
        hs, typeErr, raiseC]
  · intro args kw hkw
    have hk : kw.isEmpty = false := by
      cases kw with
      | nil => exact (hkw rfl).elim
      | cons _ _ => rfl
    simp [builtinDelattr, hk, typeErr, raiseC]
  · intro args hlen
    match args with
    | [] => simp [builtinDelattr, typeErr, raiseC]
    | [_] => simp [builtinDelattr, typeErr, raiseC]
    | [_, _] => exact (hlen rfl).elim
    | [_, _, _] => simp [builtinDelattr, typeErr, raiseC]
    | _ :: _ :: _ :: _ :: _ => simp [builtinDelattr, typeErr, raiseC]

def entries : List Entry := [
  { id := "bltin-delattr-impl", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_delattr_impl"]
    statement := "delattr(x, name) is exactly the attribute deletion del x.name, i.e. PyObject_DelAttr(x, name) (rt.setAttr with no value) followed by None: a successful deletion gives None and a failing one gives its exception unchanged; a name that is not a str is the TypeError 'attribute name must be string, not ...' before any slot runs; and any keyword or any argument count other than two is a TypeError of the two positional-only parameters."
    source := "docstring, Python/bltinmodule.c:1833-1835 ('delattr(x, 'y') is equivalent to ``del x.y``')"
    status := .proven, prop := ``DelattrIsDelete, thm := some ``delattrIsDelete_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_delattr_impl", ...}`: a `typeobj`
scenario whose top-level probes of `delattr(...)` run `builtinDelattr`; classes,
instances and the other statements run as `PyLean.TypeObj` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_delattr_impl" =>
    some (Scenario.runJson (fun n => if n == "delattr" then some builtinDelattr else none) j)
  | _ => none

end PyLean.Bltin.DelattrImpl