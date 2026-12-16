import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.Bltin.Scenario

/-!
`builtin_getattr`, Python/bltinmodule.c:1315-1334, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body is the two-branch lookup of :1324-1332: with a third argument,
`PyObject_GetOptionalAttr` (:1325) and the default when the attribute is missing (:1326-1327);
otherwise `PyObject_GetAttr` (:1331). Their models are `pyGetOptionalAttr` and `pyGetAttr`
(TypeObj/Attr.lean): the lookup may run a user `__getattribute__`, `__getattr__`, descriptor
getter or `__get__`, through `rt`, so it may raise, return anything, or change the world; an
`AttributeError` is the missing-attribute answer only on the optional path, and every other
exception propagates as C propagates it. A name that is not a `str` raises the callee's
`TypeError`, which `attrName` mirrors.

`builtin_getattr` is registered METH_FASTCALL (`builtin_methods`, Python/bltinmodule.c), so
the call machinery rejects keywords with "getattr() takes no keyword arguments"
(Objects/methodobject.c) before the body; `_PyArg_CheckPositional("getattr", nargs, 2, 3)`
(:1319) then gives the arity message of Python/getargs.c. `getattrCall` is that calling
convention followed by the body.
-/

namespace PyLean.Bltin.Getattr

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_getattr`, Python/bltinmodule.c:1315-1334, for a call that already passed the
arity check: `v = args[0]` (:1322), `name = args[1]` (:1323), `dflt` is `args[2]`
(`some`) exactly when `nargs > 2` (:1324). The name is checked by the callee before any
lookup: `PyObject_GetAttr` (Objects/object.c:1311) and `PyObject_GetOptionalAttr`
(Objects/object.c:1393) both raise `TypeError` "attribute name must be string, not '%.200s'"
for a non-`str` name, which is `attrName` (TypeObj/Call.lean:769). -/
def builtinGetattr (rt : Rt) (v name : Val) (dflt : Option Val) : M Val := do
  let n ← attrName name                            -- :1323 (checked by :1325/:1331's callee)
  match dflt with
  | some d =>                                      -- :1324 `nargs > 2`
    match ← pyGetOptionalAttr rt v n with          -- :1325 PyObject_GetOptionalAttr
    | some result => pure result                   -- :1333 `return result;`
    | none => pure d                               -- :1326-1327 `Py_NewRef(dflt)`
  | none => pyGetAttr rt v n                       -- :1330-1331 `PyObject_GetAttr`

/-- `builtin_getattr`'s calling convention followed by its body: it is METH_FASTCALL, so any
keyword raises `TypeError` "getattr() takes no keyword arguments" (Objects/methodobject.c,
`cfunction_check_kwargs`); then `_PyArg_CheckPositional("getattr", nargs, 2, 3)` (:1319,
Python/getargs.c) gives "getattr expected at least 2 arguments, got N" below two,
"getattr expected at most 3 arguments, got N" above three, and runs the body of
:1324-1333 otherwise. -/
def getattrCall (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do typeErr "getattr() takes no keyword arguments"
  match args with
  | [] => typeErr "getattr expected at least 2 arguments, got 0"        -- :1319 (min 2)
  | [_] => typeErr "getattr expected at least 2 arguments, got 1"       -- :1319 (min 2)
  | [v, name] => builtinGetattr rt v name none                          -- :1324-1331
  | [v, name, d] => builtinGetattr rt v name (some d)                   -- :1324-1325
  | _ => typeErr s!"getattr expected at most 3 arguments, got {args.length}"  -- :1319 (max 3)

/-- What `getattr`'s docstring promises ("Get a named attribute from an object. getattr(x, 'y')
is equivalent to x.y. When a default argument is given, it is returned when the attribute
doesn't exist; without it, an exception is raised in that case."), over every runtime, every
argument list, every keyword list and every world.

The 2-argument form is exactly `PyObject_GetAttr` (`pyGetAttr`): the attribute's value in the
world the lookup leaves, or the lookup's exception. The 3-argument form is exactly
`PyObject_GetOptionalAttr` (`pyGetOptionalAttr`): a found attribute's value (the default is
ignored), the default object itself when the lookup reports the attribute missing (after an
`AttributeError`), and any other exception propagated unchanged. A non-`str` name raises
`TypeError` "attribute name must be string, not 'T'" on either form. Zero, one, four or more
positional arguments raise `TypeError` with `_PyArg_CheckPositional`'s messages, and any
keyword raises `TypeError` "getattr() takes no keyword arguments". The statement is thus
satisfied only by C's lookup: not by a constant, not by always returning the default, and not
by swallowing a non-`AttributeError` exception from user code. -/
def GetattrValue : Prop :=
  ∀ (rt : Rt) (args : List Val) (kw : Kw) (w : World),
    (kw.isEmpty = false →
      getattrCall rt args kw w =
        (typeErr "getattr() takes no keyword arguments" : M Val) w) ∧
    (kw.isEmpty = true →
      (getattrCall rt [] kw w =
        (typeErr "getattr expected at least 2 arguments, got 0" : M Val) w) ∧
      (∀ a, getattrCall rt [a] kw w =
        (typeErr "getattr expected at least 2 arguments, got 1" : M Val) w) ∧
      (∀ v name n, strOf w name = some n →
        getattrCall rt [v, name] kw w = pyGetAttr rt v n w) ∧
      (∀ v name, strOf w name = none →
        getattrCall rt [v, name] kw w =
          (typeErr s!"attribute name must be string, not '{trunc 200 (typeName w name)}'"
            : M Val) w) ∧
      (∀ v name d, strOf w name = none →
        getattrCall rt [v, name, d] kw w =
          (typeErr s!"attribute name must be string, not '{trunc 200 (typeName w name)}'"
            : M Val) w) ∧
      (∀ v name n d r w₁, strOf w name = some n →
        pyGetOptionalAttr rt v n w = .ok (some r) w₁ →
        getattrCall rt [v, name, d] kw w = .ok r w₁) ∧
      (∀ v name n d w₁, strOf w name = some n →
        pyGetOptionalAttr rt v n w = .ok none w₁ →
        getattrCall rt [v, name, d] kw w = .ok d w₁) ∧
      (∀ v name n d e w₁, strOf w name = some n →
        pyGetOptionalAttr rt v n w = .err e w₁ →
        getattrCall rt [v, name, d] kw w = .err e w₁) ∧
      (∀ v name d x xs,
        getattrCall rt (v :: name :: d :: x :: xs) kw w =
          (typeErr s!"getattr expected at most 3 arguments, got {(v :: name :: d :: x :: xs).length}"
            : M Val) w))

theorem getattrValue_proven : GetattrValue := by
  intro rt args kw w
  refine ⟨?_, ?_⟩
  · intro hkw
    simp [getattrCall, hkw, typeErr, raiseC]
  · intro hkw
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [getattrCall, hkw, typeErr, raiseC]
    · intro a
      simp [getattrCall, hkw, typeErr, raiseC]
    · intro v name n hn
      simp [getattrCall, hkw, builtinGetattr, attrName, hn]
    · intro v name hn
      simp [getattrCall, hkw, builtinGetattr, attrName, hn, typeErr, raiseC]
    · intro v name d hn
      simp [getattrCall, hkw, builtinGetattr, attrName, hn, typeErr, raiseC]
    · intro v name n d r w₁ hn h
      simp [getattrCall, hkw, builtinGetattr, attrName, hn, h]
    · intro v name n d w₁ hn h
      simp [getattrCall, hkw, builtinGetattr, attrName, hn, h]
    · intro v name n d e w₁ hn h
      simp [getattrCall, hkw, builtinGetattr, attrName, hn, h]
    · intro v name d x xs
      simp [getattrCall, hkw, typeErr, raiseC]

def entries : List Entry := [
  { id := "bltin-getattr-impl"
    pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_getattr"]
    statement := "getattr(object, name) is PyObject_GetAttr (the attribute's value, or the lookup's exception, in the world it leaves); getattr(object, name, default) is PyObject_GetOptionalAttr: a found value, the default object itself when the attribute is missing (including after an AttributeError from __getattribute__ or __getattr__), and any other exception unchanged. A non-str name raises TypeError \"attribute name must be string, not 'T'\" on both forms; keywords raise TypeError \"getattr() takes no keyword arguments\"; fewer than two or more than three positional arguments raise TypeError with _PyArg_CheckPositional's messages."
    source := "Doc/library/functions.rst (getattr); docstring of builtin_getattr (Python/bltinmodule.c)"
    status := .proven, prop := ``GetattrValue, thm := some ``getattrValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_getattr", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `getattr(...)` run `getattrCall`; the classes,
instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_getattr" => some (Scenario.runJson (fun n =>
      if n == "getattr" then some getattrCall else none) j)
  | _ => none

end PyLean.Bltin.Getattr
