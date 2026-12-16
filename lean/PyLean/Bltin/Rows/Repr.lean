import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Protocol
import PyLean.Bltin.Scenario

/-!
`builtin_repr`, Python/bltinmodule.c:2674-2678, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`). The body is the single call `return PyObject_Repr(obj);`
(:2677). `PyObject_Repr` (Objects/object.c:760-797) is modelled by `pyRepr`
(TypeObj/Protocol.lean): it runs the `tp_repr` of the object's type — the default
`<type object at 0x0>` when the type has none — and the result must pass `PyUnicode_Check`,
else `TypeError`. A user `__repr__` runs through `rt`, so it may raise, return anything, or
change the world; every one of those outcomes is part of the body and propagates as C does.
-/

namespace PyLean.Bltin.Repr

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_repr`, Python/bltinmodule.c:2674-2678: `return PyObject_Repr(obj);` (:2677).
`PyObject_Repr` (Objects/object.c:760) is `pyRepr` (TypeObj/Protocol.lean): the `tp_repr` of
the type of `obj`, or the default `<type object at 0x0>` when the type has none, and its result
must be a `str`, else `TypeError`. The model returns that text as the `str` object C returns. -/
def builtinRepr (rt : Rt) (obj : Val) : M Val := do
  let s ← pyRepr rt obj                          -- Python/bltinmodule.c:2677
  pure (.str s)                                   -- the `PyObject_Repr` result is a `str`

/-- **`repr(obj)` returns the canonical string representation of the object.** The docstring
(:2668-2670) promises it, and the body delegates to `PyObject_Repr` (:2677), whose model is
`pyRepr`. Over every runtime, object and world: `builtinRepr` returns exactly the `str` object
holding the text `PyObject_Repr` produces — when `PyObject_Repr` yields the text `s` leaving
world `w₁`, `repr` returns the `str` `s` in `w₁`; when `PyObject_Repr` raises `e` leaving `w₁`,
`repr` raises `e` in `w₁`. So the result is always a `str` (or an exception), an exception from
a user `__repr__` propagates unchanged, and the "must return a str" `TypeError` propagates. -/
def ReprValue : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (∀ (s : String) (w₁ : World), pyRepr rt o w = .ok s w₁ → builtinRepr rt o w = .ok (.str s) w₁) ∧
    (∀ (e : PyErr) (w₁ : World), pyRepr rt o w = .err e w₁ → builtinRepr rt o w = .err e w₁)

theorem reprValue_proven : ReprValue := by
  intro rt o w
  have hdef : builtinRepr rt o = pyRepr rt o >>= fun s => pure (.str s) := rfl
  constructor
  · intro s w₁ h
    simp [hdef, h]
  · intro e w₁ h
    simp [hdef, h]

/-- The scenario model of the `repr` builtin: the clinic argument check of `repr(obj) /` (one
positional-only argument, no keywords), then the body. The keyword check comes first, as the
generated wrapper does. -/
def reprModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "repr() takes no keyword arguments"
  match args with
  | [o] => builtinRepr rt o
  | _ => typeErr s!"repr() takes exactly one argument ({args.length} given)"

def entries : List Entry := [
  { id := "bltin-repr-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_repr"]
    statement := "repr(obj) is the str object holding the text PyObject_Repr produces: the repr of the object's type tp_repr, or the default '<type object at 0x0>' when the type has no tp_repr; an exception from a user __repr__ propagates unchanged, and a tp_repr result that is not a str raises TypeError 'X.__repr__() must return a str, not Y'."
    source := "docstring, Python/bltinmodule.c:2668-2670"
    status := .proven, prop := ``ReprValue, thm := some ``reprValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_repr", "codes": .., "main": ..}`: a `typeobj`
scenario whose top-level probes of `repr(...)` run `reprModel`; the rest runs as
`TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_repr" => some (Scenario.runJson (fun n =>
      if n == "repr" then some reprModel else none) j)
  | _ => none

end PyLean.Bltin.Repr