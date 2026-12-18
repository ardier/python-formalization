import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Protocol
import PyLean.UnicodeObj.FormatPercent
import PyLean.Bltin.Scenario

/-!
`builtin_ascii`, Python/bltinmodule.c:487-491, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`). The body is the single call `return PyObject_ASCII(obj);`
(:490). `PyObject_ASCII` (Objects/object.c:844-868) first calls `PyObject_Repr` at Objects/object.c:848,
modelled by `pyRepr` (TypeObj/Protocol.lean), and then, unless the result is already ASCII,
rewrites every non-ASCII character with `backslashreplace` (`\xhh`, `\uhhhh`, `\Uhhhhhhhh`), whose model is
`PyLean.UnicodeObj.asciiEscapeChar` (UnicodeObj/FormatPercent.lean:535-541). A user `__repr__`
runs through `rt`, so it may raise, return anything, or change the world; every one of those
outcomes is part of the body and propagates as C does.
-/

namespace PyLean.Bltin.Ascii

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `backslashreplace` for the text `PyObject_Repr` returned: each ASCII character stands for
itself and each other character becomes its `\xhh`, `\uhhhh` or `\Uhhhhhhhh` escape
(Objects/unicodeobject.c:763-825). -/
def escapeAscii (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    (PyLean.UnicodeObj.asciiEscapeChar c.toNat).map Char.ofNat)

/-- `PyObject_ASCII`, Objects/object.c:844-868, for `TypeObj`: `PyObject_Repr` (Objects/object.c:760)
is `pyRepr`, and the non-ASCII characters of its text are written with `backslashreplace`; this is
the same composition as `asciiG` (UnicodeObj/FormatStr.lean:93-95) and `FObj.asciiOf`
(UnicodeObj/FormatPercent.lean:542-544). The text is returned as the `str` object C returns; an
exception from `PyObject_Repr`, including the `TypeError` for a `__repr__` result that is not a
`str`, propagates unchanged. -/
def builtinAscii (rt : Rt) (obj : Val) : M Val := do
  let s ← pyRepr rt obj                          -- :490, PyObject_Repr (Objects/object.c:848)
  pure (.str (escapeAscii s))                     -- Objects/object.c:856-867, `_PyUnicode_AsASCIIString(..., "backslashreplace")`

/-- **`ascii(obj)` is the ASCII-only representation promised by the docstring** (:478-483):
`repr(obj)`, with every non-ASCII character escaped by `\x`, `\u` or `\U`. Over every runtime,
object and world: when `PyObject_Repr` yields the text `s` leaving world `w₁`, `ascii` returns
the `str` holding `escapeAscii s` in `w₁`; when `PyObject_Repr` raises `e` leaving `w₁`, `ascii`
raises `e` in `w₁`. So an exception from a user `__repr__` propagates unchanged, and the
`TypeError` for a `__repr__` result that is not a `str` propagates too. -/
def AsciiValue : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (∀ (s : String) (w₁ : World), pyRepr rt o w = .ok s w₁ →
      builtinAscii rt o w = .ok (.str (escapeAscii s)) w₁) ∧
    (∀ (e : PyErr) (w₁ : World), pyRepr rt o w = .err e w₁ →
      builtinAscii rt o w = .err e w₁)

theorem asciiValue_proven : AsciiValue := by
  intro rt o w
  have hdef : builtinAscii rt o = pyRepr rt o >>= fun s => pure (.str (escapeAscii s)) := rfl
  constructor
  · intro s w₁ h
    simp [hdef, h]
  · intro e w₁ h
    simp [hdef, h]

/-- The scenario model of the `ascii` builtin: the clinic argument check of `ascii(obj) /`
(Python/bltinmodule.c:472-476: one positional-only argument, no keywords), then the body. The
keyword check comes first, as the generated `METH_O` wrapper does. -/
def asciiModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "ascii() takes no keyword arguments"
  match args with
  | [obj] => builtinAscii rt obj
  | _ => typeErr s!"ascii() takes exactly one argument ({args.length} given)"

def entries : List Entry := [
  { id := "bltin-ascii-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_ascii"]
    statement := "ascii(obj) is repr(obj) with every non-ASCII character escaped by \\x, \\u or \\U, so the result is ASCII-only; an exception from a user __repr__ propagates unchanged, and a __repr__ result that is not a str raises TypeError 'X.__repr__() must return a str, not Y'."
    source := "docstring, Python/bltinmodule.c:478-483; Objects/object.c:848, :856-867"
    status := .proven, prop := ``AsciiValue, thm := some ``asciiValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_ascii", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `ascii(...)` run `asciiModel`; the rest runs as
`TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_ascii" => some (Scenario.runJson (fun n =>
      if n == "ascii" then some asciiModel else none) j)
  | _ => none

end PyLean.Bltin.Ascii
