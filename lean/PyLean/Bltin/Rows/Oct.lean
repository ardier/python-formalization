import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Protocol
import PyLean.UnicodeObj.FormatSpec
import PyLean.Bltin.Scenario

/-!
`builtin_oct`, Python/bltinmodule.c:2210-2214, CPython 3.15.2, over the object model of `TypeObj`
(`World`, `Rt`, `M`). The body is the single call `return PyNumber_ToBase(integer, 8);` (:2213).
`PyNumber_ToBase` (Objects/abstract.c:1661-1675) gives an `int` (a `bool` or an `int` subclass
included) to `_PyLong_Format` (Objects/longobject.c), modelled by `longFormat`
(UnicodeObj/FormatSpec.lean), and sends any other object through `_PyNumber_Index`
(Objects/abstract.c:1410-1449), modelled by `pyNumberIndex` (TypeObj/Protocol.lean), which runs
`__index__` — a user method that may raise, return a non-int, or change the world — and raises
`TypeError` for a type without it. Every one of those outcomes is part of the body and propagates
as C does.
-/

namespace PyLean.Bltin.Oct

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- The code points `_PyLong_Format(n, 8)` writes: `-` for a negative value, `0o`, the octal
digits of the absolute value (Objects/longobject.c). -/
def octCps (n : Int) : UnicodeObj.Str :=
  (if n < 0 then [45] else []) ++ [48, 111] ++ UnicodeObj.digitsOf 8 n.natAbs

/-- The text `PyNumber_ToBase(n, 8)` returns, as a Lean `String`. -/
def octText (n : Int) : String :=
  String.ofList ((octCps n).map Char.ofNat)

/-- Base 8 never reaches the base-10 digit limit, so `_PyLong_Format(n, 8)` is always the `.ok`
text `octCps n`. -/
theorem longFormat_eight (n : Int) : UnicodeObj.longFormat n 8 = .ok (octCps n) := by
  simp [UnicodeObj.longFormat, octCps]

/-- `builtin_oct`, Python/bltinmodule.c:2210-2214: `return PyNumber_ToBase(integer, 8);` (:2213).
`PyNumber_ToBase` (Objects/abstract.c:1661-1675) is `pyNumberIndex` (`_PyNumber_Index`, which
passes an `int` through and runs `__index__` for any other object) followed by `longFormat`
(`_PyLong_Format`, base 8). The result is the `str` object C returns. -/
def builtinOct (rt : Rt) (integer : Val) : M Val := do
  let n ← pyNumberIndex rt integer           -- Python/bltinmodule.c:2213, PyNumber_ToBase(integer, 8)
  let cs ← pyToM (UnicodeObj.longFormat n 8) -- _PyLong_Format(n, 8), Objects/longobject.c
  pure (.str (String.ofList (cs.map Char.ofNat)))

/-- **`oct(integer)` returns the octal representation of an integer** (docstring :2203). Over
every runtime, object and world: when `_PyNumber_Index` yields the int `n` leaving world `w₁`,
`oct` returns the `str` holding `octText n` in `w₁`; when it raises `e` leaving `w₁`, `oct` raises
`e` in `w₁`. So an `int`, `bool` or `int` subclass gives its value's octal representation, an
object with `__index__` gives that of its `__index__` value, an exception from `__index__`
propagates unchanged, and a type without `__index__` raises `TypeError`. -/
def OctValue : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (∀ (n : Int) (w₁ : World), pyNumberIndex rt o w = .ok n w₁ →
      builtinOct rt o w = .ok (.str (octText n)) w₁) ∧
    (∀ (e : PyErr) (w₁ : World), pyNumberIndex rt o w = .err e w₁ →
      builtinOct rt o w = .err e w₁)

theorem octValue_proven : OctValue := by
  intro rt o w
  constructor
  · intro n w₁ h
    simp [builtinOct, h, longFormat_eight, pyToM, octText, octCps]
  · intro e w₁ h
    simp [builtinOct, h]

/-- The scenario model of the `oct` builtin: the clinic argument check of `oct(integer) /`
(Python/bltinmodule.c:2197-2201: one positional-only argument, no keywords), then the body. The
keyword check comes first, as the generated wrapper does. -/
def octModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "oct() takes no keyword arguments"
  match args with
  | [o] => builtinOct rt o
  | _ => typeErr s!"oct() takes exactly one argument ({args.length} given)"

def entries : List Entry := [
  { id := "bltin-oct-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_oct"]
    statement := "oct(integer) is the str of the octal representation: for an int, bool or int subclass of value n, '-' when n < 0 then '0o' then the octal digits of |n|; for any other object the same of its __index__ value, an exception from __index__ propagates unchanged, and a type without __index__ raises TypeError \"'T' object cannot be interpreted as an integer\"."
    source := "docstring, Python/bltinmodule.c:2203"
    status := .proven, prop := ``OctValue, thm := some ``octValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_oct", "codes": .., "main": ..}`: a `typeobj`
scenario whose top-level probes of `oct(...)` run `octModel`; the rest runs as
`TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_oct" => some (Scenario.runJson (fun n =>
      if n == "oct" then some octModel else none) j)
  | _ => none

end PyLean.Bltin.Oct
