import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Protocol
import PyLean.UnicodeObj.FormatSpec
import PyLean.Bltin.Scenario
-- add the library modules whose models you call (see callees.md)

/-!
`builtin_bin`, Python/bltinmodule.c:507-511, CPython 3.15.2, over the object model of `TypeObj`
(`World`, `Rt`, `M`). The body is the single call `return PyNumber_ToBase(integer, 2);` (:510).
`PyNumber_ToBase` (Objects/abstract.c:1661-1675) gives an `int` (a `bool` or an `int` subclass
included) to `_PyLong_Format` (Objects/longobject.c), modelled by `longFormat`
(UnicodeObj/FormatSpec.lean), and sends any other object through `_PyNumber_Index`
(Objects/abstract.c:1410-1449), modelled by `pyNumberIndex` (TypeObj/Protocol.lean), which runs
`__index__` — a user method that may raise, return a non-int, or change the world — and raises
`TypeError` for a type without it. Every one of those outcomes is part of the body and propagates
as C does.
-/

namespace PyLean.Bltin.Bin

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- The code points `_PyLong_Format(n, 2)` writes: `-` for a negative value, `0b`, the binary
digits of the absolute value (Objects/longobject.c). -/
def binCps (n : Int) : UnicodeObj.Str :=
  (if n < 0 then [45] else []) ++ [48, 98] ++ UnicodeObj.digitsOf 2 n.natAbs

/-- The text `PyNumber_ToBase(n, 2)` returns, as a Lean `String`. -/
def binText (n : Int) : String :=
  String.ofList ((binCps n).map Char.ofNat)

/-- Base 2 never reaches the base-10 digit limit, so `_PyLong_Format(n, 2)` is always the `.ok`
text `binCps n`. -/
theorem longFormat_two (n : Int) : UnicodeObj.longFormat n 2 = .ok (binCps n) := by
  simp [UnicodeObj.longFormat, binCps]

/-- `builtin_bin`, Python/bltinmodule.c:507-511: `return PyNumber_ToBase(integer, 2);` (:510).
`PyNumber_ToBase` (Objects/abstract.c:1661-1675) is `pyNumberIndex` (`_PyNumber_Index`, which
passes an `int` through and runs `__index__` for any other object) followed by `longFormat`
(`_PyLong_Format`, base 2). The result is the `str` object C returns. -/
def builtinBin (rt : Rt) (integer : Val) : M Val := do
  let n ← pyNumberIndex rt integer           -- Python/bltinmodule.c:510, PyNumber_ToBase(integer, 2)
  let cs ← pyToM (UnicodeObj.longFormat n 2) -- _PyLong_Format(n, 2), Objects/longobject.c
  pure (.str (String.ofList (cs.map Char.ofNat)))

/-- **`bin(integer)` returns the binary representation of an integer** (docstring :500). Over
every runtime, object and world: when `_PyNumber_Index` yields the int `n` leaving world `w₁`,
`bin` returns the `str` holding `binText n` in `w₁`; when it raises `e` leaving `w₁`, `bin` raises
`e` in `w₁`. So an `int`, `bool` or `int` subclass gives its value's binary representation, an
object with `__index__` gives that of its `__index__` value, an exception from `__index__`
propagates unchanged, and a type without `__index__` raises `TypeError`. -/
def BinValue : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (∀ (n : Int) (w₁ : World), pyNumberIndex rt o w = .ok n w₁ →
      builtinBin rt o w = .ok (.str (binText n)) w₁) ∧
    (∀ (e : PyErr) (w₁ : World), pyNumberIndex rt o w = .err e w₁ →
      builtinBin rt o w = .err e w₁)

theorem binValue_proven : BinValue := by
  intro rt o w
  constructor
  · intro n w₁ h
    simp [builtinBin, h, longFormat_two, pyToM, binText, binCps]
  · intro e w₁ h
    simp [builtinBin, h]

/-- The scenario model of the `bin` builtin: the clinic argument check of `bin(integer) /`
(Python/bltinmodule.c:494-498: one positional-only argument, no keywords), then the body. The
keyword check comes first, as the generated wrapper does. -/
def binModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "bin() takes no keyword arguments"
  match args with
  | [o] => builtinBin rt o
  | _ => typeErr s!"bin() takes exactly one argument ({args.length} given)"

def entries : List Entry := [
  { id := "bltin-bin-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_bin"]
    statement := "bin(integer) is the str of the binary representation: for an int, bool or int subclass of value n, '-' when n < 0 then '0b' then the binary digits of |n|; for any other object the same of its __index__ value, an exception from __index__ propagates unchanged, and a type without __index__ raises TypeError \"'T' object cannot be interpreted as an integer\"."
    source := "docstring, Python/bltinmodule.c:500"
    status := .proven, prop := ``BinValue, thm := some ``binValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_bin", "codes": .., "main": ..}`: a `typeobj`
scenario whose top-level probes of `bin(...)` run `binModel`; the rest runs as
`TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_bin" => some (Scenario.runJson (fun n =>
      if n == "bin" then some binModel else none) j)
  | _ => none

end PyLean.Bltin.Bin