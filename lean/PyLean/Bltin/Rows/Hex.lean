import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Protocol
import PyLean.UnicodeObj.FormatSpec
import PyLean.Bltin.Scenario

/-!
`builtin_hex`, Python/bltinmodule.c:1889-1893, CPython 3.15.2, over the object model of `TypeObj`
(`World`, `Rt`, `M`). The body is the single call `return PyNumber_ToBase(integer, 16);` (:1892).
`PyNumber_ToBase` (Objects/abstract.c:1661-1675) gives an `int` (a `bool` or an `int` subclass
included) to `_PyLong_Format` (Objects/longobject.c), modelled by `longFormat`
(UnicodeObj/FormatSpec.lean), and sends any other object through `_PyNumber_Index`
(Objects/abstract.c:1410-1449), modelled by `pyNumberIndex` (TypeObj/Protocol.lean), which runs
`__index__` — a user method that may raise, return a non-int, or change the world — and raises
`TypeError` for a type without it. Every one of those outcomes is part of the body and propagates
as C does.
-/

namespace PyLean.Bltin.Hex

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- The code points `_PyLong_Format(n, 16)` writes: `-` for a negative value, `0x`, the lowercase
hexadecimal digits of the absolute value (Objects/longobject.c). -/
def hexCps (n : Int) : UnicodeObj.Str :=
  (if n < 0 then [45] else []) ++ [48, 120] ++ UnicodeObj.digitsOf 16 n.natAbs

/-- The text `PyNumber_ToBase(n, 16)` returns, as a Lean `String`. -/
def hexText (n : Int) : String :=
  String.ofList ((hexCps n).map Char.ofNat)

/-- Base 16 never reaches the base-10 digit limit, so `_PyLong_Format(n, 16)` is always the `.ok`
text `hexCps n`. -/
theorem longFormat_sixteen (n : Int) : UnicodeObj.longFormat n 16 = .ok (hexCps n) := by
  simp [UnicodeObj.longFormat, hexCps]

/-- `builtin_hex`, Python/bltinmodule.c:1889-1893: `return PyNumber_ToBase(integer, 16);` (:1892).
`PyNumber_ToBase` (Objects/abstract.c:1661-1675) is `pyNumberIndex` (`_PyNumber_Index`, which
passes an `int` through and runs `__index__` for any other object) followed by `longFormat`
(`_PyLong_Format`, base 16). The result is the `str` object C returns. -/
def builtinHex (rt : Rt) (integer : Val) : M Val := do
  let n ← pyNumberIndex rt integer           -- Python/bltinmodule.c:1892, PyNumber_ToBase(integer, 16)
  let cs ← pyToM (UnicodeObj.longFormat n 16) -- _PyLong_Format(n, 16), Objects/longobject.c
  pure (.str (String.ofList (cs.map Char.ofNat)))

/-- **`hex(integer)` returns the hexadecimal representation of an integer** (docstring :1882;
`>>> hex(12648430)` / `'0xc0ffee'`, :1884-1885). Over every runtime, object and world: when
`_PyNumber_Index` yields the int `n` leaving world `w₁`, `hex` returns the `str` holding
`hexText n` in `w₁`; when it raises `e` leaving `w₁`, `hex` raises `e` in `w₁`; and for an exact
`int` the representation is returned in the same world, whatever the runtime. So an `int`, `bool`
or `int` subclass gives its value's hexadecimal representation, an object with `__index__` gives
that of its `__index__` value, an exception from `__index__` propagates unchanged, and a type
without `__index__` raises `TypeError`. -/
def HexValue : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (∀ (n : Int) (w₁ : World), pyNumberIndex rt o w = .ok n w₁ →
      builtinHex rt o w = .ok (.str (hexText n)) w₁) ∧
    (∀ (e : PyErr) (w₁ : World), pyNumberIndex rt o w = .err e w₁ →
      builtinHex rt o w = .err e w₁) ∧
    (∀ (n : Int) (w : World), builtinHex rt (.int n) w = .ok (.str (hexText n)) w)

theorem hexValue_proven : HexValue := by
  intro rt o w
  refine ⟨?_, ?_, ?_⟩
  · intro n w₁ h
    simp [builtinHex, h, longFormat_sixteen, pyToM, hexText, hexCps]
  · intro e w₁ h
    simp [builtinHex, h]
  · intro n w
    simp [builtinHex, pyNumberIndex, numberIndex, intOf, longFormat_sixteen, pyToM, hexText, hexCps]

/-- The scenario model of the `hex` builtin: the clinic argument check of `hex(integer) /`
(Python/bltinmodule.c:1877-1880: one positional-only argument, no keywords), then the body. The
keyword check comes first, as the generated wrapper does. -/
def hexModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "hex() takes no keyword arguments"
  match args with
  | [o] => builtinHex rt o
  | _ => typeErr s!"hex() takes exactly one argument ({args.length} given)"

def entries : List Entry := [
  { id := "bltin-hex-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_hex"]
    statement := "hex(integer) is the str of the hexadecimal representation: for an int, bool or int subclass of value n, '-' when n < 0 then '0x' then the lowercase hexadecimal digits of |n|; for any other object the same of its __index__ value, an exception from __index__ propagates unchanged, and a type without __index__ raises TypeError \"'T' object cannot be interpreted as an integer\"."
    source := "docstring, Python/bltinmodule.c:1882"
    status := .proven, prop := ``HexValue, thm := some ``hexValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_hex", "codes": .., "main": ..}`: a `typeobj`
scenario whose top-level probes of `hex(...)` run `hexModel`; the rest runs as
`TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_hex" => some (Scenario.runJson (fun n =>
      if n == "hex" then some hexModel else none) j)
  | _ => none

end PyLean.Bltin.Hex
