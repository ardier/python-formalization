import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.PropsAbstractNum
import PyLean.Bltin.Scenario

/-!
`builtin_divmod_impl`, Python/bltinmodule.c:1016-1020, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body is the single call `return PyNumber_Divmod(x, y);` (:1019). `PyNumber_Divmod`
(Objects/abstract.c) is `binary_op(v, w, NB_SLOT(nb_divmod), "divmod()")`, which the library
models as `binaryOp` (`TypeObj/Protocol.lean`): the number slot `nb_divmod` of the left operand,
then (under `binary_op1`'s subclass and same-type rules) the right operand's, with the first
non-`NotImplemented` answer -- or the first exception -- final, and the `TypeError` of
`binop_type_error` when every candidate declines. `longBinary` gives exact ints their floor
quotient and matching remainder (`Objects/longobject.c`), `floatBinary` gives floats theirs
(`Objects/floatobject.c`), and a class's `__divmod__`/`__rdivmod__` runs through `rt`, so it may
raise, return anything, or change the world; each of those outcomes is part of the body. The
interpreter's own `divmod` (`TypeObj/Call.lean:1358`) is the same `binaryOp` call.
-/

namespace PyLean.Bltin.DivmodImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- `builtin_divmod_impl`, Python/bltinmodule.c:1016-1020: `return PyNumber_Divmod(x, y);`
(:1019), i.e. `binary_op(x, y, NB_SLOT(nb_divmod), "divmod()")`: the candidates of
`nb_divmod` in `binary_op1` order, the first answer that is not `NotImplemented` returned as it
is, the first exception propagated unchanged, and `binop_type_error`'s `TypeError` (naming both
types as they are after the calls) when all of them decline. -/
def builtinDivmod (rt : Rt) (x y : Val) : M Val :=
  binaryOp rt x y .nb_divmod "divmod()"          -- :1019 `PyNumber_Divmod(x, y)`

/-- **What the docstring promises (:1012), over every runtime, operand and world.**

* The tuple is the exact `nb_divmod` answer: `divmod` tries the operands' `nb_divmod` slots in
  `binary_op1`'s order (`binopCandidates`: a proper-subclass right operand with a different slot
  first, otherwise left then right, a slot function shared by both called once); the first
  answer other than `NotImplemented` is returned as it is, including any object a user
  `__divmod__`/`__rdivmod__` returns, and the world that answer leaves; the first exception is
  propagated unchanged (`.err e w₁`); and when every candidate declines, `divmod` raises the
  `TypeError` `unsupported operand type(s) for divmod(): '<type of x>' and '<type of y>'`, both
  names read -- and cut to 100 bytes -- in the world after the calls. So no result object is
  invented and no `NotImplemented` is ever returned to Python. (`Objects/abstract.c`,
  `PyNumber_Divmod` = `binary_op`, `binary_op1` at :940, `binop_type_error` at :999.)

* For an exact `int` (whose type has the int `nb_divmod` slot) it is `(x // y, x % y)` with
  Python's floor division: `Int.fdiv` and `Int.fmod`, so `q * y + r = x`, the remainder has the
  sign of `y` and `0 ≤ |r| < |y|`, and `divmod(x, 0)` is `ZeroDivisionError: division by
  zero` -- the invariant `div*y + mod == x` of :1012. -/
def DivmodValue : Prop :=
  (∀ (rt : Rt) (x y : Val) (w : World),
    builtinDivmod rt x y w =
      match firstAnswer rt .nb_divmod x y (binopCandidates w x y .nb_divmod) w with
      | .ok .notImpl w₁ => .err (.exc B.TypeError (binopMsg w₁ x y "divmod()") none) w₁
      | .ok v w₁ => .ok v w₁
      | .err e w₁ => .err e w₁) ∧
  (∀ (rt : Rt) (n m : Int) (w : World),
    slotIn w (.int n) .nb_divmod = some (.c .int) →
    builtinDivmod rt (.int n) (.int m) w =
      (if m = 0 then raiseC B.ZeroDivisionError "division by zero"
       else .ok (.tuple [.int (Int.fdiv n m), .int (Int.fmod n m)])) w ∧
    (m ≠ 0 → Int.fdiv n m * m + Int.fmod n m = n))

theorem divmodValue_proven : DivmodValue := by
  constructor
  · -- `PyNumber_Divmod` is exactly `binary_op`; `BinaryOpExact` is its every-branch theorem.
    intro rt x y w
    exact binaryOpExact_proven rt x y .nb_divmod "divmod()" w
  · intro rt n m w hs
    constructor
    · have hm : slotIn w (.int m) .nb_divmod = some (.c .int) := hs
      have hcand : binopCandidates w (.int n) (.int m) .nb_divmod = [.c .int] := by
        unfold binopCandidates
        simp [hs, typeOf]
      rw [show builtinDivmod rt (.int n) (.int m) =
        binaryOp rt (.int n) (.int m) .nb_divmod "divmod()" from rfl]
      rw [binaryOpExact_proven]
      rw [hcand, firstAnswer_one]
      unfold callNbBinary
      simp only [intOf, longBinary]
      by_cases h0 : m = 0
      · simp [h0, raiseC]
      · simp [h0]
    · intro _hm
      exact Int.fdiv_mul_add_fmod n m

/-! ## Difftest -/

/-- The clinic wrapper of `divmod` (`divmod as builtin_divmod / x: object, y: object /`,
Python/bltinmodule.c:1005-1013) as the `METH_FASTCALL` method runs it: keywords are rejected
first (`cfunction_check_kwargs`: `divmod() takes no keyword arguments`), then the positional
count that the generated wrapper checks (`divmod expected 2 arguments, got n`). -/
def divmodModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "divmod() takes no keyword arguments"
  match args with
  | [x, y] => builtinDivmod rt x y
  | _ => typeErr s!"divmod expected 2 arguments, got {args.length}"

def entries : List Entry := [
  { id := "bltin-divmod-impl-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_divmod_impl"]
    statement := "divmod(x, y) returns the tuple (x // y, x % y) promised by the docstring: for exact ints the floor quotient and the matching remainder (q * y + r = x, the remainder with the sign of y), and ZeroDivisionError 'division by zero' when y is 0; otherwise it is the first non-NotImplemented answer of the operands' nb_divmod slots in binary_op1 order (a proper-subclass right operand with a different slot first, otherwise left then right, a shared slot function called once), whatever object a user __divmod__/__rdivmod__ returns, with any exception from one propagated unchanged, and TypeError \"unsupported operand type(s) for divmod(): 'X' and 'Y'\" (names read after the calls) when every slot declines."
    source := "docstring, Python/bltinmodule.c:1012"
    status := .proven, prop := ``DivmodValue, thm := some ``divmodValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_divmod_impl", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `divmod(...)` run `divmodModel`, i.e. the clinic
wrapper above and the body; every other statement runs as `TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_divmod_impl" => some (Scenario.runJson (fun n =>
      if n == "divmod" then some divmodModel else none) j)
  | _ => none

end PyLean.Bltin.DivmodImpl
