import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.ExcCore
import PyLean.Bltin.Scenario

/-!
`builtin_round_impl`, Python/bltinmodule.c:2695-2712, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body branches on whether `ndigits` is `Py_None` (:2699). With no `ndigits` it calls
`_PyObject_MaybeCallSpecialNoArgs(number, &_Py_ID(__round__))` (:2700); otherwise
`_PyObject_MaybeCallSpecialOneArg(number, &_Py_ID(__round__), ndigits)` (:2703-2704). Both are
the library's `maybeCallSpecial` (`TypeObj/Attr.lean:523`, the model of
`maybe_call_special_no_args`/`_one_arg`, `Objects/typeobject.c:3204-3243`) called with
`checkNone = false`, so a `None` `__round__` is *called* (raising `'NoneType' object is not
callable`) rather than reported as absent. A missing `__round__` is `result == NULL` with no
error set (:2706), and raises the `TypeError` of :2707-2709 naming the type (`%.100s` of
`Py_TYPE(number)->tp_name`); every other result is returned as it is (:2711), and an exception
raised by the `__round__` call propagates unchanged.

The docstring's "an integer if ndigits is omitted or None, otherwise the same type as the number"
(:2689-2691) is a promise of the built-in `__round__` implementations, not of this body, which
returns whatever `__round__` returns.
-/

namespace PyLean.Bltin.RoundImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

set_option linter.unusedSimpArgs false

/-! ## The model -/

/-- The `TypeError` of `PyErr_Format` (:2707-2709): `type %.100s doesn't define __round__
method`, the type name cut to 100 bytes (`%.100s` of `Py_TYPE(number)->tp_name`). -/
def noRoundMsg (w : World) (number : Val) : String :=
  s!"type {trunc 100 (typeName w number)} doesn't define __round__ method"

/-- `maybeCallSpecial` is called with `checkNone = false` (:2700, :2703), so it never reports
`.isNone`; that match branch is unreachable and is named as such. -/
def noRoundUnreachable : String :=
  "~unreachable: maybeCallSpecial with checkNone = false never yields .isNone"

/-- `builtin_round_impl`, Python/bltinmodule.c:2695-2712. -/
def builtinRoundImpl (rt : Rt) (number ndigits : Val) : M Val := do
  let result ←
    if ndigits.is .none then                                    -- :2699  ndigits == Py_None
      maybeCallSpecial rt number "__round__" [] false           -- :2700  MaybeCallSpecialNoArgs
    else
      maybeCallSpecial rt number "__round__" [ndigits] false    -- :2703-2704  MaybeCallSpecialOneArg
  match result with                                             -- :2706  result == NULL && !PyErr_Occurred()
  | .missing => typeErr (noRoundMsg (← getW) number)            -- :2707-2709  PyErr_Format
  | .res v => pure v                                             -- :2711  return result
  | .isNone => typeErr noRoundUnreachable                        -- checkNone = false: unreachable

/-! ## The clinic wrapper

The clinic input `round as builtin_round / number: object / ndigits: object = None /`
(Python/bltinmodule.c:2681-2686) generates `builtin_round` (clinic/bltinmodule.c.h:1199-1250),
a `METH_FASTCALL` method that unpacks its arguments with `_PyArg_UnpackKeywords`
(`minpos = 1, maxpos = 2, minkw = 0, varpos = 0`, :1235-1236) and then runs the body. -/

/-- `builtin_round` (the clinic wrapper, clinic/bltinmodule.c.h:1199-1250) followed by
`builtin_round_impl`. `number` is required and `ndigits` defaults to `None` (:1233); the
argument parser rejects too many arguments, then a missing `number`, then a parameter given both
by position and by name, then an unknown keyword, with the `TypeError`s of `_PyArg_UnpackKeywords`
(`Python/getargs.c`). -/
def builtinRound (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  -- `nargs + nkw > maxpos` for the `"OO|O:round"` parser; with no positional argument the
  -- message says "keyword arguments" (Python/getargs.c).
  if args.length + kw.length > 2 then
    if args.length == 0 then
      typeErr s!"round() takes at most 2 keyword arguments ({kw.length} given)"
    else
      typeErr s!"round() takes at most 2 arguments ({args.length + kw.length} given)"
  let get (i : Nat) (n : String) : Option Val :=
    (args[i]?).orElse (fun _ => (kw.find? (fun p => p.1 == n)).map (fun p => p.2))
  -- `number = args[0]` (c.h:1240); missing: `round() missing required argument 'number' (pos 1)`.
  let some number := get 0 "number"
    | typeErr "round() missing required argument 'number' (pos 1)"
  -- `argument for round() given by name ('<name>') and position (<i>)` for a parameter a
  -- positional argument already filled (Python/getargs.c).
  let dup := [(0, "number"), (1, "ndigits")].find? fun p =>
    p.1 < args.length && (kw.find? (fun q => q.1 == p.2)).isSome
  if let some (i, n) := dup then
    typeErr s!"argument for round() given by name ('{n}') and position ({i + 1})"
  -- `round() got an unexpected keyword argument '<name>'` (Python/getargs.c).
  if let some (n, _) := kw.find? (fun p => p.1 != "number" && p.1 != "ndigits") then
    typeErr (unexpectedKwMsg "round" ["number", "ndigits"] n)
  -- c.h:1241-1244  `noptargs = nargs + nkw - 1`; `ndigits = args[1]` else `Py_None`.
  builtinRoundImpl rt number ((get 1 "ndigits").getD .none)

/-! ## What the body promises -/

/-- **The dispatch of `builtin_round_impl` (:2698-2711), over every runtime, number, `ndigits`
and world.** `round` calls `number.__round__` through `maybe_call_special` with
`checkNone = false`: with no argument when `ndigits` is `None` (:2699-2700), with `ndigits`
otherwise (:2702-2704). Whatever that call returns is the result, returned as it is (:2711) — no
type is imposed, so the docstring's "integer / same type" (:2689-2691) is the `__round__`
implementations' promise, not this body's; an exception from the call propagates unchanged; and a
type with no `__round__` raises `TypeError "type X doesn't define __round__ method"` (:2706-2709),
`X` the type name cut to 100 bytes and read in the world after the call. The `.isNone` outcome is
unreachable (`checkNone = false`) and is carried only to keep the match total. -/
def RoundValue : Prop :=
  ∀ (rt : Rt) (number ndigits : Val) (w : World),
    builtinRoundImpl rt number ndigits w =
      (if ndigits.is .none then
         (match maybeCallSpecial rt number "__round__" [] false w with
          | .ok .missing w₁ => .err (.exc B.TypeError (noRoundMsg w₁ number) none) w₁
          | .ok (.res v) w₁ => .ok v w₁
          | .ok .isNone w₁ => .err (.exc B.TypeError noRoundUnreachable none) w₁
          | .err e w₁ => .err e w₁)
       else
         (match maybeCallSpecial rt number "__round__" [ndigits] false w with
          | .ok .missing w₁ => .err (.exc B.TypeError (noRoundMsg w₁ number) none) w₁
          | .ok (.res v) w₁ => .ok v w₁
          | .ok .isNone w₁ => .err (.exc B.TypeError noRoundUnreachable none) w₁
          | .err e w₁ => .err e w₁))

theorem roundValue_proven : RoundValue := by
  intro rt number ndigits w
  by_cases h : ndigits.is .none = true
  · simp [builtinRoundImpl, h, M.bind_app]
    generalize hm : maybeCallSpecial rt number "__round__" [] false w = m
    cases m with
    | ok a w' =>
      cases a with
      | missing => simp [M.bind_app, getW_app, typeErr, raiseC, raise]
      | res v => simp [M.pure_app]
      | isNone => simp [typeErr, raiseC, raise]
    | err e w' => rfl
  · simp [builtinRoundImpl, h, M.bind_app]
    generalize hm : maybeCallSpecial rt number "__round__" [ndigits] false w = m
    cases m with
    | ok a w' =>
      cases a with
      | missing => simp [M.bind_app, getW_app, typeErr, raiseC, raise]
      | res v => simp [M.pure_app]
      | isNone => simp [typeErr, raiseC, raise]
    | err e w' => rfl

/-! ## Registry and difftest -/

def entries : List Entry := [
  { id := "bltin-round-impl-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_round_impl"]
    statement := "round(number) calls number.__round__() with no argument when ndigits is omitted or None, and number.__round__(ndigits) otherwise (maybe_call_special with checkNone = false, so a None __round__ is called and raises 'NoneType' object is not callable); the value __round__ returns is returned as it is with no type imposed, an exception from the call propagates unchanged, and a type with no __round__ raises TypeError \"type X doesn't define __round__ method\" (X the type name cut to 100 bytes, read after the call)."
    source := "docstring, Python/bltinmodule.c:2687-2691"
    status := .proven, prop := ``RoundValue, thm := some ``roundValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_round_impl", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `round(...)` run `builtinRound`, i.e. the clinic
wrapper and the body; every other statement runs as `TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_round_impl" => some (Scenario.runJson (fun n =>
      if n == "round" then some builtinRound else none) j)
  | _ => none

end PyLean.Bltin.RoundImpl