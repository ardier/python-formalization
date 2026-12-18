import PyLean.TypeObj.PropsAbstractNum
import PyLean.TypeObj.ExcCore
import PyLean.DiffCore
import PyLean.Registry
import PyLean.Bltin.Scenario

/-!
`builtin_pow_impl`, Python/bltinmodule.c:2291-2296, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body is the single call `return PyNumber_Power(base, exp, mod);` (:2295). The clinic input
(:2276-2288) makes `base` and `exp` required and `mod` default to `None`, so two arguments are
`base ** exp` and three are `base ** exp % mod`, as the docstring says. `PyNumber_Power`
(Objects/abstract.c:1200) is `ternary_op(v, w, z, ..., "** or pow()")`, which the library
models as `ternaryOp` (`TypeObj/Protocol.lean`): the `nb_power` slot of the left operand, then
that of the right operand (under `ternary_op`'s subclass and shared-slot rules), then that of
the modulus when it is not `None` and its slot function is a different one; the first answer
that is not `NotImplemented` is final, and so is the first exception. When every candidate
declines, `binop_type_error` names two types for `z = None` and three otherwise, read in the
world after the calls. `longPow` gives an exact `int` its integer power, or its modular power
with the remainder of `long_pow`; `floatPow` handles the float cases; a class's
`__pow__`/`__rpow__` runs through `rt`, so it may raise, return anything, or change the world,
and each of those outcomes is part of the body.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.Bltin.PowImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- `builtin_pow_impl`, Python/bltinmodule.c:2291-2296: `return PyNumber_Power(base, exp, mod);`
(:2295). `PyNumber_Power` (Objects/abstract.c:1200) is `ternary_op(v, w, z, "** or pow()")`,
modelled by `pyNumberPower` / `ternaryOp` (`TypeObj/Protocol.lean`). -/
def builtinPow (rt : Rt) (base exp mod : Val) : M Val :=
  pyNumberPower rt base exp mod                           -- :2295 `PyNumber_Power(base, exp, mod)`

/-- The `TypeError` of `binop_type_error` with two operands: `unsupported operand type(s) for
** or pow(): '<type of v>' and '<type of u>'`, names cut to 100 bytes
(Objects/abstract.c:999-1008). -/
def powMsg2 (w : World) (v u : Val) : String :=
  "unsupported operand type(s) for " ++ trunc 100 "** or pow()" ++
    ": '" ++ trunc 100 (typeName w v) ++ "' and '" ++ trunc 100 (typeName w u) ++ "'"

/-- The `TypeError` of `binop_type_error` with three operands (Objects/abstract.c:999-1008). -/
def powMsg3 (w : World) (v u z : Val) : String :=
  "unsupported operand type(s) for " ++ trunc 100 "** or pow()" ++
    ": '" ++ trunc 100 (typeName w v) ++ "', '" ++ trunc 100 (typeName w u) ++
    "', '" ++ trunc 100 (typeName w z) ++ "'"

/-! ## The clinic wrapper

The input of :2276-2288 has `base: object`, `exp: object`, `mod: object = None`, so the
generated wrapper takes both positionals and keywords, fills `mod` with `None` (:2282), and
rejects too many arguments, a missing required one, a parameter given twice and an unknown
keyword with the `TypeError`s of `vgetargskeywordsfast` (Python/getargs.c). It then runs the
body. -/

/-- `builtin_pow` (the clinic wrapper of :2276-2288) followed by `builtin_pow_impl`. `base`,
`exp` and the optional `mod` may be given by position or by name, in any order; `mod` defaults
to `None` (:2282). -/
def powModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  -- `nargs + nkwargs > len` for `"OO|O:pow"`, Python/getargs.c:2333-2346
  -- (`vgetargskeywordsfast_impl`; not _PyArg_UnpackKeywords at :2576); with no positional
  -- argument the message says "keyword arguments".
  if args.length + kw.length > 3 then
    if args.length == 0 then
      typeErr s!"pow() takes at most 3 keyword arguments ({kw.length} given)"
    else
      typeErr s!"pow() takes at most 3 arguments ({args.length + kw.length} given)"
  let get (i : Nat) (n : String) : Option Val :=
    (args[i]?).orElse (fun _ => (kw.find? (fun p => p.1 == n)).map (fun p => p.2))
  -- The required parameters: `pow() missing required argument '<name>' (pos <i>)`
  -- (Python/getargs.c).
  let some base := get 0 "base" | typeErr "pow() missing required argument 'base' (pos 1)"
  let some exp := get 1 "exp" | typeErr "pow() missing required argument 'exp' (pos 2)"
  -- `argument for pow() given by name ('<name>') and position (<i>)` for a parameter that a
  -- positional argument already filled (Python/getargs.c).
  let dup := [(0, "base"), (1, "exp"), (2, "mod")].find? fun p =>
    p.1 < args.length && (kw.find? (fun q => q.1 == p.2)).isSome
  if let some (i, n) := dup then
    typeErr s!"argument for pow() given by name ('{n}') and position ({i + 1})"
  -- `pow() got an unexpected keyword argument '<name>'`, followed by ` Did you mean '<kw>'?`
  -- from `_Py_CalculateSuggestions` when close (Python/getargs.c:1605-1615, :1979-1995).
  if let some (n, _) := kw.find? (fun p => p.1 != "base" && p.1 != "exp" && p.1 != "mod") then
    typeErr (unexpectedKwMsg "pow" ["base", "exp", "mod"] n)
  builtinPow rt base exp ((get 2 "mod").getD .none)          -- :2295

/-! ## What the body promises -/

/-- **The docstring promise of :2284-2287, over every runtime, operand and world**, for the
body of `builtin_pow_impl`.

* For an exact `int` base and exponent, two arguments are the exact integer power `n ** e`
  (`longPow`, the `PyLong_Type` `nb_power` slot, Objects/longobject.c).
* With a third argument the result is `base ** exp % mod` with the remainder of `long_pow`:
  `Int.fmod (n ** e) m`, which has the sign of the modulus, matching Python's `%`; a zero
  modulus is `ValueError "pow() 3rd argument cannot be 0"`, checked first.
* Otherwise the answer is the first non-`NotImplemented` answer of the `nb_power` candidates
  (`ternary_op`'s order, with the subclass rule and a shared slot function called once),
  returned as it is, whatever object a user `__pow__`/`__rpow__` returns; an exception from
  that callback propagates unchanged; and when every candidate declines, the `TypeError`
  `unsupported operand type(s) for ** or pow(): 'X' and 'Y'` (two names when the modulus is
  `None`) or `... 'X', 'Y', 'Z'` (three names otherwise), with the names cut to 100 bytes and
  read after the calls.

The `0 ≤ e ≤ 10000` bound is `longPow`'s: above it the library's model of `long_pow` is a
`gap%` (the modular exponentiation it does not compute), and a negative exponent is C's
`float_pow` path, whose float is `floatPow`'s; neither is pinned here. -/
def PowValue : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ n e : Int, slotIn w (.int n) .nb_power = some (.c .int) →
      0 ≤ e → e ≤ 10000 →
      builtinPow rt (.int n) (.int e) .none w = .ok (.int (n ^ e.toNat)) w) ∧
    (∀ n e m : Int, slotIn w (.int n) .nb_power = some (.c .int) →
      0 ≤ e → e ≤ 10000 → m ≠ 0 →
      builtinPow rt (.int n) (.int e) (.int m) w =
        .ok (.int (Int.fmod (n ^ e.toNat) m)) w) ∧
    (∀ n e : Int, slotIn w (.int n) .nb_power = some (.c .int) →
      builtinPow rt (.int n) (.int e) (.int 0) w =
        .err (.exc B.ValueError "pow() 3rd argument cannot be 0" none) w) ∧
    (∀ (v u z : Val) (f : SlotFn), slotIn w v .nb_power = some f →
      slotIn w u .nb_power = none →
      (∀ (x : Val) (w₁ : World), callNbPower rt f v u z w = .ok x w₁ →
          x.is .notImpl = false → builtinPow rt v u z w = .ok x w₁) ∧
      (∀ (e : PyErr) (w₁ : World), callNbPower rt f v u z w = .err e w₁ →
          builtinPow rt v u z w = .err e w₁)) ∧
    (∀ (v u z : Val) (g : SlotFn), slotIn w v .nb_power = none →
      slotIn w u .nb_power = some g →
      (∀ (x : Val) (w₁ : World), callNbPower rt g v u z w = .ok x w₁ →
          x.is .notImpl = false → builtinPow rt v u z w = .ok x w₁) ∧
      (∀ (e : PyErr) (w₁ : World), callNbPower rt g v u z w = .err e w₁ →
          builtinPow rt v u z w = .err e w₁)) ∧
    (∀ (v u z : Val), slotIn w v .nb_power = none → slotIn w u .nb_power = none →
      slotIn w z .nb_power = none →
      builtinPow rt v u z w =
        .err (.exc B.TypeError
          (if z.is .none then powMsg2 w v u else powMsg3 w v u z) none) w)

theorem powValue_proven : PowValue := by
  intro rt w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n e hs h0 h1
    have h0' : ¬ e < 0 := by omega
    have h1' : ¬ e > 10000 := by omega
    unfold builtinPow pyNumberPower ternaryOp
    simp [M.bind_app, getW_app, M.pure_app, typeOf, Val.is, hs, bne_iff_ne, ne_eq,
      not_true_eq_false, ite_true, ite_false, callNbPower, longPow, intOf, h0', h1']
  · intro n e m hs h0 h1 hm
    have h0' : ¬ e < 0 := by omega
    have h1' : ¬ e > 10000 := by omega
    have hm' : ¬ m = 0 := by omega
    unfold builtinPow pyNumberPower ternaryOp
    simp [M.bind_app, getW_app, M.pure_app, typeOf, Val.is, hs, bne_iff_ne, ne_eq,
      not_true_eq_false, ite_true, ite_false, callNbPower, longPow, intOf, h0', h1', hm']
  · intro n e hs
    unfold builtinPow pyNumberPower ternaryOp
    simp [M.bind_app, getW_app, M.pure_app, typeOf, Val.is, hs, bne_iff_ne, ne_eq,
      not_true_eq_false, ite_true, ite_false, callNbPower, longPow, intOf, valueErr, raiseC]
  · intro v u z f hv hu
    constructor
    · intro x w₁ hx hn
      unfold builtinPow pyNumberPower ternaryOp
      simp only [M.bind_app, getW_app, M.pure_app, typeOf, Val.is, hv, hu, hx]
      cases x <;> simp_all [Val.is]
    · intro e w₁ he
      unfold builtinPow pyNumberPower ternaryOp
      simp [M.bind_app, getW_app, M.pure_app, typeOf, Val.is, hv, hu, he]
  · intro v u z g hv hu
    have hne : typeOf w u ≠ typeOf w v := by
      intro h
      have hs : slotIn w u .nb_power = slotIn w v .nb_power := by
        unfold slotIn
        rw [h]
      rw [hs, hv] at hu
      cases hu
    constructor
    · intro x w₁ hx hn
      unfold builtinPow pyNumberPower ternaryOp
      simp [M.bind_app, getW_app, M.pure_app, Val.is, hv, hu, hx, hne]
      cases x <;> simp_all [Val.is]
    · intro e w₁ he
      unfold builtinPow pyNumberPower ternaryOp
      simp [M.bind_app, getW_app, M.pure_app, Val.is, hv, hu, he, hne]
  · intro v u z hv hu hz
    unfold builtinPow pyNumberPower ternaryOp
    simp only [M.bind_app, getW_app, M.pure_app, Val.is, hv, hu, hz, typeErr, raiseC]
    by_cases hz' : z.is .none = true
    · simp [hz', hz, beq_iff_eq, powMsg2]
    · simp [hz', hz, beq_iff_eq, powMsg3]

/-! ## What the wrapper promises -/

/-- **`builtin_pow`'s argument handling** (:2276-2288), over every runtime, argument list,
keyword list and world: two or three positional arguments run the body with `mod = None`
(:2282) or the third argument; `base`, `exp` and `mod` may also be passed by name, in any
order, with `mod` optional; more than three arguments in all raise `TypeError "pow() takes at
most 3 arguments (N given)"` (`"pow() takes at most 3 keyword arguments (N given)"` when no
argument is positional); a missing `base` or `exp` raises `pow() missing required
argument '<name>' (pos <i>)` before a duplicate or an unknown keyword is reported; a parameter
given both by position and by name raises `argument for pow() given by name ('<name>') and
position (<i>)`; and any other keyword raises `pow() got an unexpected keyword argument
'<name>'`. With only keyword arguments the overfull message says `keyword arguments` instead
of `arguments`, as `_PyArg_UnpackKeywords` does for `nargs == 0`. -/
def PowArgs : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ b e, powModel rt [b, e] [] w = builtinPow rt b e .none w) ∧
    (∀ b e m, powModel rt [b, e, m] [] w = builtinPow rt b e m w) ∧
    (∀ b e, powModel rt [] [("base", b), ("exp", e)] w = builtinPow rt b e .none w) ∧
    (∀ b e, powModel rt [] [("exp", e), ("base", b)] w = builtinPow rt b e .none w) ∧
    (∀ b e m, powModel rt [] [("base", b), ("exp", e), ("mod", m)] w =
      builtinPow rt b e m w) ∧
    (∀ b e m, powModel rt [] [("base", b), ("mod", m), ("exp", e)] w =
      builtinPow rt b e m w) ∧
    (∀ b e m, powModel rt [] [("exp", e), ("base", b), ("mod", m)] w =
      builtinPow rt b e m w) ∧
    (∀ b e m, powModel rt [] [("exp", e), ("mod", m), ("base", b)] w =
      builtinPow rt b e m w) ∧
    (∀ b e m, powModel rt [] [("mod", m), ("base", b), ("exp", e)] w =
      builtinPow rt b e m w) ∧
    (∀ b e m, powModel rt [] [("mod", m), ("exp", e), ("base", b)] w =
      builtinPow rt b e m w) ∧
    (∀ b e, powModel rt [b] [("exp", e)] w = builtinPow rt b e .none w) ∧
    (∀ b e m, powModel rt [b] [("exp", e), ("mod", m)] w = builtinPow rt b e m w) ∧
    (∀ b e m, powModel rt [b] [("mod", m), ("exp", e)] w = builtinPow rt b e m w) ∧
    (∀ b e m, powModel rt [b, e] [("mod", m)] w = builtinPow rt b e m w) ∧
    (∀ (kw : Kw), kw.length > 3 →
      powModel rt [] kw w =
        (typeErr s!"pow() takes at most 3 keyword arguments ({kw.length} given)"
          : M Val) w) ∧
    (∀ (v : Val) (args : List Val) (kw : Kw), args.length + kw.length > 3 →
      powModel rt (v :: args) kw w =
        (typeErr s!"pow() takes at most 3 arguments ({args.length + 1 + kw.length} given)"
          : M Val) w) ∧
    (∀ (kw : Kw), kw.length ≤ 3 → kw.find? (fun p => p.1 == "base") = none →
      powModel rt [] kw w =
        (typeErr "pow() missing required argument 'base' (pos 1)" : M Val) w) ∧
    (∀ (b : Val) (kw : Kw), kw.length ≤ 2 →
      kw.find? (fun p => p.1 == "exp") = none →
      powModel rt [b] kw w =
        (typeErr "pow() missing required argument 'exp' (pos 2)" : M Val) w) ∧
    (∀ (kw : Kw) (b : Val), kw.length ≤ 3 →
      kw.find? (fun p => p.1 == "base") = some ("base", b) →
      kw.find? (fun p => p.1 == "exp") = none →
      powModel rt [] kw w =
        (typeErr "pow() missing required argument 'exp' (pos 2)" : M Val) w) ∧
    (∀ (b e x : Val), powModel rt [b, e] [("exp", x)] w =
      (typeErr "argument for pow() given by name ('exp') and position (2)" : M Val) w) ∧
    (∀ (b x e : Val), powModel rt [b] [("base", x), ("exp", e)] w =
      (typeErr "argument for pow() given by name ('base') and position (1)" : M Val) w) ∧
    (∀ (b e x : Val), powModel rt [b, e] [("x", x)] w =
      (typeErr "pow() got an unexpected keyword argument 'x'" : M Val) w) ∧
    (∀ (b e x : Val), powModel rt [b, e] [("modd", x)] w =
      (typeErr "pow() got an unexpected keyword argument 'modd'. Did you mean 'mod'?" : M Val) w)

theorem powArgs_proven : PowArgs := by
  intro rt w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b e; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e; simp [powModel]
  · intro b e; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e m; simp [powModel]
  · intro b e m; simp [powModel]
  · intro kw h
    simp [powModel, h, typeErr, raiseC]
  · intro v args kw h
    have h' : 3 < args.length + 1 + kw.length := by omega
    simp [powModel, h', typeErr, raiseC]
  · intro kw h3 hk
    have h3' : ¬ 3 < kw.length := by omega
    simp [powModel, h3', hk, typeErr, raiseC]
  · intro b kw h3 hk
    have h3' : ¬ 3 < 1 + kw.length := by omega
    simp [powModel, h3', hk, typeErr, raiseC]
  · intro kw b h3 hb hk
    have h3' : ¬ 3 < kw.length := by omega
    simp [powModel, h3', hb, hk, typeErr, raiseC]
  · intro b e x
    simp [powModel, typeErr, raiseC]
    decide
  · intro b x e
    simp [powModel, typeErr, raiseC]
    decide
  · intro b e x
    simp [powModel, typeErr, raiseC]
    decide +kernel
  · intro b e x
    simp [powModel, typeErr, raiseC, unexpectedKwMsg, calcSuggestion]
    decide +kernel

/-! ## Registry and difftest -/

def entries : List Entry := [
  { id := "bltin-pow-impl-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_pow_impl"]
    statement := "pow(base, exp) is base ** exp and pow(base, exp, mod) is base ** exp % mod: for exact ints the exact integer power and the modular power with long_pow's remainder (the sign of the modulus, ValueError 'pow() 3rd argument cannot be 0' for a zero modulus); otherwise the first non-NotImplemented answer of the operands' nb_power slots in ternary_op order, whatever object a user __pow__/__rpow__ returns, with any exception from one propagated unchanged, and TypeError \"unsupported operand type(s) for ** or pow(): 'X' and 'Y'\" (or three names when mod is not None, names read after the calls) when every slot declines."
    source := "docstring, Python/bltinmodule.c:2284-2287"
    status := .proven, prop := ``PowValue, thm := some ``powValue_proven },
  { id := "bltin-pow-impl-args", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_pow_impl"]
    statement := "pow takes base and exp, and an optional mod defaulting to None, by position or by name in any order, and runs PyNumber_Power with them; more than 3 arguments raise TypeError 'pow() takes at most 3 arguments (N given)' ('pow() takes at most 3 keyword arguments (N given)' with no positional argument), a missing base or exp raises \"pow() missing required argument '<name>' (pos <i>)\" before a duplicate or unknown keyword, a parameter given twice raises \"argument for pow() given by name ('<name>') and position (<i>)\", and any other keyword raises \"pow() got an unexpected keyword argument '<name>'\" with \". Did you mean '<near>'?\" when _Py_CalculateSuggestions finds a close parameter name (e.g. modd -> mod)."
    source := "docstring, Python/bltinmodule.c:2276-2288 (clinic input); Python/getargs.c:1605-1615 and :1979-1995, :2333-2346 (vgetargskeywordsfast_impl)"
    status := .proven, prop := ``PowArgs, thm := some ``powArgs_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_pow_impl", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `pow(...)` run `powModel`, i.e. the clinic wrapper
and the body; every other statement runs as `TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_pow_impl" => some (Scenario.runJson (fun n =>
      if n == "pow" then some powModel else none) j)
  | _ => none

end PyLean.Bltin.PowImpl
