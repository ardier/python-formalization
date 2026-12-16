import PyLean.TypeObj.Call
import PyLean.Binary64.HexProps

/-!
`abs` and `len`, Python/bltinmodule.c of CPython 3.15.2, over the object model of `TypeObj`
(`World`, `Rt`, the slots). Both are one call into Objects/abstract.c, whose models are
`pyNumberAbsolute` and `pyObjectSize`; a class that defines `__abs__` or `__len__` runs its
method through `rt`, which may raise, return anything, or change the world.

`callBuiltin` (TypeObj/Call.lean), which the interpreter and the `typeobj` difftest run for the
names `abs` and `len`, is shown below to be these definitions after the clinic's argument check.
-/

namespace PyLean.Bltin

open PyLean.TypeObj

/-- `builtin_abs`, Python/bltinmodule.c:368-372: `return PyNumber_Absolute(number);`
(`UNARY_FUNC`, Objects/abstract.c:1374-1387, `pyNumberAbsolute`). -/
def builtinAbs (rt : Rt) (number : Val) : M Val := pyNumberAbsolute rt number

/-- `builtin_len`, Python/bltinmodule.c:1998-2009. `PyObject_Size` (Objects/abstract.c:57-72)
returns `-1` exactly when it raised (the `assert(PyErr_Occurred())` of :2005), which is the
error path of `M`; otherwise `PyLong_FromSsize_t(res)` (:2008). -/
def builtinLen (rt : Rt) (obj : Val) : M Val := do
  let res ← pyObjectSize rt obj                    -- :2003
  pure (.int res)                                  -- :2008

theorem callBuiltin_abs (rt : Rt) (self : Option Val) (o : Val) (kw : Kw) (owner : Option Addr) :
    callBuiltin rt .abs self [o] kw owner =
      (checkBuiltinArgs .abs self [o] kw owner >>= fun _ => builtinAbs rt o) := by
  funext w
  simp only [callBuiltin, builtinAbs, M.bind_app, getW_app]

theorem callBuiltin_len (rt : Rt) (self : Option Val) (o : Val) (kw : Kw) (owner : Option Addr) :
    callBuiltin rt .len self [o] kw owner =
      (checkBuiltinArgs .len self [o] kw owner >>= fun _ => builtinLen rt o) := by
  funext w
  simp only [callBuiltin, builtinLen, M.bind_app, getW_app]
  split <;> rfl

/-! ## `abs` -/

/-- `abs(x)`, every branch of `PyNumber_Absolute`: "Return the absolute value of a number. The
argument may be an integer, a floating-point number, or an object implementing `__abs__()`"
(Doc/library/functions.rst). For an `int` (or `bool`, or an `int` subclass without its own
`__abs__`) the exact absolute value, as a new exact `int`; for a `float` the value with its
sign cleared (so `abs(-0.0)` is `0.0`); for a class with `__abs__` whatever it returns, in the
world it leaves; for any type without `nb_absolute` `TypeError` naming the type. -/
def AbsValue : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (∀ n : Int, slotIn w o .nb_absolute = some (.c .int) → intOf w o = some n →
      builtinAbs rt o w = .ok (.int (n.natAbs : Int)) w) ∧
    (∀ x, slotIn w o .nb_absolute = some (.c .float) → floatOf w o = some x →
      builtinAbs rt o w = mkFloat x.abs w ∧
        x.abs.sign = false ∧ x.abs.bexp = x.bexp ∧ x.abs.frac = x.frac) ∧
    (slotIn w o .nb_absolute = some .generic →
      builtinAbs rt o w = vectorcallMethod rt "__abs__" [o] w) ∧
    (slotIn w o .nb_absolute = none →
      builtinAbs rt o w = (typeErr s!"bad operand type for abs(): '{trunc 200 (typeName w o)}'" : M Val) w)

theorem absValue_proven : AbsValue := by
  intro rt o w
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hs hi
    simp [builtinAbs, pyNumberAbsolute, unaryFunc, callUnaryNb, hs, hi]
  · intro x hs hx
    refine ⟨?_, ?_⟩
    · simp [builtinAbs, pyNumberAbsolute, unaryFunc, callUnaryNb, hs, hx]
    · exact Binary64.abs_fields x
  · intro hs
    simp [builtinAbs, pyNumberAbsolute, unaryFunc, callUnaryNb, hs]
  · intro hs
    simp [builtinAbs, pyNumberAbsolute, unaryFunc, hs]

/-! ## `len` -/

/-- `len(s)`: "Return the length (the number of items) of an object. The argument may be a
sequence ... or a collection"; "CPython implementation detail: len raises OverflowError on
lengths larger than sys.maxsize" (Doc/library/functions.rst); `__len__` "should return the
length of the object, an integer >= 0" (Doc/reference/datamodel.rst). Every branch of
`PyObject_Size` as `len` sees it: the item count of a `str`, `tuple`, `list` or `dict`; for a
class with `__len__` its result as an `int` if it is in `[0, sys.maxsize]`, `ValueError` below,
`OverflowError` above, `TypeError` for a result without `__index__`, and its exception as it
is; `TypeError` for a type with neither length slot. -/
def LenValue : Prop :=
  ∀ (rt : Rt) (o : Val) (w : World),
    (∀ s, slotIn w o .sq_length = some (.c .str) → strOf w o = some s →
      builtinLen rt o w = .ok (.int s.toList.length) w) ∧
    (∀ xs, slotIn w o .sq_length = some (.c .tuple) → tupleOf w o = some xs →
      builtinLen rt o w = .ok (.int xs.length) w) ∧
    (∀ xs, slotIn w o .sq_length = some (.c .list) → listOf w o = some xs →
      builtinLen rt o w = .ok (.int xs.length) w) ∧
    (∀ es, slotIn w o .sq_length = none → slotIn w o .mp_length = some (.c .dict) →
      dictOf w o = some es → builtinLen rt o w = .ok (.int es.length) w) ∧
    (slotIn w o .sq_length = some .generic → ∀ r w₁,
      vectorcallMethod rt "__len__" [o] w = .ok r w₁ → ∀ n : Int, intOf w₁ r = some n →
        builtinLen rt o w =
          if n < 0 then (valueErr "__len__() should return >= 0" : M Val) w₁
          else if n ≤ PyLean.ssizeMax then .ok (.int n) w₁
          else (overflowErr s!"cannot fit '{trunc 200 (typeName w₁ r)}' into an index-sized integer" : M Val) w₁) ∧
    (slotIn w o .sq_length = some .generic → ∀ r w₁,
      vectorcallMethod rt "__len__" [o] w = .ok r w₁ → intOf w₁ r = none → indexCheck w₁ r = false →
        builtinLen rt o w =
          (typeErr s!"'{trunc 200 (typeName w₁ r)}' object cannot be interpreted as an integer" : M Val) w₁) ∧
    (slotIn w o .sq_length = some .generic → ∀ e w₁,
      vectorcallMethod rt "__len__" [o] w = .err e w₁ → builtinLen rt o w = .err e w₁) ∧
    (slotIn w o .sq_length = none → slotIn w o .mp_length = none →
      builtinLen rt o w = (typeErr s!"object of type '{trunc 200 (typeName w o)}' has no len()" : M Val) w)

theorem lenValue_proven : LenValue := by
  intro rt o w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hv; simp [builtinLen, pyObjectSize, callLen, hs, hv]
  · intro xs hs hv; simp [builtinLen, pyObjectSize, callLen, hs, hv]
  · intro xs hs hv; simp [builtinLen, pyObjectSize, callLen, hs, hv]
  · intro es hs hm hv; simp [builtinLen, pyObjectSize, pyMappingSize, callLen, hs, hm, hv]
  · intro hs r w₁ hc n hn
    have base : ∀ x, (if n < 0 then (valueErr "__len__() should return >= 0" : M Val) w₁
          else if n ≤ PyLean.ssizeMax then .ok (.int n) w₁
          else (overflowErr s!"cannot fit '{trunc 200 (typeName w₁ r)}' into an index-sized integer" : M Val) w₁) = x →
        builtinLen rt o w = x := by
      intro x hx
      subst hx
      by_cases h0 : n < 0
      · simp [builtinLen, pyObjectSize, callLen, slotSqLength, numberIndex, hs, hc, hn, h0, valueErr, raiseC]
      · have h2 : (-9223372036854775808 : Int) ≤ n := by omega
        have h3 : -(2 ^ 63 : Int) ≤ n := by omega
        by_cases h1 : n ≤ PyLean.ssizeMax
        · simp [builtinLen, pyObjectSize, callLen, slotSqLength, numberAsSsize, pyNumberIndex,
            numberIndex, hs, hc, hn, h0, h1, h2, h3, inSsize, PyLean.ssizeMin]
        · simp [builtinLen, pyObjectSize, callLen, slotSqLength, numberAsSsize, pyNumberIndex,
            numberIndex, hs, hc, hn, h0, h1, h2, h3, inSsize, PyLean.ssizeMin, overflowErr, raiseC]
    exact base _ rfl
  · intro hs r w₁ hc hn hi
    simp [builtinLen, pyObjectSize, callLen, slotSqLength, numberIndex, hs, hc, hn, hi, typeErr, raiseC]
  · intro hs e w₁ hc
    simp [builtinLen, pyObjectSize, callLen, slotSqLength, hs, hc]
  · intro hs hm
    simp [builtinLen, pyObjectSize, pyMappingSize, hs, hm, typeErr, raiseC]

end PyLean.Bltin
