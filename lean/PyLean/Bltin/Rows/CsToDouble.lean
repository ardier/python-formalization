import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.FloatOps
import PyLean.Bltin.Scenario
import PyLean.Binary64.Model

/-!
`cs_to_double`, Python/bltinmodule.c:2851-2860, CPython 3.15.2.

`cs_to_double` is the final step of the improved Kahan–Babuška compensated summation
(:2819-2824 cites Neumaier 1974 and the Wikipedia article). It is a `static inline`
helper of `builtin_sum_impl`, so it takes no Python objects: a `CompensatedSum`
(`{hi, lo}`, :2826-2829) and returns the `double` that represents the compensated
sum. Its only callee is `isfinite` (callees.md), modelled by the exact binary64
`F64.isFinite` (Binary64/Model.lean; for `F64` it is `!isNaN && !isInf`, the
`CDouble.isfinite` of LongObj/ComplexCore.lean:76); the addition `+` is the exact
`F64.add`, so the mirror below is IEEE 754 exact and can be evaluated by the kernel.

The difftest runs it as a `typeobj` scenario: the scenario defines a `cs_to_double`
that mirrors the C body over Python floats (which are binary64), and the top-level
probes of `cs_to_double(...)` run `csToDoubleModel` here instead. A scenario `float`
is a heap object holding `.boxed (.float bits)` (TypeObj/FloatOps.lean), so the model
reads the two doubles out of the world before it runs the body.
-/

namespace PyLean.Bltin.CsToDouble

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj PyLean.Binary64

/-- `CompensatedSum`, Python/bltinmodule.c:2826-2829: `hi` the high-order bits of a
running sum, `lo` a running compensation for lost low-order bits. Both are `double`. -/
structure CompensatedSum where
  hi : F64
  lo : F64

/-- `cs_to_double`, Python/bltinmodule.c:2851-2860. The C body, with its comment
(:2853-2855): "Avoid losing the sign on a negative result, and don't let adding the
compensation convert an infinite or overflowed sum to a NaN." The callee `isfinite` is
`F64.isFinite` (Binary64/Model.lean, the exact binary64 model, `!isNaN && !isInf`);
the C truthiness of `total.lo` is `total.lo != 0.0`, i.e. `!F64.isZero` here (the NaN
and the infinities are truthy, `±0.0` falsy); `+` is `F64.add`. -/
def csToDouble (total : CompensatedSum) : F64 :=
  if !F64.isZero total.lo && F64.isFinite total.lo then  -- Python/bltinmodule.c:2856 `if (total.lo && isfinite(total.lo))`
    F64.add total.hi total.lo                            -- Python/bltinmodule.c:2857 `return total.hi + total.lo;`
  else
    total.hi                                              -- Python/bltinmodule.c:2859 `return total.hi;`

/-- The `double` of an exact `float` value, `none` for anything else: a `float`
subclass instance, an `int`, any other object. The C caller of `cs_to_double` has
already produced a `CompensatedSum` of `double`s; this is the model's stand-in for
those `double`s, and it refuses what the C caller's `PyFloat_AS_DOUBLE` would have
refused. -/
def exactDouble (w : World) (v : Val) : Option F64 :=
  if typeOf w v == B.float then floatOf w v else none

/-- The message for an argument that is not a `(hi, lo)` tuple of two floats. -/
def csToDoubleArgErr : String := "cs_to_double() takes a (hi, lo) tuple of floats"

/-- `cs_to_double` over the object model: the C body applied to the floats a scenario
passes. A scenario `CompensatedSum` is a tuple, a heap object, so the body reads the
two doubles out of the world (`exactDouble`), runs `csToDouble` and repacks the result
as a float. The C body has no argument checks; the shape check is the model's own,
standing in for the `CompensatedSum` the C caller guarantees. -/
def builtinCsToDouble (_rt : Rt) (total : Val) : M Val := do
  let w ← getW
  match total with
  | .tuple [v1, v2] =>
    match exactDouble w v1, exactDouble w v2 with
    | some hi, some lo => pure (.float (csToDouble ⟨hi, lo⟩).bits)  -- Python/bltinmodule.c:2857 / :2859
    | _, _ => typeErr csToDoubleArgErr
  | _ => typeErr csToDoubleArgErr

/-- The scenario model of `cs_to_double`: the clinic argument check a generated wrapper
would apply (no keywords, exactly one positional argument), then the body. The C helper
itself has no such check; this is the difftest interface `Rt → List Val → Kw → M Val`. -/
def csToDoubleModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "cs_to_double() takes no keyword arguments"
  match args with
  | [total] => builtinCsToDouble rt total
  | _ => typeErr s!"cs_to_double() takes exactly 1 argument ({args.length} given)"

/-- **`cs_to_double` is the compensated sum's `double`, over every runtime, world and
value.** Whenever the argument is a two-element tuple whose entries are exact floats
`hi`, `lo`, the result is the float `hi + lo` when `lo` is a non-zero finite `double`
and `hi` otherwise — that is exactly `csToDouble` applied to those two doubles. So a
model that always raised, or that always returned `hi`, or that always added `lo`,
would not satisfy this. -/
def CsToDoubleValue : Prop :=
  ∀ (rt : Rt) (total : Val) (w : World),
    ∀ (v1 v2 : Val) (hi lo : F64),
      total = .tuple [v1, v2] →
      exactDouble w v1 = some hi → exactDouble w v2 = some lo →
      builtinCsToDouble rt total w =
        .ok (.float (csToDouble ⟨hi, lo⟩).bits) w

theorem csToDoubleValue_proven : CsToDoubleValue := by
  intro rt total w v1 v2 hi lo htotal h1 h2
  subst htotal
  simp only [builtinCsToDouble, M.bind_app, getW_app, M.pure_app, h1, h2]

def entries : List Entry := [
  { id := "bltin-cs-to-double-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["cs_to_double"]
    statement := "For every runtime, world and value (total): when total is a two-element tuple whose entries are exact floats hi, lo, cs_to_double returns the float hi + lo (IEEE 754 round-to-nearest) if lo is a non-zero finite double, and hi otherwise; any other argument raises TypeError."
    source := "invariant, Python/bltinmodule.c:2851-2860 (cs_to_double, the compensated sum's final value; Neumaier compensated summation, :2819-2824)"
    status := .proven, prop := ``CsToDoubleValue, thm := some ``csToDoubleValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "cs_to_double", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `cs_to_double(...)` run `csToDoubleModel`;
the rest runs as `TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "cs_to_double" => some (Scenario.runJson (fun n => if n == "cs_to_double" then some csToDoubleModel else none) j)
  | _ => none

end PyLean.Bltin.CsToDouble
