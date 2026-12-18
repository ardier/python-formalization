import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.FloatOps
import PyLean.Bltin.Scenario
import PyLean.Binary64.Model

/-!
`cs_from_double`, Python/bltinmodule.c:2831-2835, CPython 3.15.2.

`cs_from_double` is the initialisation step of the improved Kahan–Babuška compensated
summation (:2819-2824 cites Neumaier 1974 and the Wikipedia article). It is a
`static inline` helper of `builtin_sum_impl`, so it takes no Python objects: a
`double x` and returns a `CompensatedSum` (`{hi, lo}`, :2826-2829) whose `hi` is `x`
and whose `lo` is the zero-initialised compensation, i.e. positive zero. Its C body is
the single `return (CompensatedSum) {x};` (:2834) — no branches, checks, loops, calls
or error messages, and callees.md lists no callee — so the mirror below is that one
construction. It is arithmetic-free, hence IEEE 754 exact and evaluable by the kernel.

The difftest runs it as a `typeobj` scenario: the scenario defines a `cs_from_double`
that mirrors the C body over Python floats (which are binary64), and the top-level
probes of `cs_from_double(...)` run `csFromDoubleModel` here instead. A scenario
`float` is a heap object holding `.boxed (.float bits)` (TypeObj/FloatOps.lean), so the
model reads the double out of the world before it runs the body.
-/

namespace PyLean.Bltin.CsFromDouble

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj PyLean.Binary64

/-- `CompensatedSum`, Python/bltinmodule.c:2826-2829: `hi` the high-order bits of a
running sum, `lo` a running compensation for lost low-order bits. Both are `double`. -/
structure CompensatedSum where
  hi : F64
  lo : F64

/-- `cs_from_double`, Python/bltinmodule.c:2831-2835. The C body is the single
`return (CompensatedSum) {x};` (:2834): a compound literal that initialises `hi` with
`x` and zero-initialises the remaining member `lo`, i.e. positive zero (`F64.zero false`,
IEEE 754 bits `0`). There is no callee to model (callees.md is empty). -/
def csFromDouble (x : F64) : CompensatedSum :=
  { hi := x, lo := F64.zero false }  -- Python/bltinmodule.c:2834 `return (CompensatedSum) {x};`

/-- The `double` of an exact `float` value, `none` for anything else: a `float`
subclass instance, an `int`, any other object. The C caller of `cs_from_double` has
already produced a `double`; this is the model's stand-in for that `double`, and it
refuses what the C caller's `PyFloat_AS_DOUBLE` would have refused. -/
def exactDouble (w : World) (v : Val) : Option F64 :=
  if typeOf w v == B.float then floatOf w v else none

/-- The message for an argument that is not a float. -/
def csFromDoubleArgErr : String := "cs_from_double() takes a float"

/-- `cs_from_double` over the object model: the C body applied to the float a scenario
passes. A scenario `float` is a heap object, so the body reads the double out of the
world (`exactDouble`), runs `csFromDouble` and repacks the result as a tuple of floats.
The C body has no argument checks; the shape check is the model's own, standing in for
the `double` the C caller guarantees. -/
def builtinCsFromDouble (_rt : Rt) (x : Val) : M Val := do
  let w ← getW
  match exactDouble w x with
  | some xb =>
    let r := csFromDouble xb
    pure (.tuple [.float r.hi.bits, .float r.lo.bits])  -- Python/bltinmodule.c:2834
  | none => typeErr csFromDoubleArgErr

/-- The scenario model of `cs_from_double`: the clinic argument check a generated wrapper
would apply (no keywords, exactly one positional argument), then the body. The C helper
itself has no such check; this is the difftest interface `Rt → List Val → Kw → M Val`. -/
def csFromDoubleModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "cs_from_double() takes no keyword arguments"
  match args with
  | [x] => builtinCsFromDouble rt x
  | _ => typeErr s!"cs_from_double() takes exactly 1 argument ({args.length} given)"

/-- **`cs_from_double` is the compensated sum's initial value, over every runtime, world
and value.** Whenever the argument is an exact float whose `double` is `xb`, the result
is the tuple `(xb, 0.0)` — the `CompensatedSum` with `hi := xb` and `lo` positive zero
(IEEE 754 bits `0`) — that is exactly `csFromDouble xb` repacked. So a model that always
raised, or that always returned `(0.0, xb)`, or that dropped the zero compensation, would
not satisfy this. -/
def CsFromDoubleValue : Prop :=
  ∀ (rt : Rt) (x : Val) (w : World),
    ∀ (xb : F64),
      exactDouble w x = some xb →
      builtinCsFromDouble rt x w =
        .ok (.tuple [.float (csFromDouble xb).hi.bits, .float (csFromDouble xb).lo.bits]) w

theorem csFromDoubleValue_proven : CsFromDoubleValue := by
  intro rt x w xb h
  simp only [builtinCsFromDouble, M.bind_app, getW_app, M.pure_app, h]

def entries : List Entry := [
  { id := "bltin-cs-from-double-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["cs_from_double"]
    statement := "For every runtime, world and value (x): when x is an exact float with double xb, cs_from_double returns the tuple (xb, 0.0) — the CompensatedSum with hi = xb and lo = positive zero (IEEE 754 bits 0); any other argument raises TypeError."
    source := "invariant, Python/bltinmodule.c:2831-2835 (cs_from_double, the compensated sum's initial value; Neumaier compensated summation, :2819-2824)"
    status := .proven, prop := ``CsFromDoubleValue, thm := some ``csFromDoubleValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "cs_from_double", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `cs_from_double(...)` run `csFromDoubleModel`;
the rest runs as `TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "cs_from_double" => some (Scenario.runJson (fun n => if n == "cs_from_double" then some csFromDoubleModel else none) j)
  | _ => none

end PyLean.Bltin.CsFromDouble
