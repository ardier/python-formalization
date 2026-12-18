import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.FloatOps
import PyLean.Bltin.Scenario
import PyLean.Binary64.Model

/-!
`cs_add`, Python/bltinmodule.c:2838-2848, CPython 3.15.2.

`cs_add` is the Neumaier step of the improved Kahan–Babuška compensated summation
(:2819-2824 cites Neumaier 1974 and the Wikipedia article). It is a `static inline`
helper of `builtin_sum_impl`, so it takes no Python objects: a `CompensatedSum`
(`{hi, lo}`, :2826-2829) and a `double x`, and returns a new `CompensatedSum`. Its
only callee is `fabs` (callees.md), modelled by the exact binary64 operation
`F64.abs` (Binary64/Model.lean); the arithmetic `+ - +=` and the comparison `>=` are
the exact `F64` operations too, so the mirror below is IEEE 754 exact and can be
evaluated by the kernel.

The difftest runs it as a `typeobj` scenario: the scenario defines a `cs_add` that
mirrors the C body over Python floats (which are binary64), and the top-level probes
of `cs_add(...)` run `csAddModel` here instead. A scenario `float` is a heap object
holding `.boxed (.float bits)` (TypeObj/FloatOps.lean), so the model reads the three
doubles out of the world before it runs the body.
-/

namespace PyLean.Bltin.CsAdd

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj PyLean.Binary64

/-- `CompensatedSum`, Python/bltinmodule.c:2826-2829: `hi` the high-order bits of a
running sum, `lo` a running compensation for lost low-order bits. Both are `double`. -/
structure CompensatedSum where
  hi : F64
  lo : F64

/-- `cs_add`, Python/bltinmodule.c:2838-2848, the Neumaier step. The C function takes
`total` by value and updates its `lo` field in place, then returns `{t, total.lo}`.
The callee `fabs` is `F64.abs` (Binary64/Model.lean, the exact binary64 model); `+`,
`-` and `>=` are `F64.add`, `F64.sub` and `F64.ge`. -/
def csAdd (total : CompensatedSum) (x : F64) : CompensatedSum :=
  let t := F64.add total.hi x                              -- Python/bltinmodule.c:2840 `double t = total.hi + x;`
  let lo :=
    if F64.ge (F64.abs total.hi) (F64.abs x) then          -- Python/bltinmodule.c:2841 `if (fabs(total.hi) >= fabs(x))`
      F64.add total.lo (F64.add (F64.sub total.hi t) x)    -- Python/bltinmodule.c:2842 `total.lo += (total.hi - t) + x;`
    else
      F64.add total.lo (F64.add (F64.sub x t) total.hi)    -- Python/bltinmodule.c:2845 `total.lo += (x - t) + total.hi;`
  { hi := t, lo := lo }                                    -- Python/bltinmodule.c:2847 `return (CompensatedSum) {t, total.lo};`

/-- The `double` of an exact `float` value, `none` for anything else: a `float`
subclass instance, an `int`, any other object. The C caller of `cs_add` has already
produced a `double`; this is the model's stand-in for that `double`, and it refuses
what the C caller's `PyFloat_AS_DOUBLE` would have refused. -/
def exactDouble (w : World) (v : Val) : Option F64 :=
  if typeOf w v == B.float then floatOf w v else none

/-- The message for arguments that are not a `(hi, lo)` tuple of two floats and a
float. -/
def csAddArgErr : String := "cs_add() takes a (hi, lo) tuple of floats and a float"

/-- `cs_add` over the object model: the C body applied to the floats a scenario
passes. A scenario `float` is a heap object, so the body reads the three doubles out
of the world (`exactDouble`), runs `csAdd` and repacks the result as a tuple of
floats. The C body has no argument checks; the shape check is the model's own, standing
in for the `CompensatedSum`/`double` the C caller guarantees. -/
def builtinCsAdd (_rt : Rt) (total x : Val) : M Val := do
  let w ← getW
  match total with
  | .tuple [v1, v2] =>
    match exactDouble w v1, exactDouble w v2, exactDouble w x with
    | some hi, some lo, some xb =>
      let r := csAdd ⟨hi, lo⟩ xb
      pure (.tuple [.float r.hi.bits, .float r.lo.bits])
    | _, _, _ => typeErr csAddArgErr
  | _ => typeErr csAddArgErr

/-- The scenario model of `cs_add`: the clinic argument check a generated wrapper
would apply (no keywords, exactly two positional arguments), then the body. The C
helper itself has no such check; this is the difftest interface `Rt → List Val → Kw → M Val`. -/
def csAddModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "cs_add() takes no keyword arguments"
  match args with
  | [total, x] => builtinCsAdd rt total x
  | _ => typeErr s!"cs_add() takes exactly 2 arguments ({args.length} given)"

/-- **`cs_add` is the Neumaier step, over every runtime, world and pair of values.**
Whenever the arguments are a two-element tuple whose entries and the second argument
are exact floats `hi`, `lo`, `x`, the result is the tuple whose first element is the
round-to-nearest sum `hi + x` and whose second is `lo` plus the branch's compensation,
`((hi - t) + x)` when `|hi| >= |x|` and `((x - t) + hi)` otherwise; that is exactly
`csAdd` applied to those three doubles. So a model that always raised, or that always
took one branch, would not satisfy this. -/
def CsAddValue : Prop :=
  ∀ (rt : Rt) (total x : Val) (w : World),
    ∀ (v1 v2 : Val) (hi lo xb : F64),
      total = .tuple [v1, v2] →
      exactDouble w v1 = some hi → exactDouble w v2 = some lo → exactDouble w x = some xb →
      builtinCsAdd rt total x w =
        .ok (.tuple [.float (csAdd ⟨hi, lo⟩ xb).hi.bits,
                     .float (csAdd ⟨hi, lo⟩ xb).lo.bits]) w

theorem csAddValue_proven : CsAddValue := by
  intro rt total x w v1 v2 hi lo xb htotal h1 h2 h3
  subst htotal
  simp only [builtinCsAdd, M.bind_app, getW_app, M.pure_app, h1, h2, h3]

def entries : List Entry := [
  { id := "bltin-cs-add-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["cs_add"]
    statement := "For every runtime, world and values (total, x): when total is a two-element tuple whose entries and x are exact floats hi, lo, x, cs_add returns the tuple (t, lo') with t = hi + x (IEEE 754 round-to-nearest) and lo' = lo + ((hi - t) + x) if |hi| >= |x|, else lo + ((x - t) + hi); any other arguments raise TypeError."
    source := "invariant, Python/bltinmodule.c:2838-2848 (Neumaier compensated summation, :2819-2824)"
    status := .proven, prop := ``CsAddValue, thm := some ``csAddValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "cs_add", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `cs_add(...)` run `csAddModel`; the rest
runs as `TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "cs_add" => some (Scenario.runJson (fun n => if n == "cs_add" then some csAddModel else none) j)
  | _ => none

end PyLean.Bltin.CsAdd