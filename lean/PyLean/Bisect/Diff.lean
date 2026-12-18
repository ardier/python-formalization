import PyLean.DiffCore
import PyLean.Bisect.Model
import PyLean.Bisect.Scenario

/-!
Differential-testing handler for `bisect` cases (`"mod": "bisect"`):
a `typeobj` scenario whose top-level probes of `bisect_right`, `bisect_left`,
`insort_right` and `insort_left` run the `Bisect` models; all other statements run as
`TypeObj.runScenario` runs them. The probe arguments use the public signature
`(a, x, lo=0, hi=None, *, key=None)`; `lo`, `hi`, `key` are unpacked here (the
`_PyArg_UnpackKeywords` errors are not modelled, and the generator only emits valid
calls).
-/

namespace PyLean.Bisect

open Lean PyLean PyLean.Diff PyLean.TypeObj

def findKw (kv : Kw) (n : String) : Option Val :=
  (kv.find? (·.1 == n)).map (·.2)

/-- Unpack `(a, x, lo?, hi?, key?)` from positional `vs` and keyword `kv` for the public
`_bisect` signature `(a, x, lo=0, hi=None, *, key=None)`. -/
def unpackCall (vs : List Val) (kv : Kw) :
    Except String (Val × Val × Option Val × Option Val × Option Val) := do
  let a ← match vs[0]? with
    | some v => pure v
    | none => match findKw kv "a" with
      | some v => pure v
      | none => throw "missing a"
  let x ← match vs[1]? with
    | some v => pure v
    | none => match findKw kv "x" with
      | some v => pure v
      | none => throw "missing x"
  let lo := match vs[2]? with
    | some v => some v
    | none => findKw kv "lo"
  let hi := match vs[3]? with
    | some v => some v
    | none => findKw kv "hi"
  let key := findKw kv "key"
  return (a, x, lo, hi, key)

def publicModel (kind : String) : Option (Rt → List Val → Kw → M Val) :=
  match kind with
  | "bisect_right" => some fun rt vs kv => do
      let (a, x, lo, hi, key) ← match unpackCall vs kv with
        | .ok p => pure p
        | .error e => typeErr e
      let v ← bisectRightPublic rt (fun _ => pure ()) a x lo hi key
      pure (.int v)
  | "bisect_left" => some fun rt vs kv => do
      let (a, x, lo, hi, key) ← match unpackCall vs kv with
        | .ok p => pure p
        | .error e => typeErr e
      let v ← bisectLeftPublic rt (fun _ => pure ()) a x lo hi key
      pure (.int v)
  | "insort_right" => some fun rt vs kv => do
      let (a, x, lo, hi, key) ← match unpackCall vs kv with
        | .ok p => pure p
        | .error e => typeErr e
      insortRightPublic rt (fun _ => pure ()) a x lo hi key
  | "insort_left" => some fun rt vs kv => do
      let (a, x, lo, hi, key) ← match unpackCall vs kv with
        | .ok p => pure p
        | .error e => typeErr e
      insortLeftPublic rt (fun _ => pure ()) a x lo hi key
  | _ => none

def models : Scenario.Models := publicModel

def run (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "scenario" => some (Scenario.runJson models j)
  | _ => none

def handler : Handler := run

end PyLean.Bisect
