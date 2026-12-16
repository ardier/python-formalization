import PyLean.DiffCore
import PyLean.Bltin.Ord
import PyLean.Bltin.MinMax
import PyLean.Bltin.Scenario
import PyLean.Bltin.Rows

/-!
Differential-testing handler for `bltin` cases (`"mod": "bltin"`), Python/bltinmodule.c.

* `ord`: `"kind"` is `"str"`, `"bytes"`, `"bytearray"` (with `"codes"`, the code points or byte
  values) or `"other"` (with `"tp"`, the type's `tp_name`). The result is an int.
* `minmax`: a `typeobj` scenario (`difftest/typeobj_diff.py`) whose top-level probes of
  `min(...)` and `max(...)` run `Bltin.builtinMin` and `Bltin.builtinMax`; the rest of the
  scenario runs as `TypeObj.runScenario` runs it. The result is the trace.
* `chr`: `"int"` is the value of an `int` argument, or `"index"` is the outcome of
  `_PyNumber_Index` on another argument (`{"ok": n}` or `{"exc", "msg"}`). The result is the
  list of code points of the string.
-/

namespace PyLean.Bltin

open Lean PyLean PyLean.Diff

def getCodes (j : Json) : Except String (List Nat) := do
  (← (← field j "codes").getArr?).toList.mapM (·.getNat?)

/-- The exception a case states for `_PyNumber_Index`. Only the classes it can raise. -/
def excOf (cls msg : String) : PyExc :=
  match cls with
  | "TypeError" => .typeError msg
  | "ValueError" => .valueError msg
  | "OverflowError" => .overflowError msg
  | c => .named c msg

def getIndexArg (j : Json) : Except String IndexArg :=
  match j.getObjVal? "int" with
  | .ok v => do return .int (LongObj.Long.ofInt (← v.getInt?))
  | .error _ => do
    let r ← field j "index"
    match r.getObjVal? "ok" with
    | .ok v => return .other (.ok (LongObj.Long.ofInt (← v.getInt?)))
    | .error _ => return .other (.error (excOf (← getStr r "exc") (← getStr r "msg")))

def getOrdArg (j : Json) : Except String OrdArg := do
  match ← getStr j "kind" with
  | "str" => return .str (← getCodes j)
  | "bytes" => return .bytes ((← getCodes j).map UInt8.ofNat)
  | "bytearray" => return .bytearray ((← getCodes j).map UInt8.ofNat)
  | "other" => return .other (← getStr j "tp")
  | k => throw s!"bad kind {k}"

def run (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "ord" => some do return encPy (fun v => toJson v.toInt) (builtinOrd (← getOrdArg j))
  | "chr" => some do return encPy (fun s => toJson s) (builtinChr (← getIndexArg j))
  | "minmax" => some (Scenario.runJson (fun n =>
      if n == "min" then some builtinMin else if n == "max" then some builtinMax else none) j)
  | _ => Rows.handler fn j

def handler : Handler := run

end PyLean.Bltin
