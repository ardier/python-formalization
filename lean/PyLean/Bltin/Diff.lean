import PyLean.DiffCore
import PyLean.Bltin.Ord
import PyLean.Bltin.MinMax
import PyLean.TypeObj.Diff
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

open TypeObj in
/-- One top-level statement: a probe of `min(...)` or `max(...)` runs the `Bltin` model (the
callee name is a builtin, whose lookup has no effect); any other statement runs as usual. -/
def execTop (env : Env) (rt : Rt) (fr : Frame) (s : Stmt) : M Frame :=
  match s with
  | .probe tag (.call (.name n) args kw) =>
    if n == "min" || n == "max" then do
      let out ← tryM (do
          let vs ← evalList env rt fr 100000 args
          let kv ← evalKw env rt fr 100000 kw
          let v ← (if n == "min" then builtinMin else builtinMax) rt vs kv
          let w ← getW
          let c := canon w 12 v
          if (c.splitOn canonIntLimit).length > 1 then valueErr intStrLimitMsg
          pure c)
        (errText rt)
      logEvent s!"{tag}={out}"
      pure fr
    else Prod.fst <$> execStmt env rt false 100000 fr s
  | s => Prod.fst <$> execStmt env rt false 100000 fr s

open TypeObj in
def execTops (env : Env) (rt : Rt) : Frame → List Stmt → M Unit
  | _, [] => pure ()
  | fr, s :: rest => do
    let fr ← execTop env rt fr s
    execTops env rt fr rest

open TypeObj in
/-- `TypeObj.runScenario` with `execTops` for the top level. -/
def runMinMaxScenario (codes : Array (List Stmt)) (main : List Stmt) : List String :=
  let (w0, bi) := initialState
  let setup : M Unit := do
    let g ← alloc B.dict (.dict [])
    match g with
    | .obj ga =>
      let env : Env := { codes := codes, builtins := bi, globals := ga }
      let rt := rtOf (harnessExec env) harnessFuel
      modW fun w => { w with curModule := some (.str "__main__") }
      installExcFunctions env harnessExcFunctions
      tryM (execTops env rt {} main) fun e => do
        match e with
        | .exc _ _ (some v) =>
          let nm ← pyFormat rt (← rt.getAttr (.obj (typeOf (← getW) v)) "__name__") none
          let s ← pyFormat rt v none
          let w ← getW
          logEvent s!"UNCAUGHT {(strOf w nm).getD ""}: {(strOf w s).getD ""}"
        | e => raise e
    | _ => pure ()
  match setup w0 with
  | .ok _ w => w.trace.reverse
  | .err e w =>
    let tail := match e with
      | .fuel => "MODEL-FUEL"
      | .gap site => s!"MODEL-GAP@{site}"
      | .exc c m _ => s!"UNCAUGHT {tpName w c}: {m}"
    (tail :: w.trace).reverse

def run (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "ord" => some do return encPy (fun v => toJson v.toInt) (builtinOrd (← getOrdArg j))
  | "chr" => some do return encPy (fun s => toJson s) (builtinChr (← getIndexArg j))
  | "minmax" => some do
    let codes ← (← (← field j "codes").getArr?).mapM fun b => do
      (← b.getArr?).toList.mapM TypeObj.parseStmt
    let main ← (← (← field j "main").getArr?).toList.mapM TypeObj.parseStmt
    return Json.mkObj [("ok", toJson (runMinMaxScenario codes main))]
  | _ => Rows.handler fn j

def handler : Handler := run

end PyLean.Bltin
