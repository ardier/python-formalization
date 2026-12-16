import PyLean.TypeObj.Diff

/-!
A `typeobj` difftest scenario (`difftest/typeobj_diff.py`, `TypeObj.runScenario`) in which the top-level
probes of chosen builtin names run a `Bltin` model instead of the interpreter: `min(...)` in a probe runs
`Bltin.builtinMin`, while the classes, instances and every other statement run as `TypeObj` runs them.
A row that models a builtin over `TypeObj` difftests it this way:
`Scenario.runJson (fun n => if n == "callable" then some myModel else none) j`.
-/

namespace PyLean.Bltin.Scenario

open Lean PyLean PyLean.Diff PyLean.TypeObj

/-- The models that replace a builtin name in a top-level probe `name(args, kw)`. -/
abbrev Models := TypeObj.Name → Option (Rt → List Val → Kw → M Val)

/-- One top-level statement: a probe of a call of a name in `ms` runs that model (the name is a
builtin, whose lookup has no effect); any other statement runs as usual. -/
def execTop (ms : Models) (env : Env) (rt : Rt) (fr : Frame) (s : Stmt) : M Frame :=
  match s with
  | .probe tag (.call (.name n) args kw) =>
    match ms n with
    | some f => do
      let out ← tryM (do
          let vs ← evalList env rt fr 100000 args
          let kv ← evalKw env rt fr 100000 kw
          let v ← f rt vs kv
          let w ← getW
          let c := canon w 12 v
          if (c.splitOn canonIntLimit).length > 1 then valueErr intStrLimitMsg
          pure c)
        (errText rt)
      logEvent s!"{tag}={out}"
      pure fr
    | none => Prod.fst <$> execStmt env rt false 100000 fr s
  | s => Prod.fst <$> execStmt env rt false 100000 fr s

def execTops (ms : Models) (env : Env) (rt : Rt) : Frame → List Stmt → M Unit
  | _, [] => pure ()
  | fr, s :: rest => do
    let fr ← execTop ms env rt fr s
    execTops ms env rt fr rest

/-- `TypeObj.runScenario` with `execTops` for the top level. -/
def run (ms : Models) (codes : Array (List Stmt)) (main : List Stmt) : List String :=
  let (w0, bi) := initialState
  let setup : M Unit := do
    let g ← alloc B.dict (.dict [])
    match g with
    | .obj ga =>
      let env : Env := { codes := codes, builtins := bi, globals := ga }
      let rt := rtOf (harnessExec env) harnessFuel
      modW fun w => { w with curModule := some (.str "__main__") }
      installExcFunctions env harnessExcFunctions
      tryM (execTops ms env rt {} main) fun e => do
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

/-- A difftest case `{"codes": ..., "main": ...}`: the trace, as `{"ok": [...]}`. -/
def runJson (ms : Models) (j : Json) : Except String Json := do
  let codes ← (← (← field j "codes").getArr?).mapM fun b => do
    (← b.getArr?).toList.mapM parseStmt
  let main ← (← (← field j "main").getArr?).toList.mapM parseStmt
  return Json.mkObj [("ok", toJson (run ms codes main))]

end PyLean.Bltin.Scenario
