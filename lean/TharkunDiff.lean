import PyLean.Tharkun.Diff

/- A slice-local DiffMain so that this module needs neither PyLean.All nor
   edits to the shared handler list. -/
open Lean PyLean.Diff

def runCase (j : Json) : Except String Json := do
  unless (← getStr j "mod") == "tharkun" do throw "unknown module"
  let fn ← getStr j "fn"
  let some r := PyLean.Tharkun.handler fn j | throw s!"unknown fn {fn}"
  r

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let output := match Json.parse line.trimAscii.toString >>= runCase with
      | .ok value => value
      | .error e => Json.mkObj [("harness_error", toJson e)]
    IO.println output.compress
