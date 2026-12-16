import PyLean.K2.Model
import PyLean.Bytecode.Builtins

/-! Compare the actual STORE_FAST prefix, including the state at a rejected
last release. Inputs from difftest/k2_diff.py. Incoming objects are opaque
pointers. Never use Python equality as an identity oracle. -/
open PyLean.Bytecode PyLean.K2

def om := Proto.builtinOM #[]

def compareRow (index : Nat) (line : String) : Bool := Id.run do
  let [kind, k, i, number, count, sp, depth, offset, same] := line.splitOn "\t" | return false
  let slot := k.toNat!
  let pc := i.toNat! / 2
  let next := offset.toNat!
  let incoming := Val.ref (index + 1)
  let v := number.toInt!
  let other := if count == "-1" then none else some count.toNat!
  let old := match kind with
    | "empty" => Val.null
    | "del" | "weak" | "list" | "shared" => Val.ref 0
    | _ => Val.int v
  let last := match kind with
    | "weak" => Disposal.weakref
    | "list" => Disposal.element 0 (.element 0 .finalizer)
    | "del" | "shared" => Disposal.finalizer
    | _ => Disposal.unknown
  let e : Env := { P := #[], om, ctx := ⟨evalFrame #[] om 1⟩,
                   opcode := .STORE_FAST, oparg := slot, this := pc }
  let fast := (Array.replicate slot Val.none).push old
  let tail := if sp.toNat! > 1 then incoming :: List.replicate (sp.toNat! - 2) .none else []
  let s : St := { regs := { frame := { fast }, next := pc }, stack := incoming :: tail }
  let r := run { release := { other, last } } e s
  unless r.state.regs.frame.fast[slot]? == some incoming && same == "1" &&
      r.state.stack == tail && 2 * r.state.regs.frame.instrPtr == next do return false
  let start := [Event.publish slot]
  if depth == "-1" then
    let drops := List.replicate (if kind == "list" then 3 else 1) (Event.decrement 0)
    let weak := kind == "weak"
    return r.finish == .outside (if weak then "weakref" else "finalizer") &&
      r.events == start ++ drops ++ [.python (if weak then "weakref" else "__del__")]
  let release := match other with
    | none => []
    | some 0 => [Event.decrement 0, .freeInt]
    | some n => [.decrement n]
  return r.state.stack.length == depth.toNat! && r.finish == .read incoming &&
    r.events == start ++ release ++ [.dispatch (pc + 1), .box next, .vector 4, .load slot]

def runRows : IO Unit := do
  let rows ← IO.FS.lines ".lake/k2.tsv"
  let mut count := 0
  for row in rows do
    unless compareRow count row do
      throw <| IO.userError s!"row {count} mismatch: {row}"
    count := count + 1
  unless count == 51000 do throw <| IO.userError "incomplete run"
  IO.println s!"{count} rows, 0 mismatches"

#eval runRows
