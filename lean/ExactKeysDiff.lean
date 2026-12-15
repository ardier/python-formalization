import PyLean.DictSet.ExactKeysEntries
open PyLean PyLean.DictSet.ExactKeys

def codes (s : String) : List Nat := if s == "-" then [] else (s.splitOn ",").map String.toNat!

def compareRow (row : String) : Bool :=
  match row.splitOn "\t" with
  | [m, n, hm, hn, mn, a, b, ha, hb, ab, ma] =>
    let x : Key := ⟨0, .integer m.toInt!⟩
    let y : Key := ⟨1, .integer n.toInt!⟩
    let s : Key := ⟨2, .text (codes a)⟩
    let t : Key := ⟨3, .text (codes b)⟩
    let p := protocol (σ := Unit) 0 0 (fun _ => "")
    decide (p.hash x = .ok hm.toInt!) && decide (p.hash y = .ok hn.toInt!) &&
    decide (p.hash s = .ok ha.toInt!) && decide (p.hash t = .ok hb.toInt!) &&
    decide ((p.eq x y ()).1 = .ok (mn == "1")) && decide ((p.eq s t ()).1 = .ok (ab == "1")) &&
    decide ((p.eq s x ()).1 = .ok (ma == "1")) && p.strEq s t == (ab == "1") &&
    p.isStr s && !p.isStr x && decide ((p.eq x x ()).1 = .ok true)
  | _ => false

def runRows : IO Unit := do
  let some root ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "missing slice"
  let rows ← IO.FS.lines (root ++ "/../../../keys.tsv")
  let mut count := 0
  for row in rows do
    if !compareRow row then throw <| IO.userError s!"row {count} mismatch"
    count := count + 1
  IO.println s!"{count} rows, 0 mismatches"

#eval runRows
