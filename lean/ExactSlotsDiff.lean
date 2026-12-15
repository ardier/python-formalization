import PyLean.ExactSlots
open PyLean PyLean.ExactSlots

def codes (s : String) : List Nat := if s == "-" then [] else (s.splitOn ",").map String.toNat!
def result (s : String) : Py Int :=
  if s == "zero" then .error (.zeroDivisionError "division by zero") else .ok s.toInt!

def compareRow (row : String) : Bool :=
  match row.splitOn "\t" with
  | [x, y, add, sub, mul, div, mod, band, bor, xor, neg, mag, inv, ok, no, idx, s, t, st, len] =>
    let a := x.toInt!
    let b := y.toInt!
    let check := fun op want => decide (binary op a b = result want)
    check .add add && check .sub sub && check .mul mul && check .div div && check .mod mod &&
    decide (direct .div a b = result div) && decide (direct .mod a b = result mod) &&
    check (.bit .and) band && check (.bit .or) bor && check (.bit .xor) xor &&
    decide (unary .neg a = result neg) && decide (unary .abs a = result mag) &&
    decide (unary .inv a = result inv) && decide (truth a = .ok (ok == "1")) &&
    decide (logicalNot a = .ok (no == "1")) && decide (index a = result idx) &&
    decide (concat (codes s) (codes t) = .ok (codes st)) && decide (hint (codes s) = result len)
  | _ => false

def runRows : IO Unit := do
  let some root ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "missing slice"
  let rows ← IO.FS.lines (root ++ "/../../../slots.tsv")
  let mut count := 0
  for row in rows do
    if !compareRow row then throw <| IO.userError s!"row {count} mismatch"
    count := count + 1
  unless count == 51000 do throw <| IO.userError "incomplete run"
  IO.println s!"{count} rows, 0 mismatches"

#eval runRows
