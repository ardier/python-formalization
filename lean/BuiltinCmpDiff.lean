import PyLean.BuiltinCmp
open PyLean PyLean.BuiltinCmp

def nums (s : String) : List Int := if s == "-" then [] else (s.splitOn ",").map String.toInt!
def codes (s : String) := (nums s).map Int.toNat
def result (s : String) : Py Int :=
  match s.toInt? with
  | none => .error (.valueError s)
  | some i => .ok i

def compareRow (row : String) : Bool :=
  match row.splitOn "\t" with
  | [x, y, hi, l, small, big, mem, s, t, found, fields, present] =>
    let xs := nums l
    let parts := if fields == "*" then [] else (fields.splitOn "/").map codes
    maximum x.toInt! y.toInt! [] == hi.toInt! &&
    decide (extreme false xs = result small) && decide (extreme true xs = result big) &&
    decide (member xs x.toInt! = .ok (mem == "1")) &&
    contains (codes s) (codes t) == (found == "1") &&
    decide (member parts (codes t) = .ok (present == "1"))
  | _ => false

def runRows : IO Unit := do
  let some root ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "missing slice"
  let rows ← IO.FS.lines (root ++ "/../../../cmp.tsv")
  let mut count := 0
  for row in rows do
    if !compareRow row then throw <| IO.userError s!"row {count} mismatch"
    count := count + 1
  unless count == 51000 do throw <| IO.userError "incomplete run"
  IO.println s!"{count} rows, 0 mismatches"

#eval runRows
