import PyLean.BuiltinSeq
open PyLean PyLean.BuiltinSeq

def nums (s : String) : List Int := if s == "-" then [] else (s.splitOn ",").map String.toInt!
def codes (s : String) := (nums s).map Int.toNat

def compareRow (row : String) : Bool :=
  match row.splitOn "\t" with
  | [n, a, l, nl, sl, rl, s, ns, b, nb, sep, fields, joined] =>
    let xs := nums l
    let parts := if fields == "*" then [] else (fields.splitOn "/").map codes
    builtinAbs n.toInt! == a.toInt! &&
    builtinLen (.list xs) == nl.toInt! && builtinLen (.str (codes s)) == ns.toInt! &&
    builtinLen (.bytes (codes b)) == nb.toInt! &&
    decide (builtinSorted xs = .ok (nums sl)) && decide (collectReverse xs = .ok (nums rl)) &&
    decide (builtinJoin (codes sep) parts = .ok (codes joined))
  | _ => false

def runRows : IO Unit := do
  let some root ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "missing slice"
  let rows ← IO.FS.lines (root ++ "/../../../seq.tsv")
  let mut count := 0
  for row in rows do
    if !compareRow row then throw <| IO.userError s!"row {count} mismatch"
    count := count + 1
  IO.println s!"{count} rows, 0 mismatches"

#eval runRows
