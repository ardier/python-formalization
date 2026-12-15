import PyLean.TypedSort
open PyLean PyLean.TypedSort

def texts (s : String) : List UnicodeObj.Str :=
  if s == "." then [] else (s.splitOn ";").map fun t =>
    if t == "-" then [] else (t.splitOn ",").map String.toNat!

def numbers (s : String) := if s == "." then [] else (s.splitOn ",").map String.toInt!

def succeeds {α : Type} [BEq α] (got : Py α) (want : α) : Bool :=
  match got with
  | .ok v => v == want
  | _ => false

def checkSort {α : Type} [BEq α] (sort : List α → List α) (v : List α → Py (List α))
    (xs want : List α) (hint : Int) (rev : List α) : Bool :=
  match reverseStream xs with
  | .ok s => s == (hint, rev) && succeeds (materialize s) rev &&
    succeeds (sortedStream sort s) want && succeeds (v xs) want
  | _ => false

def checkRepeat (x : List Nat) (n : Int) (hint result : String) : Bool :=
  match repeatStream x n with
  | .ok s => toString s.1 == hint && s.2 == texts result && succeeds (materialize s) s.2
  | .error (.overflowError e) => hint == "overflow" && e == result
  | _ => false

def compareRow (row : String) : Bool :=
  match row.splitOn "\t" with
  | [xs, a, ys, b, hr, hs, r, s, p, n, h, v] =>
    checkSort textSort sortedText (texts xs) (texts a) hr.toInt! (texts r) &&
    checkSort intSort BuiltinSeq.builtinSorted (numbers ys) (numbers b) hs.toInt! (numbers s) &&
    checkRepeat (texts p).head! n.toInt! h v
  | _ => false

def runRows : IO Unit := do
  let some root ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "missing slice"
  let rows ← IO.FS.lines (root ++ "/../../../typed-sort.tsv")
  let mut count := 0
  for row in rows do
    if !compareRow row then throw <| IO.userError s!"row {count} mismatch"
    count := count + 1
  unless count == 51000 do throw <| IO.userError "incomplete run"
  IO.println s!"{count} rows, 0 mismatches"

#eval runRows
