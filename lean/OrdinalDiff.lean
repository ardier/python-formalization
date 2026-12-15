import PyLean.Ordinal
open PyLean PyLean.Ordinal

def result (v : Py Int) : String :=
  match v with
  | .ok n => toString n
  | .error (.typeError s) => "TypeError:" ++ s
  | .error (.valueError s) => "ValueError:" ++ s
  | .error _ => "unexpected exception"

def compareRow (row : String) : Bool :=
  match row.splitOn "\t" with
  | [arg, character, text, unicode, bytes, array, other] =>
    let index : Py Int := if arg == "err" then .error (.valueError "index failed") else .ok arg.toInt!
    let codes := if text == "-" then [] else (text.splitOn ",").map String.toNat!
    let raw := codes.map UInt8.ofNat
    let actual := match builtinChr index with
      | .ok [c] => toString c
      | .ok _ => "wrong length"
      | .error e => result (.error e)
    actual == character && result (builtinOrd (.str codes)) == unicode &&
    result (builtinOrd (.bytes raw)) == bytes && result (builtinOrd (.bytearray raw)) == array &&
    result (builtinOrd (.other "int")) == other
  | _ => false

def runRows : IO Unit := do
  let some root ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "missing slice"
  let rows ← IO.FS.lines (root ++ "/../../../ordinal.tsv")
  let mut count := 0
  for row in rows do
    if !compareRow row then throw <| IO.userError s!"row {count} mismatch"
    count := count + 1
  unless count == 51000 do throw <| IO.userError "incomplete run"
  IO.println s!"{count} rows, 0 mismatches"

#eval runRows
