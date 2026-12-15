import PyLean.CollectionLengths
import PyLean.DictSet.ExactKeysEntries
open PyLean PyLean.DictSet PyLean.DictSet.ExactKeys

def numbers (s : String) := if s == "." then [] else (s.splitOn ",").map String.toInt!
def key (n : Int) : Key :=
  ⟨0, if n < 0 then .integer n else .text [n.toNat]⟩
def token (k : Key) : Int := match k.value with
  | .integer i => i
  | .text t => t.head!
def proto {σ : Type} : Proto Key σ := protocol 0 0 (fun _ => "")

def pairs (d : PyDict Key Int) := (dictAssoc d).flatMap fun (k, v) => [token k, v]

def tables (xs ys removed : List Int) : Py (PyDict Key Int × PyDict Key Int × SetObj Key) := do
  let d ← dictFromItems proto 0 (xs.zipIdx.map fun (x, i) => (key x, (i : Int)))
  let e ← dictFromItems proto 1 (ys.zipIdx.map fun (x, i) => (key x, -(i : Int) - 1))
  let mut d := d
  for x in removed do
    let (.ok _, next) := dictDelItem proto (key x) d | return ← .error .modelFuel
    d := next
  let s := setProg proto (xs.map (SOp.add ∘ key) ++ removed.map (SOp.discard ∘ key)) {}
  return (← dictCopyImpl proto d 2 true (.dict d), ← CollectionLengths.union proto d e,
    ← (setCopy proto 1 s).1)

def compareTokens (a b : Int) : Py Bool :=
  if (a < 0) = (b < 0) then .ok (decide (a < b)) else .error (.typeError "")

def compareRow (row : String) : Bool := Id.run do
  let [x, y, rm, dc, u, sc, order] := row.splitOn "\t" | return false
  let xs := numbers x
  let .ok (d, r, s) := tables xs (numbers y) (numbers rm) | return false
  let ks := (setKeys s).map token
  let ok := match CollectionLengths.sorted compareTokens xs with
    | .ok vals => order != "error" && vals == numbers order
    | .error (.typeError _) => order == "error"
    | _ => false
  return ok && pairs d == numbers dc && pairs r == numbers u &&
    ks.mergeSort == numbers sc && d.used * 2 == (numbers dc).length &&
    r.used * 2 == (numbers u).length && s.used == (numbers sc).length

def runRows : IO Unit := do
  let some root ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "missing slice"
  let rows ← IO.FS.lines (root ++ "/../../../lengths.tsv")
  let mut count := 0
  for row in rows do
    if !compareRow row then throw <| IO.userError s!"row {count} mismatch"
    count := count + 1
  unless count == 51000 do throw <| IO.userError "incomplete run"
  IO.println s!"{count} rows, 0 mismatches"

#eval runRows
