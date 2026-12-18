import Lean.Data.Json
import PyLean.DiffCore
import PyLean.Bytecode.EnumRows

/-!
Difftest handlers for `difftest/enumobject_rows_diff.py`: the models of
`Objects/enumobject.c` rows in `EnumRows.lean`, driven by the scenario objects
the script builds.
-/

namespace PyLean.Bytecode.EnumDiff

open Lean PyLean PyLean.Diff
open PyLean.Bytecode.EnumRows
open PyLean.Bytecode.IterObj

def parseInt (s : String) : Except String Int :=
  match s.toInt? with
  | some i => pure i
  | none => throw s!"bad int {s}"

def excObj (e : PyExc) : Json :=
  Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def encNewRes : RevNewRes String → Json
  | .made ro => Json.arr #[toJson "made", toJson ro.ty, toJson (toString ro.index),
      toJson (match ro.seq with | some s => s | none => "null")]
  | .other v => Json.arr #[toJson "other", toJson v]

/-- `fn = "enum_check"`: one `check_keyword` test. -/
def runEnumCheck (j : Json) : Except String Json := do
  let name ← getStr j "name"
  let text ← getStr j "kwtext"
  let mode ← getStr j "strmode"
  let strRes : Py String ← match mode with
    | "exact" | "sub" => pure (.ok text)
    | "custom" => pure (.ok (← getStr j "strtext"))
    | "raise" => pure (.error (.named (← getStr j "exc") (← getStr j "msg")))
    | _ => throw s!"bad strmode {mode}"
  match checkKeyword ⟨text, strRes⟩ name with
  | .ok true => pure (Json.mkObj [("ok", toJson "enumerate")])
  | .ok false => throw "checkKeyword false"
  | .error e => pure (excObj e)

/-- `fn = "enum_reduce"`: `enumerate.__reduce__` after `n` steps. -/
def runEnumReduce (j : Json) : Except String Json := do
  let start ← parseInt (← getStr j "start")
  let n ← getNat j "n"
  let e0 := enumNew start
  let en := (List.range n).foldl (fun e _ => (enumNext e).1) e0
  let (ty, (sit, idx)) := enumReduceTuple "enumerate" "it" en
  pure (Json.mkObj [("ok", Json.arr #[toJson (ty == "enumerate"), toJson 2, toJson 2,
    toJson (sit == "it"), toJson (toString idx)])])

/-- `fn = "rev_new"`: `reversed_new_impl` on a scenario sequence. -/
def runRevNew (j : Json) : Except String Json := do
  let kind ← getStr j "kind"
  let n ← getNat j "n"
  let exc ← match j.getObjVal? "exc" with
    | .ok v => v.getStr?
    | .error _ => pure "ValueError"
  let msg ← match j.getObjVal? "msg" with
    | .ok v => v.getStr?
    | .error _ => pure "len"
  let seqtok ← getStr j "seqtok"
  let lookup : String → Unit → Unit × Py (Special String) := fun _ _ =>
    match kind with
    | "custom_ret_int" | "custom_ret_str" | "custom_ret_none" | "custom_raise" =>
      ((), .ok (.obj "m"))
    | "custom_none" => ((), .ok .isNone)
    | "custom_prop_raise" => ((), .error (.named "RuntimeError" "prop"))
    | "list" | "dict" | "range" => ((), .ok (.obj "m"))
    | _ => ((), .ok .absent)
  let call : String → Unit → Unit × Py String := fun _ _ =>
    match kind with
    | "custom_ret_int" => ((), .ok "42")
    | "custom_ret_str" => ((), .ok "abc")
    | "custom_ret_none" => ((), .ok "None")
    | "custom_raise" => ((), .error (.named exc msg))
    | "list" => ((), .ok "type:list_reverseiterator")
    | "dict" => ((), .ok "type:dict_reversekeyiterator")
    | "range" => ((), .ok "type:range_iterator")
    | _ => ((), .ok "unexpected")
  let isSeq : String → Bool := fun _ =>
    match kind with
    | "seq" | "seq_len_bool" | "seq_len_raise" | "seq_len_neg" | "seq_len_str"
    | "seq_len_float" | "seq_len_huge" | "str" | "tuple" | "subclass_reversed" => true
    | _ => false
  let size : String → Unit → Unit × Py Nat := fun _ _ =>
    match kind with
    | "seq" | "subclass_reversed" => ((), .ok n)
    | "str" => ((), .ok 2)
    | "tuple" => ((), .ok 3)
    | "seq_len_bool" => ((), .ok 1)
    | "seq_len_raise" => ((), .error (.named exc msg))
    | "seq_len_neg" => ((), .error (.valueError "__len__() should return >= 0"))
    | "seq_len_str" => ((), .error (.typeError "'str' object cannot be interpreted as an integer"))
    | "seq_len_float" => ((), .error (.typeError "'float' object cannot be interpreted as an integer"))
    | "seq_len_huge" => ((), .error (.overflowError "cannot fit 'int' into an index-sized integer"))
    | _ => ((), .ok 0)
  let tpName : String → String := fun _ =>
    match kind with
    | "seq" | "seq_len_bool" | "seq_len_raise" | "seq_len_neg" | "seq_len_str"
    | "seq_len_float" | "seq_len_huge" | "subclass_reversed" => "S"
    | "notseq" => "NotSeq"
    | "custom_none" => "CustomNone"
    | "instance_attr" => "A"
    | "str" => "str"
    | "tuple" => "tuple"
    | "list" => "list"
    | "dict" => "dict"
    | "range" => "range"
    | "set" => "set"
    | "int" => "int"
    | "none" => "NoneType"
    | _ => "Obj"
  let ty : String := if kind == "subclass_reversed" then "R" else "reversed"
  let E : RevEnv Unit String :=
    { lookupSpecial := lookup, callNoArgs := call, isSequence := isSeq,
      seqSize := fun _ ro s => let (s', r) := size "" s; (s', ro, r),
      getitem := fun _ _ ro s =>
        (s, ro, .error ⟨.indexError "out",
          ["IndexError", "LookupError", "Exception", "BaseException", "object"]⟩),
      tpName := tpName }
  let (_, res) := reversedNew E ty seqtok ()
  pure (encPy encNewRes res)

/-- `fn = "rev_vectorcall"`: argument binding of `reversed(...)`. -/
def runRevVectorcall (j : Json) : Except String Json := do
  let nargs ← getNat j "nargs"
  let n ← getNat j "n"
  let kws : Option (List String) ← match j.getObjVal? "kws" with
    | .ok .null | .error _ => pure none
    | .ok v => do
      let arr ← v.getArr?
      pure (some (← arr.toList.mapM (·.getStr?)))
  let E : RevEnv Unit String :=
    { lookupSpecial := fun _ _ => ((), .ok .absent)
      callNoArgs := fun _ _ => ((), .ok "unexpected")
      isSequence := fun _ => true
      seqSize := fun _ ro _ => ((), ro, .ok n)
      getitem := fun _ _ ro s =>
        (s, ro, .error ⟨.indexError "out",
          ["IndexError", "LookupError", "Exception", "BaseException", "object"]⟩)
      tpName := fun _ => "S" }
  let args := List.replicate nargs "seq"
  let (_, res) := reversedVectorcall E "reversed" args kws ()
  pure (encPy encNewRes res)

/-- An outcome of a `__getitem__` step from the `rev_next` script: a value, or an
exception with its class MRO. -/
def scriptOutcome (v : Json) : Except String (Unit × RevGet String) := do
  match v.getInt? with
  | .ok i => pure ((), .ok (toString i))
  | .error _ => do
    let cls ← getStr v "exc"
    let msg ← getStr v "msg"
    let mro ← match v.getObjVal? "mro" with
      | .ok (.arr a) => a.toList.mapM (·.getStr?)
      | _ => pure ["Exception", "BaseException", "object"]
    pure ((), .error ⟨.named cls msg, mro⟩)

def encPyArr (r : Py (Option String)) : Json :=
  match r with
  | .ok (some v) => Json.arr #[toJson "ok", toJson v]
  | .ok none => Json.arr #[toJson "stop"]
  | .error e => Json.arr #[toJson "exc", toJson e.className, toJson e.message]

/-- `fn = "rev_next"`: a script of `next`/`hint`/`reduce` on `reversed(seq)`. -/
def runRevNext (j : Json) : Except String Json := do
  let n ← getNat j "n"
  let script ← (← field j "script").getArr?
  let outcomes ← script.toList.mapM scriptOutcome
  let ops ← (← field j "ops").getArr?
  let idxMro := ["IndexError", "LookupError", "Exception", "BaseException", "object"]
  let getitem : String → Int → RevObj String → Unit → Unit × RevObj String × RevGet String :=
    fun _ i ro s =>
    if i < 0 then (s, ro, .error ⟨.indexError "out", idxMro⟩) else
    match outcomes[i.toNat]? with
    | none => (s, ro, .error ⟨.indexError "out", idxMro⟩)
    | some (s', .ok v) => (s', ro, .ok v)
    | some (s', .error e) => (s', ro, .error e)
  let E : RevEnv Unit String :=
    { lookupSpecial := fun _ _ => ((), .ok .absent)
      callNoArgs := fun _ _ => ((), .ok "unexpected")
      isSequence := fun _ => true
      seqSize := fun _ ro _ => ((), ro, .ok n)
      getitem := getitem
      tpName := fun _ => "S" }
  let mut ro : RevObj String := { ty := "reversed", index := (n : Int) - 1, seq := some "seq" }
  let mut out : Array Json := #[]
  for op in ops do
    let opn ← op.getStr?
    match opn with
    | "next" =>
      let (_, ro', r) := reversedNext E ro ()
      ro := ro'
      out := out.push (encPyArr r)
    | "hint" =>
      let (_, r) := reversedLen E ro ()
      out := out.push (match r with
        | .ok v => Json.arr #[toJson "hint", toJson v]
        | .error e => Json.arr #[toJson "exc", toJson e.className, toJson e.message])
    | _ =>
      out := out.push (match reversedReduce ro with
        | .ok (.live _ _ idx) => Json.arr #[toJson "live", toJson idx]
        | .ok (.done _) => Json.arr #[toJson "done"]
        | .error e => Json.arr #[toJson "exc", toJson e.className, toJson e.message])
  pure (Json.mkObj [("ok", Json.arr out)])

/-- The `__len__` outcome of a scenario sequence in `rev_len`/`rev_setstate`. -/
def lenOutcome (mode : String) (k : Int) (exc msg : String) : Py Nat :=
  match mode with
  | "ok" => if 0 ≤ k then .ok k.toNat else .error (.valueError "__len__() should return >= 0")
  | "bool" => .ok 1
  | "raise" => .error (.named exc msg)
  | "neg" => .error (.valueError "__len__() should return >= 0")
  | "str" => .error (.typeError "'str' object cannot be interpreted as an integer")
  | "float" => .error (.typeError "'float' object cannot be interpreted as an integer")
  | "huge" => .error (.overflowError "cannot fit 'int' into an index-sized integer")
  | _ => .ok 0

def runRevLen (j : Json) : Except String Json := do
  let mode ← getStr j "mode"
  let k ← match j.getObjVal? "k" with
    | .ok v => v.getInt?
    | .error _ => pure 0
  let exc ← match j.getObjVal? "exc" with
    | .ok v => v.getStr?
    | .error _ => pure "ValueError"
  let msg ← match j.getObjVal? "msg" with
    | .ok v => v.getStr?
    | .error _ => pure "len"
  let rokind ← getStr j "rokind"
  let n ← getNat j "n"
  let idx ← match j.getObjVal? "idx" with
    | .ok v => v.getInt?
    | .error _ => pure 0
  let E : RevEnv Nat String :=
    { lookupSpecial := fun _ _ => (0, .ok .absent)
      callNoArgs := fun _ _ => (0, .ok "unexpected")
      isSequence := fun _ => true
      seqSize := fun _ ro calls => (calls + 1, ro, lenOutcome mode k exc msg)
      getitem := fun _ _ ro s =>
        (s, ro, .error ⟨.indexError "out",
          ["IndexError", "LookupError", "Exception", "BaseException", "object"]⟩)
      tpName := fun _ => "S" }
  let ro : RevObj String :=
    match rokind with
    | "empty_seq" => { ty := "reversed", index := -1, seq := some "seq" }
    | "exhausted" => { ty := "reversed", index := -1, seq := none }
    | _ => { ty := "reversed", index := idx, seq := some "seq" }
  let (calls, r) := reversedLen E ro 0
  let inner := match r with
    | .ok v => Json.mkObj [("ok", toJson v)]
    | .error e => excObj e
  pure (Json.mkObj [("ok", Json.arr #[inner, toJson calls])])

def runRevReduce (j : Json) : Except String Json := do
  let kind ← getStr j "kind"
  let n ← getNat j "n"
  let idxOpt ← getOptInt j "idx"
  let ty := if kind == "subclass" then "R" else "reversed"
  let idx : Int := if kind == "empty" || kind == "exhausted" then -1
    else match idxOpt with | some i => i | none => (n : Int) - 1
  let seq : Option String := if kind == "exhausted" then none else some "seq"
  let ro : RevObj String := { ty := ty, index := idx, seq := seq }
  match reversedReduce ro with
  | .ok (.live t sq i) => pure (Json.mkObj [("ok", Json.arr #[toJson "live", toJson t, toJson 3,
      toJson 1, toJson true, toJson i])])
  | .ok (.done t) => pure (Json.mkObj [("ok", Json.arr #[toJson "done", toJson t, toJson 2,
      toJson 1, toJson true])])
  | .error e => pure (excObj e)

def runRevSetstate (j : Json) : Except String Json := do
  let argkind ← getStr j "argkind"
  let arg ← parseInt (← getStr j "arg")
  let rokind ← getStr j "rokind"
  let n ← getNat j "n"
  let lenmode ← getStr j "lenmode"
  let k ← match j.getObjVal? "k" with
    | .ok v => v.getInt?
    | .error _ => pure 0
  let exc ← match j.getObjVal? "exc" with
    | .ok v => v.getStr?
    | .error _ => pure "ValueError"
  let msg ← match j.getObjVal? "msg" with
    | .ok v => v.getStr?
    | .error _ => pure "len"
  let E : RevEnv Nat String :=
    { lookupSpecial := fun _ _ => (0, .ok .absent)
      callNoArgs := fun _ _ => (0, .ok "unexpected")
      isSequence := fun _ => true
      seqSize := fun _ ro calls => (calls + 1, ro, lenOutcome lenmode k exc msg)
      getitem := fun _ _ ro s =>
        (s, ro, .error ⟨.indexError "out",
          ["IndexError", "LookupError", "Exception", "BaseException", "object"]⟩)
      tpName := fun _ => "S" }
  let ro : RevObj String :=
    match rokind with
    | "empty" => { ty := "reversed", index := -1, seq := some "seq" }
    | "exhausted" => { ty := "reversed", index := -1, seq := none }
    | _ => { ty := "reversed", index := (n : Int) - 1, seq := some "seq" }
  let sarg : RevStateArg :=
    match argkind with
    | "int" | "bool" | "intsub" => .long (if argkind == "bool" then (if arg == 0 then 0 else 1) else arg)
    | _ => .other
  let (calls, r) := reversedSetstate E ro sarg 0
  let ro' := match r with | .ok x => x | .error _ => ro
  let outcome := match r with
    | .ok _ => Json.mkObj [("ok", Json.null)]
    | .error e => excObj e
  let state := if ro'.index == -1 then Json.arr #[toJson "done"]
    else Json.arr #[toJson "live", toJson ro'.index]
  pure (Json.mkObj [("ok", Json.arr #[outcome, toJson calls, toJson 0, state])])

def run? (fn : String) (j : Json) : Except String Json :=
  match fn with
  | "enum_check" => runEnumCheck j
  | "enum_reduce" => runEnumReduce j
  | "rev_new" => runRevNew j
  | "rev_vectorcall" => runRevVectorcall j
  | "rev_next" => runRevNext j
  | "rev_len" => runRevLen j
  | "rev_reduce" => runRevReduce j
  | "rev_setstate" => runRevSetstate j
  | _ => throw s!"unknown fn {fn}"

end PyLean.Bytecode.EnumDiff
