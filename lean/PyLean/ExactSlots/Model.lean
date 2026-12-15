import PyLean.CoreLibs.Operator.ProtoProps
import PyLean.LongObj.Binop
import PyLean.LongObj.Props
import PyLean.BuiltinSeq.ResultSize
import PyLean.BytesObj.Seq.ListModel

/-! CPython 3.15.2. Instantiate the two existing dispatch models with the
slots of exact builtins. The functions return values, never identities. -/
namespace PyLean.ExactSlots
open LongObj CoreLibs.Operator

/-- Objects/longobject.c:6614-6648, long_as_number. The exact int pair
passes CHECK_BINOP (:1843-1847). No reflected slot and no sequence slots. -/
inductive Op where
  | add | sub | mul | div | mod | bit (op : BitOp)

def slot : Op → Long → Long → Py Long
  | .add => longAdd
  | .sub => longSub
  | .mul => longMul false
  | .div => longDiv
  | .mod => longMod
  | .bit op => longBit op

def method (op : Op) (a b : Long) : Py (Ret Long) :=
  match checkBinop (α := Unit) (slot op) (.int a) (.int b) with
  | .ok (some r) => .ok (.val r)
  | .ok none => .ok .notImplemented
  | .error e => .error e

def args (op : Op) : BinArgs Long :=
  ⟨some ⟨0, method op⟩, some ⟨0, method op⟩, true, true, "int", "int"⟩

def noSeq : SeqArgs Long :=
  ⟨none, none, none, none, none, false, false, fun x => some (.ok x.toInt), fun _ => "int"⟩

/-- Modules/_operator.c:68-98,120-124,146-150,266-296. PyNumber_Add and
PyNumber_Multiply have sequence fallbacks, the other BINARY_FUNCs do not
(Objects/abstract.c:940-1019,1137-1192). -/
def dispatch (op : Op) (a b : Long) : Py Long :=
  match op with
  | .add => numberAdd (args .add) noSeq a b
  | .mul => numberMul (args .mul) noSeq a b
  | .sub => binaryOp (args .sub) "-" a b
  | .div => binaryOp (args .div) "//" a b
  | .mod => binaryOp (args .mod) "%" a b
  | .bit k => binaryOp (args (.bit k)) (match k with | .and => "&" | .or => "|" | .xor => "^") a b

def binary (op : Op) (a b : Int) : Py Int :=
  Long.toInt <$> dispatch op (.ofInt a) (.ofInt b)

/-- Calling the int method directly bypasses binary_op1. CHECK_BINOP cannot
decline an exact int pair. Any unexpected refusal is a model failure. -/
def direct (op : Op) (a b : Int) : Py Int :=
  match method op (.ofInt a) (.ofInt b) with
  | .ok (.val v) => .ok v.toInt
  | .ok .notImplemented => .error .modelFuel
  | .error e => .error e

/-- Modules/_operator.c:162-218 and Objects/abstract.c:1371-1394. -/
def unary (op : UnOp) (a : Int) : Py Int :=
  let f : Long → Py Long := match op with
    | .neg => fun x => .ok (longNeg x)
    | .abs => fun x => .ok (longAbs x)
    | .pos => fun x => .ok x
    | .inv => longInvert
  Long.toInt <$> unaryOp (some f) op "int" (.ofInt a)

/-- Modules/_operator.c:51-57,253-257. Exact integers reach nb_bool
(Objects/object.c:2139-2174), including the integer zero. -/
def truth (a : Int) := truthOp (.bool (.ok (longBool (.ofInt a))))
def logicalNot (a : Int) := notOp (.bool (.ok (longBool (.ofInt a))))

/-- Modules/_operator.c:698-702 and Objects/abstract.c:1410-1460. -/
def index (a : Int) : Py Int :=
  match indexC ⟨some a, some (.ok (.exact a)), none, "int", none⟩ with
  | .ok (.exact n) => .ok n
  | .ok _ => .error .modelFuel
  | .error e => .error e

/-- Modules/_operator.c:826-842 and Objects/abstract.c:95-150. The exact
list has sq_length (Objects/listobject.c:671-674) and no hint callback. -/
def hint {α : Type} (xs : List α) : Py Int :=
  lengthHintC {len := .ok (BytesObj.Seq.listLength xs).toNat, hint := none, tn := "list"} (.int 0)

/-- Modules/_operator.c:461-465. The exact str slot is PyUnicode_Concat
(Objects/unicodeobject.c:11359-11405), selected before any fallback. -/
def concat (s t : UnicodeObj.Str) : Py UnicodeObj.Str :=
  let slots : ConcatArgs UnicodeObj.Str := ⟨.ok true, some ResultSize.strConcat, none,
    true, true, fun _ _ => .ok .notImplemented, fun _ _ => .ok .notImplemented⟩
  concatC slots "str" s t
end PyLean.ExactSlots
