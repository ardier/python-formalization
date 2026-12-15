import PyLean.DictSet.Refine
import PyLean.LongObj.Conv
import PyLean.UnicodeObj.Basic

/-! Exact builtin str and int keys on CPython 3.15.2, LP64 little endian,
SipHash13 with the default short-string cutoff of zero. No subclass slots.
The tag distinguishes separate immutable objects with equal contents.
Hash caching has no observable effect on these pure slots. -/
namespace PyLean.DictSet.ExactKeys
open PyLean PyLean.DictSet

inductive Value where
  | integer (i : Int)
  | text (s : List Nat)
  deriving DecidableEq

structure Key where
  tag : Nat
  value : Value
  deriving DecidableEq

private structure State where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

/-- ROTATE and SINGLE_ROUND, Python/pyhash.c:349-363. -/
private def rot (x n : UInt64) := (x <<< n) ||| (x >>> (64 - n))

private def round (v : State) : State :=
  let a := v.a + v.b
  let c := v.c + v.d
  let b := rot v.b 13 ^^^ a
  let d := rot v.d 16 ^^^ c
  let a := rot a 32 + d
  let c := c + b
  ⟨a, rot b 17 ^^^ c, rot c 32, rot d 21 ^^^ a⟩

private def absorb (v : State) (m : UInt64) : State :=
  let w := round {v with d := v.d ^^^ m}
  {w with a := w.a ^^^ m}

/-- siphash13, Python/pyhash.c:371-416. Pack little-endian lanes and
include the residual bytes beside the low byte of the length. -/
private def siphash13 (k0 k1 : UInt64) (bytes : List Nat) : UInt64 := Id.run do
  let mut v : State := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
                        k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let mut shift : UInt64 := 0
  let mut lane : UInt64 := 0
  for x in bytes do
    lane := lane ||| (x.toUInt64 <<< shift)
    shift := shift + 8
    if shift == 64 then
      v := absorb v lane
      lane := 0
      shift := 0
  v := absorb v (lane ||| (bytes.length.toUInt64 <<< 56))
  v := round (round (round {v with c := v.c ^^^ 255}))
  return v.a ^^^ v.b ^^^ v.c ^^^ v.d

/-- Py_HashBuffer, Python/pyhash.c:149-197. -/
def bufferHash (k0 k1 : UInt64) (bytes : List Nat) : Int :=
  if bytes.isEmpty then 0 else
    let h := toI64 (siphash13 k0 k1 bytes).toNat
    if h = -1 then -2 else h

/-- unicode_hash, Objects/unicodeobject.c:11730-11746. The canonical
storage width is a property of the whole string. -/
def unicodeHash (k0 k1 : UInt64) (s : List Nat) : Int :=
  let width := (UnicodeObj.canonicalKind s).width
  bufferHash k0 k1 (s.flatMap fun x => (List.range width).map fun i => (x >>> (8 * i)) % 256)

/-- PyObject_Hash for ready exact slots (Objects/object.c:1159-1164).
The integer slot is long_hash (Objects/longobject.c:3674-3743). -/
def hashValue (k0 k1 : UInt64) : Value → Int
  | .integer i => LongObj.longHash (LongObj.Long.ofInt i)
  | .text s => unicodeHash k0 k1 s

def isText (x : Key) : Bool := match x.value with
  | .integer _ => false
  | .text _ => true

/-- PyObject_RichCompareBool (Objects/object.c:1122-1148). For EQ the
identity shortcut precedes long_richcompare (longobject.c:3626-3644) and
PyUnicode_RichCompare (unicodeobject.c:11263-11302). Unlike-type calls
decline both ways. Equal exact strings have the same canonical width. -/
def keyEq (x y : Key) : Bool :=
  if x = y then true else
    match x.value, y.value with
    | .integer a, .integer b => decide (a = b)
    | .text a, .text b => decide (a = b)
    | _, _ => false

/-- Formatting is a parameter. No claim is made for diagnostics or conversion limits. -/
def protocol {σ : Type} (k0 k1 : UInt64) (render : Value → String) : Proto Key σ where
  hash x := .ok (hashValue k0 k1 x.value)
  isStr := isText
  isStrLike := isText
  strEq x y := decide (x.value = y.value)
  reprStr x := render x.value
  repr x := .ok (render x.value)
  typeName x := if isText x then "str" else "int"
  eq x y := pure (keyEq x y)
end PyLean.DictSet.ExactKeys
