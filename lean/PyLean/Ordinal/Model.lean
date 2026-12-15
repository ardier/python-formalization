import PyLean.LongObj.EntriesConv
import PyLean.UnicodeObj.ObjectIterProps

/-! Character builtins on LP64, CPython 3.15.2. The index protocol and the
stored contents of str, bytes and bytearray are separate inputs. No buffer
protocol, overridden __len__ or __getitem__ participates in ord. -/
namespace PyLean.Ordinal
open UnicodeObj LongObj

/-- PyUnicode_FromOrdinal, Objects/unicodeobject.c:3436-3445. Value projection
of unicode_char (:1834-1855), including the singleton cache below 256. -/
def fromOrdinal (i : Int) : Py Str :=
  if i < 0 ∨ i > (maxUnicode : Int) then .error (.valueError "chr() arg not in range(0x110000)")
  else Prod.fst <$> unicodeCharChecked i.toNat

/-- builtin_chr, Python/bltinmodule.c:790-811. For PyLong_Check inputs the
argument is the stored integer. Otherwise it is the fallible _PyNumber_Index
result, Objects/longobject.c:608-615. Preserve its exception. -/
def builtinChr (index : Py Int) : Py Str := do
  let i ← index
  let (v, overflow) := asLongAndOverflow (.ofInt i)
  let lo : Int := -(2^31)
  let hi : Int := 2^31 - 1
  let arg := if overflow ≠ 0 then (if overflow < 0 then lo else hi)
             else if v < lo then lo else if v > hi then hi else v
  fromOrdinal arg

/-- For non-string inputs the caller supplies the displayed tp_name field
after PyErr_Format's %.200s conversion. -/
inductive Input where
  | bytes (b : List UInt8)
  | str (s : Str)
  | bytearray (b : List UInt8)
  | other (name : String)

def badLength (n : Nat) : PyExc :=
  .typeError s!"ord() expected a character, but string of length {n} found"

/-- Python/bltinmodule.c:2237-2259, after the three storage checks. -/
def readOne {α : Type} (xs : List α) (read : α → Nat) : Py Int :=
  if h : xs.length = 1 then
    .ok (fromCInt (read (xs.get ⟨0, by omega⟩))).toInt
  else .error (badLength xs.length)

/-- builtin_ord, Python/bltinmodule.c:2233-2271. Byte storage is unsigned.
A Unicode element is the entire code point even if it is a surrogate. -/
def builtinOrd : Input → Py Int
  | .bytes b => readOne b UInt8.toNat
  | .str s => readOne s id
  | .bytearray b => readOne b UInt8.toNat
  | .other name => .error (.typeError s!"ord() expected string of length 1, but {name} found")
end PyLean.Ordinal
