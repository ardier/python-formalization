import PyLean.LongObj.EntriesConv
import PyLean.UnicodeObj.ObjectIterProps
import PyLean.TypeObj.Attr

/-!
`ord` and `chr`, Python/bltinmodule.c of CPython 3.15.2 (LP64: `long` is 64 bits, `int` 32).

Both read the C storage of their argument: `ord` the characters or bytes of an instance of
`str`, `bytes` or `bytearray` (a subclass included, whose `__len__` and `__getitem__` are
never called), `chr` the digits of an `int` (a subclass included, `bool` too). Any other
argument of `chr` goes through `_PyNumber_Index` (Objects/abstract.c:1410-1449), which may run
`__index__`, raise, or warn; its outcome is an input here.
-/

namespace PyLean.Bltin

open PyLean UnicodeObj LongObj

/-! ## `ord` -/

/-- The argument of `ord`, as `builtin_ord` classifies it: `PyBytes_Check` (:2239),
`PyUnicode_Check` (:2246), `PyByteArray_Check` (:2253), each true for a subclass too, and
these three are exclusive (their layouts conflict). `other` carries `Py_TYPE(c)->tp_name`. -/
inductive OrdArg where
  | bytes (b : List UInt8)
  | str (s : Str)
  | bytearray (b : List UInt8)
  | other (tpName : String)

/-- The `TypeError` after the three checks, Python/bltinmodule.c:2268-2271 (`%zd`). -/
def ordBadLength (size : Nat) : PyExc :=
  .typeError s!"ord() expected a character, but string of length {size} found"

/-- `builtin_ord`, Python/bltinmodule.c:2233-2273. A failed `size == 1` test falls through
to :2268. The result is `PyLong_FromLong` (Objects/longobject.c:405-409, `PYLONG_FROM_INT`
at :370-401), modelled by `fromCInt`. -/
def builtinOrd : OrdArg → Py Long
  | .bytes b =>                                     -- PyBytes_Check(c), :2239
    if h : b.length = 1 then                        -- size = PyBytes_GET_SIZE(c); size == 1, :2240-2241
      .ok (fromCInt (b[0]'(by omega)).toNat)        -- (unsigned char)*PyBytes_AS_STRING(c), :2242-2243
    else .error (ordBadLength b.length)             -- :2268-2271
  | .str s =>                                       -- PyUnicode_Check(c), :2246
    if h : s.length = 1 then                        -- PyUnicode_GET_LENGTH(c), :2247-2248
      .ok (fromCInt (s[0]'(by omega)))              -- PyUnicode_READ_CHAR(c, 0), :2249-2250
    else .error (ordBadLength s.length)
  | .bytearray b =>                                 -- PyByteArray_Check(c), :2253
    if h : b.length = 1 then                        -- PyByteArray_GET_SIZE(c), :2255-2256
      .ok (fromCInt (b[0]'(by omega)).toNat)        -- (unsigned char)*PyByteArray_AS_STRING(c), :2257-2258
    else .error (ordBadLength b.length)
  | .other tpName =>                                -- :2261-2265, "%.200s" of tp_name
    .error (.typeError s!"ord() expected string of length 1, but {TypeObj.trunc 200 tpName} found")

/-! ## `chr` -/

/-- The argument of `PyLong_AsLongAndOverflow`: an `int` (`PyLong_Check`, a subclass or
`bool` included), whose stored value is read, or any other object, given by the outcome
of `_PyNumber_Index` on it (Objects/longobject.c:609-616). -/
inductive IndexArg where
  | int (v : Long)
  | other (index : Py Long)

/-- `PyLong_AsLongAndOverflow(vv, &overflow)`, Objects/longobject.c:593-667: `_PyNumber_Index`
for a non-`int` (:609-616, its exception is returned as `-1` with an error set), then the
digits, `asLongAndOverflow` (`LongObj`, :617-662). -/
def asLongAndOverflowObj : IndexArg → Py (Int × Int)
  | .int v => .ok (asLongAndOverflow v)
  | .other r => do let v ← r; pure (asLongAndOverflow v)

def intMin : Int := -(2 ^ 31)
def intMax : Int := 2 ^ 31 - 1

/-- `PyUnicode_FromOrdinal(ordinal)`, Objects/unicodeobject.c:3436-3445, then the value of
`unicode_char` (:1834-1855, `unicodeCharChecked`). -/
def fromOrdinal (ordinal : Int) : Py Str :=
  if ordinal < 0 ∨ ordinal > (maxUnicode : Int) then
    .error (.valueError "chr() arg not in range(0x110000)")
  else Prod.fst <$> unicodeCharChecked ordinal.toNat

/-- `builtin_chr`, Python/bltinmodule.c:790-811. The `v == -1 && PyErr_Occurred()` test
(:795) is true exactly when `_PyNumber_Index` failed. -/
def builtinChr (i : IndexArg) : Py Str := do
  let (v, overflow) ← asLongAndOverflowObj i       -- :793-797
  let v : Int :=
    if overflow ≠ 0 then (if overflow < 0 then intMin else intMax)   -- :798-801
    else if v < intMin then intMin                  -- SIZEOF_INT < SIZEOF_LONG, :802-805
    else if v > intMax then intMax                  -- :806-808
    else v
  fromOrdinal v                                     -- :810

/-! ## Properties -/

/-- The value `chr(i)` promises for an `int` value `i`: "a Unicode string of one character
with ordinal i; 0 <= i <= 0x10ffff" (the docstring, :786), and `ValueError` otherwise. -/
def chrSpec (i : Int) : Py Str :=
  if 0 ≤ i ∧ i ≤ 0x10ffff then .ok [i.toNat]
  else .error (.valueError "chr() arg not in range(0x110000)")

/-- `chr`, every branch: for every `int` (every Python value, `Long.ofInt`) the docstring's
result, also beyond C `long` and C `int`; for any other object the same through
`__index__`, and an exception from `_PyNumber_Index` propagates unchanged. -/
def ChrValue : Prop :=
  (∀ i : Int, builtinChr (.int (Long.ofInt i)) = chrSpec i) ∧
  (∀ i : Int, builtinChr (.other (.ok (Long.ofInt i))) = chrSpec i) ∧
  ∀ e : PyExc, builtinChr (.other (.error e)) = .error e

theorem fromOrdinal_spec (n : Int) : fromOrdinal n = chrSpec n := by
  have hm : maxUnicode = 0x10ffff := rfl
  unfold fromOrdinal chrSpec
  split
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega), (unicodeCharSpec_proven n.toNat).1 (by omega)]
    rfl

theorem chr_int (i : Int) : builtinChr (.int (Long.ofInt i)) = chrSpec i := by
  simp only [builtinChr, asLongAndOverflowObj, bind, Except.bind, asLongAndOverflow_spec,
    fromOrdinal_spec, intMin, intMax]
  split
  · simp only [ne_eq, not_true_eq_false, ite_false]
    split
    · unfold chrSpec; rw [if_neg (by omega), if_neg (by omega)]
    · split
      · unfold chrSpec; rw [if_neg (by omega), if_neg (by omega)]
      · rfl
  · unfold chrSpec
    rw [if_neg (by omega)]
    split <;> (try split) <;> first | rfl | (exfalso; omega)

theorem chrValue_proven : ChrValue :=
  ⟨chr_int, fun i => chr_int i, fun _ => rfl⟩

/-- `ord`, every branch: a `str` of valid code points (the type invariant of `str`) with
exactly one character gives its code point, surrogates included; `bytes` and `bytearray` of
length one give their unsigned byte, and agree on every content; every other length raises
`TypeError` naming it; every other type raises `TypeError` naming the type (docstring :2223-2229). -/
def OrdValue : Prop :=
  (∀ s : Str, Str.Valid s → builtinOrd (.str s) =
    match s with
    | [c] => .ok (Long.ofInt c)
    | _ => .error (ordBadLength s.length)) ∧
  (∀ b : List UInt8, builtinOrd (.bytes b) = builtinOrd (.bytearray b) ∧
    builtinOrd (.bytes b) = match b with
    | [c] => .ok (Long.ofInt c.toNat)
    | _ => .error (ordBadLength b.length)) ∧
  ∀ name, builtinOrd (.other name) =
    .error (.typeError s!"ord() expected string of length 1, but {TypeObj.trunc 200 name} found")

theorem ordValue_proven : OrdValue := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · rintro (_ | ⟨c, _ | ⟨d, t⟩⟩) hs
    · rfl
    · have h := hs c List.mem_cons_self
      have hm : maxUnicode = 0x10ffff := rfl
      change Except.ok (fromCInt c) = _
      rw [fromCInt_spec (by omega)]
    · rfl
  · intro b
    refine ⟨rfl, ?_⟩
    match b with
    | [] => rfl
    | [c] =>
      have h := c.toNat_lt
      change Except.ok (fromCInt c.toNat) = _
      rw [fromCInt_spec (by omega)]
    | _ :: _ :: _ => rfl

/-- The two docstrings together: `chr` and `ord` are inverse on the code points.
`ord(chr(i)) == i` for `0 <= i <= 0x10ffff`, and `chr(ord(c)) == c` for every one-character
string `c`. -/
def OrdChrInverse : Prop :=
  (∀ i : Int, 0 ≤ i → i ≤ 0x10ffff →
    (builtinChr (.int (Long.ofInt i)) >>= fun s => builtinOrd (.str s)) = .ok (Long.ofInt i)) ∧
  ∀ c : Nat, c ≤ maxUnicode →
    (builtinOrd (.str [c]) >>= fun v => builtinChr (.int v)) = .ok [c]

theorem ordChrInverse_proven : OrdChrInverse := by
  have hm : maxUnicode = 0x10ffff := rfl
  constructor
  · intro i h0 h1
    rw [chr_int]
    unfold chrSpec
    rw [if_pos ⟨h0, h1⟩]
    show builtinOrd (.str [i.toNat]) = _
    rw [(ordValue_proven.1 [i.toNat] (by simp [Str.Valid]; omega))]
    simp only [Int.toNat_of_nonneg h0]
  · intro c hc
    rw [(ordValue_proven.1 [c] (by simp [Str.Valid]; omega))]
    show builtinChr (.int (Long.ofInt c)) = _
    rw [chr_int]
    unfold chrSpec
    rw [if_pos (by omega)]
    simp

end PyLean.Bltin
