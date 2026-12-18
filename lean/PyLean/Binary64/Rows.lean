import PyLean.Binary64.Dtoa
import PyLean.Binary64.Float
import PyLean.Binary64.FloatObj
import PyLean.Binary64.FloatParse

/-!
Body properties for the remaining `Objects/floatobject.c` rows of CPython 3.15.2:
`float_from_string_inner` (:140-177), `PyFloat_FromString` (:180-227), `float_repr` (:339-354),
`double_round` (:906-956) and the whole `float___round___impl` body (:1024-1066) including
the `ndigits=None` branch, the `PyNumber_AsSsize_t` conversion and the clinic arity check.

Each property states the function's whole branch structure (with the model of the C call it
makes) and concrete documented values: whitespace/underscore parsing and dispatch errors,
special and shortest `repr` strings, decimal rounding examples and the rounding overflow,
half-even `round(x)` and `round(x, ndigits)`, and the clinic's `__round__ expected at most 1
argument` error. The correctness of the dtoa/strtod algorithms themselves for every input
is stated separately by the open entries `dtoa-fixed-correct`, `dtoa-shortest-roundtrip`
and `strtod-correctly-rounded`.
-/

namespace PyLean.Binary64

open F64

/-- `float_from_string_inner`, floatobject.c:139-177: after the leading-space skip, an empty
buffer is the ValueError; otherwise the buffer up to the last non-space byte is converted by
`PyOS_string_to_double` (`_PyOS_ascii_strtod`: `_Py_dg_strtod` or inf/nan) and the result is
that value when the conversion consumed exactly that prefix, else the ValueError. Concrete
values pin the documented parsing: `"1.5"`, `" 1 "`, `"inf"`, `"-inf"`, `"nan"`, and the
ValueError for a trailing non-space byte, an empty buffer and an all-space buffer. -/
def FloatFromStringInnerBody : Prop :=
  (∀ (s : List Nat) (len : Nat),
    let i0 := float_from_string_inner.scanLimit s isSpace len 0
    (i0 = len → float_from_string_inner s len = strToFloatError) ∧
    (i0 ≠ len →
      let last := float_from_string_inner.trimEnd s i0 (len - i0) len
      (∀ r e, PyOS_string_to_double s i0 true none = some (r, e) →
        (e ≠ last → float_from_string_inner s len = strToFloatError) ∧
        (e = last → float_from_string_inner s len = r)))) ∧
  float_from_string_inner [49, 46, 53] 3 = .ok (F64.ofBits 0x3ff8000000000000) ∧
  float_from_string_inner [32, 49, 32] 3 = .ok (F64.ofBits 0x3ff0000000000000) ∧
  float_from_string_inner [105, 110, 102] 3 = .ok (F64.ofBits 0x7ff0000000000000) ∧
  float_from_string_inner [45, 105, 110, 102] 4 = .ok (F64.ofBits 0xfff0000000000000) ∧
  float_from_string_inner [110, 97, 110] 3 = .ok (F64.ofBits 0x7ff8000000000000) ∧
  float_from_string_inner [49, 120] 2 = strToFloatError ∧
  float_from_string_inner [] 0 = strToFloatError ∧
  float_from_string_inner [32, 32] 2 = strToFloatError

theorem floatFromStringInnerBody_proven : FloatFromStringInnerBody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s len
    let i0 := float_from_string_inner.scanLimit s isSpace len 0
    refine ⟨?_, ?_⟩
    · intro heq
      unfold float_from_string_inner
      have hb : (float_from_string_inner.scanLimit s isSpace len 0 == len) = true := by
        simp [heq]
      simp [hb]
    · intro hne
      unfold float_from_string_inner
      have hb : (float_from_string_inner.scanLimit s isSpace len 0 == len) = false := by
        simp [show float_from_string_inner.scanLimit s isSpace len 0 ≠ len from hne]
      simp only [hb, Bool.false_eq_true, if_false]
      intro r e hsome
      rw [hsome]
      by_cases he : e = float_from_string_inner.trimEnd s
          (float_from_string_inner.scanLimit s isSpace len 0)
          (len - float_from_string_inner.scanLimit s isSpace len 0) len
      · simp [he]
      · have hne' : (e != float_from_string_inner.trimEnd s
            (float_from_string_inner.scanLimit s isSpace len 0)
            (len - float_from_string_inner.scanLimit s isSpace len 0) len) = true := by
          simp [he]
        simp [he, hne']
  all_goals decide +kernel

/-- `PyFloat_FromString`, floatobject.c:179-227: a str is transformed by
`_PyUnicode_TransformDecimalAndSpaceToASCII`, bytes/bytearray/buffers are used as they are,
and the buffer goes through `_Py_string_to_number_with_underscores` with the inner
`float_from_string_inner`: no underscore passes it unchanged, a misplaced underscore raises
ValueError, and a valid one passes the copy with the underscores removed; any other object
raises TypeError("float() argument must be a string or a real number, not '<tp_name %.200s>'")
with the type name cut at 200 UTF-8 bytes. Concrete clauses pin valid/invalid underscores,
bytearray/buffer inputs, the Unicode space transform and the dispatch TypeError. -/
def FromStringBody : Prop :=
  (∀ (v : StrArg),
    match v with
    | .other tp =>
      PyFloat_FromString v =
        .error (.typeError s!"float() argument must be a string or a real number, not '{tpCut 200 tp}'")
    | .str cps =>
      let s := transformDecimalAndSpace cps
      PyFloat_FromString v =
        if !(s.takeWhile (· != 0)).contains 95 then float_from_string_inner s s.length
        else match underscoreScan s 0 0 [] with
          | none => .error (.valueError "~could not convert string to float: ")
          | some (dup, stop, prev) =>
            if prev == 95 then .error (.valueError "~could not convert string to float: ")
            else if stop != s.length then .error (.valueError "~could not convert string to float: ")
            else float_from_string_inner dup dup.length
    | .bytes b | .bytearray b | .buffer b =>
      let s := b
      PyFloat_FromString v =
        if !(s.takeWhile (· != 0)).contains 95 then float_from_string_inner s s.length
        else match underscoreScan s 0 0 [] with
          | none => .error (.valueError "~could not convert string to float: ")
          | some (dup, stop, prev) =>
            if prev == 95 then .error (.valueError "~could not convert string to float: ")
            else if stop != s.length then .error (.valueError "~could not convert string to float: ")
            else float_from_string_inner dup dup.length) ∧
  PyFloat_FromString (.bytes [49, 95, 48, 48, 48]) = .ok (F64.ofBits 0x408f400000000000) ∧
  PyFloat_FromString (.str [49, 95, 48, 48, 48]) = .ok (F64.ofBits 0x408f400000000000) ∧
  PyFloat_FromString (.bytearray [49, 46, 53]) = .ok (F64.ofBits 0x3ff8000000000000) ∧
  PyFloat_FromString (.buffer [45, 48]) = .ok (F64.ofBits 0x8000000000000000) ∧
  PyFloat_FromString (.str [32, 49, 32]) = .ok (F64.ofBits 0x3ff0000000000000) ∧
  PyFloat_FromString (.bytes [49, 95, 95, 48]) =
    .error (.valueError "~could not convert string to float: ") ∧
  PyFloat_FromString (.bytes [49, 95]) =
    .error (.valueError "~could not convert string to float: ") ∧
  PyFloat_FromString (.other "list") =
    .error (.typeError "float() argument must be a string or a real number, not 'list'") ∧
  PyFloat_FromString (.other "object") =
    .error (.typeError "float() argument must be a string or a real number, not 'object'")

theorem fromStringBody_proven : FromStringBody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    cases v <;> rfl
  all_goals decide +kernel

/-- `float_repr`, floatobject.c:338-354: `PyOS_double_to_string(x, 'r', 0, Py_DTSF_ADD_DOT_0)`
rendered to ASCII, for every double (NaN, infinities, zeros and finite values alike), with
the documented special strings (`nan`, `inf`, `-inf`, `0.0`, `-0.0`), `.0` on integral
values (`1.0`, `1000000000000000.0`), exponent form from `1e16` (`1e+16`), and the shortest
round-trip strings for `0.1`, `1.5` and `-0.0`. -/
def FloatReprBody : Prop :=
  (∀ x : F64,
    (∀ r, PyOS_double_to_string x 114 0 { add_dot_0 := true } = some r →
      float_repr x = some (render r.1)) ∧
    (PyOS_double_to_string x 114 0 { add_dot_0 := true } = none → float_repr x = none) ∧
    (∀ r, float_repr x = some r →
      ∃ p, PyOS_double_to_string x 114 0 { add_dot_0 := true } = some p ∧ r = render p.1)) ∧
  float_repr (F64.ofBits 0x7ff8000000000000) = some [110, 97, 110] ∧
  float_repr (F64.ofBits 0x7ff0000000000000) = some [105, 110, 102] ∧
  float_repr (F64.ofBits 0xfff0000000000000) = some [45, 105, 110, 102] ∧
  float_repr (F64.ofBits 0x0000000000000000) = some [48, 46, 48] ∧
  float_repr (F64.ofBits 0x8000000000000000) = some [45, 48, 46, 48] ∧
  float_repr (F64.ofBits 0x3ff0000000000000) = some [49, 46, 48] ∧
  float_repr (F64.ofBits 0x3ff8000000000000) = some [49, 46, 53] ∧
  float_repr (F64.ofBits 0x3fb999999999999a) = some [48, 46, 49] ∧
  float_repr (F64.ofBits 0x4341c37937e08000) = some [49, 101, 43, 49, 54] ∧
  float_repr (F64.ofBits 0x430c6bf526340000) =
    some [49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 46, 48]

theorem floatReprBody_proven : FloatReprBody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold float_repr
    cases h : PyOS_double_to_string x 114 0 { add_dot_0 := true } with
    | none => simp [h]
    | some p => simp [h]
  all_goals decide +kernel

/-- `double_round`, floatobject.c:905-956 (the `_PY_SHORT_FLOAT_REPR == 1` version): format
`_Py_dg_dtoa(x, 3, ndigits)` as `[-]0<digits>e<decpt-buflen>`, parse it with `_Py_dg_strtod`,
raise `OverflowError("rounded value too large to represent")` when ERANGE is set and the result
is >= 1, and return the double otherwise. Concrete clauses pin nearest-multiple rounding
half to even (`1.5` at 0 -> `2.0`, `2.5` at 0 -> `2.0`, `1.25` at 1 -> `1.2`, `0.125` at 2
-> `0.12`), zero, and the overflow at `maxFinite` with `-308`. -/
def DoubleRoundBody : Prop :=
  (∀ (x : F64) (ndigits : Int),
    ∀ out, _Py_dg_dtoa x 3 ndigits = some out →
      let buflen : Int := out.digits.length
      let mybuf := (if out.sign then [45] else []) ++ 48 :: out.digits ++ 101 ::
        asciiOfInt (out.decpt - buflen)
      (∀ rounded e er, _Py_dg_strtod mybuf 0 = some (rounded, e, er) →
        (er = true → F64.ge rounded.abs d1 = true →
          double_round x ndigits = .error (.overflowError "rounded value too large to represent")) ∧
        (¬ (er = true ∧ F64.ge rounded.abs d1 = true) → double_round x ndigits = .ok rounded))) ∧
  double_round (F64.ofBits 0x3ff8000000000000) 0 = .ok (F64.ofBits 0x4000000000000000) ∧
  double_round (F64.ofBits 0x4004000000000000) 0 = .ok (F64.ofBits 0x4000000000000000) ∧
  double_round (F64.ofBits 0x3ff4000000000000) 1 = .ok (F64.ofBits 0x3ff3333333333333) ∧
  double_round (F64.ofBits 0x3fc0000000000000) 2 = .ok (F64.ofBits 0x3fbeb851eb851eb8) ∧
  double_round (F64.ofBits 0x0000000000000000) 5 = .ok (F64.ofBits 0x0000000000000000) ∧
  double_round (F64.ofBits 0x7fefffffffffffff) (-308) =
    .error (.overflowError "rounded value too large to represent")

theorem doubleRoundBody_proven : DoubleRoundBody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x ndigits out ho
    unfold double_round
    rw [ho]
    simp only []
    intro rounded e er hstr
    rw [hstr]
    simp only []
    refine ⟨?_, ?_⟩
    · intro her hge
      have hc : (er && F64.ge rounded.abs d1) = true := by simp [her, hge]
      simp [hc]
    · intro hnot
      have hc : (er && F64.ge rounded.abs d1) = false := by
        cases her : er <;> simp_all
      simp [hc]
  all_goals decide +kernel

/-- The clinic wrapper `float___round__` (clinic/floatobject.c.h:94-107):
`_PyArg_CheckPositional("__round__", nargs, 0, 1)` rejects two or more arguments with
`TypeError("__round__ expected at most 1 argument, got N")`, zero arguments calls the
implementation with `ndigits = None`, one with that argument. -/
def floatRoundVectorcall (impl : Option FObj → Py RoundRes) (args : List FObj) : Py RoundRes :=
  if args.length > 1 then
    .error (.typeError s!"__round__ expected at most 1 argument, got {args.length}")
  else impl (match args with | [] => none | [o] => some o | _ => none)

/-- The whole `float___round___impl` body, floatobject.c:1024-1066: the `ndigits=None` branch
(`float_round_int`, nearest integer with ties to even); the `ndigits` object goes through
`PyNumber_AsSsize_t` first (`FloatRoundObjSpec`: non-index TypeError, `__index__` errors and
the int-subclass DeprecationWarning under `warnErr`, clipping to Py_ssize_t); then NaN and
infinity return themselves, `ndigits > 323` returns x, `ndigits < -308` returns `0.0 * x`
(the sign of x), and otherwise `double_round(x, ndigits)`; plus the clinic arity check and
concrete half-even rounding values (`round(1.5) = 2`, `round(2.5) = 2`, `round(-0.5) = 0`,
`round(0.5) = 0`, `round(1.5, 0) = 2.0`, `round(2.5, 0) = 2.0`, `round(1.25, 1) = 1.2`) and
the non-index `ndigits` TypeError. -/
def FloatRoundBody : Prop :=
  (∀ (x : F64) (n : Int),
    (x.isFinite = false → float_round_ndigits x n = .ok x) ∧
    (x.isFinite = true → 323 < clipSsize n → float_round_ndigits x n = .ok x) ∧
    (x.isFinite = true → clipSsize n < -308 →
      float_round_ndigits x n = .ok (F64.mul d0 x)) ∧
    (x.isFinite = true → -308 ≤ clipSsize n → clipSsize n ≤ 323 →
      float_round_ndigits x n = double_round x (clipSsize n))) ∧
  FloatRoundObjSpec ∧
  (∀ (impl : Option FObj → Py RoundRes) (args : List FObj),
    floatRoundVectorcall impl args =
      if args.length > 1 then
        .error (.typeError s!"__round__ expected at most 1 argument, got {args.length}")
      else impl (match args with | [] => none | [o] => some o | _ => none)) ∧
  float_round_int (F64.ofBits 0x3ff8000000000000) = .ok 2 ∧
  float_round_int (F64.ofBits 0x4004000000000000) = .ok 2 ∧
  float_round_int (F64.ofBits 0xbfe0000000000000) = .ok 0 ∧
  float_round_int (F64.ofBits 0x3fe0000000000000) = .ok 0 ∧
  float_round_ndigits (F64.ofBits 0x3ff8000000000000) 0 = .ok (F64.ofBits 0x4000000000000000) ∧
  float_round_ndigits (F64.ofBits 0x4004000000000000) 0 = .ok (F64.ofBits 0x4000000000000000) ∧
  float_round_ndigits (F64.ofBits 0x3ff4000000000000) 1 = .ok (F64.ofBits 0x3ff3333333333333) ∧
  floatRoundO false (F64.ofBits 0x3ff8000000000000) none = .ok (.int 2) ∧
  floatRoundO false (F64.ofBits 0x3ff8000000000000)
      (some (.mk 7 (.str [97]) true "str" "str" none none)) =
    .error (.typeError "'str' object cannot be interpreted as an integer") ∧
  floatRoundVectorcall (fun _ => .ok (.int 0)) [.mk 1 .plain true "float" "float" none none,
    .mk 2 .plain true "float" "float" none none] =
    .error (.typeError "__round__ expected at most 1 argument, got 2")

theorem floatRoundBody_proven : FloatRoundBody := by
  refine ⟨?_, floatRoundObjSpec_proven, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n
    unfold float_round_ndigits
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hf; simp [hf]
    · intro hf hb; simp [hf, hb]
    · intro hf hs
      have hb : ¬ 323 < clipSsize n := by omega
      simp [hf, hb, hs]
    · intro hf h1 h2
      have hb : ¬ 323 < clipSsize n := by omega
      have hs : ¬ clipSsize n < -308 := by omega
      simp [hf, hb, hs]
  · intro impl args
    unfold floatRoundVectorcall
    by_cases h : args.length > 1 <;> simp [h]
  all_goals decide +kernel

end PyLean.Binary64
