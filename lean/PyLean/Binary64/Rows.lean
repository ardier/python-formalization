import PyLean.Binary64.Dtoa
import PyLean.Binary64.Float
import PyLean.Binary64.FloatObj
import PyLean.Binary64.FloatParse

/-!
Body properties for the remaining `Objects/floatobject.c` rows of CPython 3.15.2:
`float_from_string_inner` (:140-177), `PyFloat_FromString` (:180-227), `float_repr` (:339-354),
`double_round` (:906-956) and the `ndigits` path of `float___round___impl` (:1024-1066).

Each states the result of the function in terms of the model of the C call it makes
(`PyOS_string_to_double`, `_Py_string_to_number_with_underscores`, `PyOS_double_to_string`,
`_Py_dg_dtoa`/`_Py_dg_strtod`, `double_round`), so the branch structure and the value for every
input, finite decimals included, are pinned. The correctness of the dtoa/strtod algorithms
themselves is stated separately by the open entries `dtoa-fixed-correct`,
`dtoa-shortest-roundtrip` and `strtod-correctly-rounded`.
-/

namespace PyLean.Binary64

open F64

/-- `float_from_string_inner`, floatobject.c:139-177: after the leading-space skip, an empty
buffer is the ValueError; otherwise the buffer up to the last non-space byte is converted by
`PyOS_string_to_double` (`_PyOS_ascii_strtod`: `_Py_dg_strtod` or inf/nan) and the result is
that value when the conversion consumed exactly that prefix, else the ValueError. -/
def FloatFromStringInnerBody : Prop :=
  ∀ (s : List Nat) (len : Nat),
    let i0 := float_from_string_inner.scanLimit s isSpace len 0
    (i0 = len → float_from_string_inner s len = strToFloatError) ∧
    (i0 ≠ len →
      let last := float_from_string_inner.trimEnd s i0 (len - i0) len
      (PyOS_string_to_double s i0 true none = none →
        float_from_string_inner s len = .error .modelFuel) ∧
      (∀ r e, PyOS_string_to_double s i0 true none = some (r, e) →
        (e ≠ last → float_from_string_inner s len = strToFloatError) ∧
        (e = last → float_from_string_inner s len = r)))

theorem floatFromStringInnerBody_proven : FloatFromStringInnerBody := by
  unfold FloatFromStringInnerBody
  intro s len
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
    constructor
    · intro hnone
      rw [hnone]
    · intro r e hsome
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

/-- `PyFloat_FromString`, floatobject.c:179-227: a str is transformed by
`_PyUnicode_TransformDecimalAndSpaceToASCII`, bytes and other buffers are used as they are,
and the buffer goes through `_Py_string_to_number_with_underscores` with the inner
`float_from_string_inner`: no underscore passes it unchanged, a misplaced underscore raises
ValueError, and a valid one passes the copy with the underscores removed. -/
def FromStringBody : Prop :=
  ∀ (v : StrArg),
    let s := match v with
      | .str cps => transformDecimalAndSpace cps
      | .bytes b => b
    PyFloat_FromString v =
      if !(s.takeWhile (· != 0)).contains 95 then float_from_string_inner s s.length
      else match underscoreScan s 0 0 [] with
        | none => .error (.valueError "~could not convert string to float: ")
        | some (dup, stop, prev) =>
          if prev == 95 then .error (.valueError "~could not convert string to float: ")
          else if stop != s.length then .error (.valueError "~could not convert string to float: ")
          else float_from_string_inner dup dup.length

theorem fromStringBody_proven : FromStringBody := by
  unfold FromStringBody
  intro v
  cases v <;> rfl

/-- `float_repr`, floatobject.c:338-354: `PyOS_double_to_string(x, 'r', 0, Py_DTSF_ADD_DOT_0)`
rendered to ASCII, for every double (NaN, infinities, zeros and finite values alike). -/
def FloatReprBody : Prop :=
  ∀ x : F64,
    (∀ r, PyOS_double_to_string x 114 0 { add_dot_0 := true } = some r →
      float_repr x = some (render r.1)) ∧
    (PyOS_double_to_string x 114 0 { add_dot_0 := true } = none → float_repr x = none) ∧
    (∀ r, float_repr x = some r →
      ∃ p, PyOS_double_to_string x 114 0 { add_dot_0 := true } = some p ∧ r = render p.1)

theorem floatReprBody_proven : FloatReprBody := by
  unfold FloatReprBody
  intro x
  unfold float_repr
  cases h : PyOS_double_to_string x 114 0 { add_dot_0 := true } with
  | none => simp [h]
  | some p => simp [h]

/-- `double_round`, floatobject.c:905-956 (the `_PY_SHORT_FLOAT_REPR == 1` version): format
`_Py_dg_dtoa(x, 3, ndigits)` as `[-]0<digits>e<decpt-buflen>`, parse it with `_Py_dg_strtod`,
raise `OverflowError("rounded value too large to represent")` when ERANGE is set and the result
is >= 1, and return the double otherwise. -/
def DoubleRoundBody : Prop :=
  ∀ (x : F64) (ndigits : Int),
    (_Py_dg_dtoa x 3 ndigits = none → double_round x ndigits = .error .modelFuel) ∧
    (∀ out, _Py_dg_dtoa x 3 ndigits = some out →
      let buflen : Int := out.digits.length
      let mybuf := (if out.sign then [45] else []) ++ 48 :: out.digits ++ 101 ::
        asciiOfInt (out.decpt - buflen)
      (_Py_dg_strtod mybuf 0 = none → double_round x ndigits = .error .modelFuel) ∧
      (∀ rounded e er, _Py_dg_strtod mybuf 0 = some (rounded, e, er) →
        (er = true → F64.ge rounded.abs d1 = true →
          double_round x ndigits = .error (.overflowError "rounded value too large to represent")) ∧
        (¬ (er = true ∧ F64.ge rounded.abs d1 = true) → double_round x ndigits = .ok rounded)))

theorem doubleRoundBody_proven : DoubleRoundBody := by
  unfold DoubleRoundBody
  intro x ndigits
  refine ⟨?_, ?_⟩
  · intro h
    unfold double_round
    simp [h]
  · intro out ho
    unfold double_round
    rw [ho]
    simp only []
    cases hs : _Py_dg_strtod ((if out.sign then [45] else []) ++ 48 :: out.digits ++ 101 ::
        asciiOfInt (out.decpt - (out.digits.length : Int))) 0 with
    | none =>
      refine ⟨fun _ => rfl, fun rounded e er h => by simp at h⟩
    | some re =>
      obtain ⟨rounded, e, er⟩ := re
      refine ⟨fun h => by simp at h, fun rounded' e' er' h => ?_⟩
      have h1 := Option.some.inj h
      obtain ⟨h1a, h1bc⟩ := Prod.mk.inj h1
      obtain ⟨h1b, h1c⟩ := Prod.mk.inj h1bc
      subst h1a; subst h1b; subst h1c
      simp only []
      refine ⟨?_, ?_⟩
      · intro her hge
        have hc : (er && F64.ge rounded.abs d1) = true := by simp [her, hge]
        simp [hc]
      · intro hnot
        have hc : (er && F64.ge rounded.abs d1) = false := by
          cases her : er <;> simp_all
        simp [hc]

/-- The `ndigits` path of `float___round___impl`, floatobject.c:1041-1066: clip ndigits to
`Py_ssize_t`; NaN and infinity return themselves; ndigits > 323 returns x; ndigits < -308 returns
`0.0 * x` (the sign of x); otherwise `double_round(x, ndigits)`. -/
def FloatRoundBody : Prop :=
  ∀ (x : F64) (n : Int),
    (x.isFinite = false → float_round_ndigits x n = .ok x) ∧
    (x.isFinite = true → 323 < clipSsize n → float_round_ndigits x n = .ok x) ∧
    (x.isFinite = true → clipSsize n < -308 →
      float_round_ndigits x n = .ok (F64.mul d0 x)) ∧
    (x.isFinite = true → -308 ≤ clipSsize n → clipSsize n ≤ 323 →
      float_round_ndigits x n = double_round x (clipSsize n))

theorem floatRoundBody_proven : FloatRoundBody := by
  unfold FloatRoundBody
  intro x n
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

end PyLean.Binary64
