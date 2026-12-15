import PyLean.BytesObj.Bytes.Specs
import PyLean.BytesObj.Bytes.Ctype
import PyLean.StrSearch.Strip

/-!
Cross-method laws of `strip`, the ASCII case maps and rich comparison of `bytes`, and of `str.strip`
(CPython 3.15.2: `do_strip`/`do_xstrip`, bytesobject.c:2091-2158; `do_strip`/`_PyUnicode_XStrip`,
unicodeobject.c:12328-12473; `_Py_bytes_lower`/`_Py_bytes_upper`, bytes_methods.c:245-270;
`bytes_richcompare`, bytesobject.c:1650-1711).
-/

namespace PyLean.BytesObj.Bytes

open PyLean PyLean.StrSearch

theorem dropWhile_head_false (p : Nat → Bool) (l : Seq) (h : ∀ c, l.head? = some c → p c = false) :
    l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons a t => simp [List.dropWhile_cons, h a rfl]

theorem dropWhile_dropWhile_self (p : Nat → Bool) (l : Seq) :
    (l.dropWhile p).dropWhile p = l.dropWhile p := by
  apply dropWhile_head_false
  intro c hc
  have h := List.head?_dropWhile_not p l
  rw [hc] at h
  exact h

/-- Every strip loop is idempotent: stripping what is already stripped changes nothing. -/
theorem stripWith_idem (mem : Nat → Bool) (t : StripType) (s : Seq) :
    stripWith mem t (stripWith mem t s) = stripWith mem t s := by
  cases t with
  | left => simp only [stripWith_left, dropWhile_dropWhile_self]
  | right =>
    simp only [stripWith_right, List.reverse_reverse, dropWhile_dropWhile_self]
  | both =>
    obtain ⟨_, _, _, _, _, _, _, hhd, hlast⟩ := stripSpec_proven mem .both s
    generalize stripWith mem .both s = r at hhd hlast
    rw [stripWith_both, dropWhile_head_false _ r (hhd (by decide)),
      dropWhile_head_false _ r.reverse (by
        intro c hc; exact hlast (by decide) c (by simpa [List.head?_reverse] using hc)),
      List.reverse_reverse]

theorem strStrip_eq_stripWith (s : Seq) (chars : Option Seq) (t : StripType) :
    ∃ mem, ∀ u, strStrip u chars t = stripWith mem t u := by
  cases chars with
  | none => exact ⟨uniSpace, fun u => (stripPaths_proven u none t).1⟩
  | some cs => exact ⟨fun c => cs.contains c, fun u => rfl⟩

theorem bytesStrip_eq_stripWith (chars : Option Seq) (t : StripType) :
    ∃ mem, ∀ u, bytesStrip u chars t = stripWith mem t u := by
  cases chars with
  | none => exact ⟨byteSpace, fun u => rfl⟩
  | some cs => exact ⟨fun c => cs.contains c, fun u => rfl⟩

/-- `s.strip(chars) == s.lstrip(chars).rstrip(chars)` and each of `strip`, `lstrip`, `rstrip` is idempotent,
for `bytes` and `str`, with or without `chars`. -/
def StripLaws : Prop :=
  ∀ (s : Seq) (chars : Option Seq) (t : StripType),
    bytesStrip s chars .both = bytesStrip (bytesStrip s chars .left) chars .right ∧
    strStrip s chars .both = strStrip (strStrip s chars .left) chars .right ∧
    bytesStrip (bytesStrip s chars t) chars t = bytesStrip s chars t ∧
    strStrip (strStrip s chars t) chars t = strStrip s chars t

theorem stripLaws_proven : StripLaws := by
  intro s chars t
  obtain ⟨mb, hb⟩ := bytesStrip_eq_stripWith chars .both
  obtain ⟨mbl, hbl⟩ := bytesStrip_eq_stripWith chars .left
  obtain ⟨mbr, hbr⟩ := bytesStrip_eq_stripWith chars .right
  obtain ⟨mbt, hbt⟩ := bytesStrip_eq_stripWith chars t
  obtain ⟨ms, hs⟩ := strStrip_eq_stripWith s chars .both
  obtain ⟨msl, hsl⟩ := strStrip_eq_stripWith s chars .left
  obtain ⟨msr, hsr⟩ := strStrip_eq_stripWith s chars .right
  obtain ⟨mst, hst⟩ := strStrip_eq_stripWith s chars t
  refine ⟨?_, ?_, by rw [hbt, hbt, stripWith_idem], by rw [hst, hst, stripWith_idem]⟩
  · cases chars <;> simp only [bytesStrip, stripWith_both, stripWith_left, stripWith_right]
  · cases chars with
    | none => simp only [(stripPaths_proven _ none _).1, stripWith_both, stripWith_left, stripWith_right]
    | some cs => simp only [strStrip, stripWith_both, stripWith_left, stripWith_right]

/-- `b.lower().lower() == b.lower()` and `b.upper().upper() == b.upper()` for every byte string. -/
def CaseIdempotent : Prop :=
  ∀ s : Seq, bytesLower (bytesLower s) = bytesLower s ∧ bytesUpper (bytesUpper s) = bytesUpper s

theorem upper_upper (c : Nat) : toUpperC (toUpperC c) = toUpperC c := by
  simp only [toUpperC]
  repeat' split
  all_goals omega

theorem caseIdempotent_proven : CaseIdempotent := by
  intro s
  exact ⟨by simp [bytesLower, List.map_map, Function.comp_def, lower_lower],
    by simp [bytesUpper, List.map_map, Function.comp_def, upper_upper]⟩

theorem memcmp_swap : ∀ n (x y : Seq), memcmp n x y = - memcmp n y x := by
  intro n
  induction n with
  | zero => intro x y; simp [memcmp]
  | succ n ih =>
    intro x y
    cases x <;> cases y <;> simp [memcmp]
    rename_i a as c cs
    by_cases h1 : a < c
    · simp [h1, show ¬ c < a by omega, show ¬ a > c by omega, show c > a by omega]
    · by_cases h2 : c < a
      · simp [h1, h2]
      · simp [h1, h2]; exact ih as cs

/-- Swapping the operands of an order comparison of two byte strings swaps the operator:
`(a < b) == (b > a)` and `(a <= b) == (b >= a)`. -/
def RichcompareSwap : Prop :=
  ∀ a b : Seq, bytesRichcompare a b .lt = bytesRichcompare b a .gt ∧
    bytesRichcompare a b .le = bytesRichcompare b a .ge

theorem richcompareSwap_proven : RichcompareSwap := by
  intro a b
  let C : Seq → Seq → Int := fun x y =>
    if min x.length y.length > 0 then
      (if ((x.headD 0 : Int) - (y.headD 0 : Int)) = 0 then memcmp (min x.length y.length) x y
       else (x.headD 0 : Int) - (y.headD 0 : Int))
    else 0
  have hC : C b a = - C a b := by
    simp only [C]
    rw [Nat.min_comm b.length a.length, memcmp_swap _ b a]
    repeat' split
    all_goals omega
  have e : ∀ x y (op : CmpOp), op ≠ .eq → op ≠ .ne → bytesRichcompare x y op =
      (if C x y ≠ 0 then richResult op (C x y) 0 else richResult op x.length y.length) := by
    intro x y op h1 h2
    simp only [bytesRichcompare, C, h1, h2, or_self, ite_false]
  rw [e a b .lt (by decide) (by decide), e b a .gt (by decide) (by decide),
    e a b .le (by decide) (by decide), e b a .ge (by decide) (by decide), hC]
  generalize C a b = c
  constructor <;> by_cases hc : c = 0 <;> simp [hc, richResult] <;> omega

end PyLean.BytesObj.Bytes
