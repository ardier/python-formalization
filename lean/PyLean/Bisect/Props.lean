import PyLean.Bisect.Model
import PyLean.TypeObj.Interp

/-!
Properties of `Modules/_bisectmodule.c` (CPython 3.15.2).
-/

namespace PyLean.Bisect

open PyLean TypeObj

/-! ## `get_sq_item` -/

/-- Every branch of `get_sq_item` (`Modules/_bisectmodule.c:32-50`): the sequence slot
when present; otherwise `TypeError` with `"%.200s is not a sequence"` if the type has
`mp_subscript`, else `"'%.200s' object does not support indexing"`; the world is
unchanged. -/
def GetSqItemExact : Prop :=
  ∀ (s : Val) (w : World),
    (∀ f, slotIn w s .sq_item = some f → getSqItem s w = .ok f w) ∧
    (slotIn w s .sq_item = none → (slotIn w s .mp_subscript).isSome →
      getSqItem s w =
        .err (.exc B.TypeError s!"{trunc 200 (typeName w s)} is not a sequence" none) w) ∧
    (slotIn w s .sq_item = none → (slotIn w s .mp_subscript).isNone →
      getSqItem s w =
        .err (.exc B.TypeError s!"'{trunc 200 (typeName w s)}' object does not support indexing" none) w)

theorem getSqItemExact_proven : GetSqItemExact := by
  intro s w
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    simp [getSqItem, M.bind_app, getW_app, hf]
  · intro hsq hm
    simp only [getSqItem, M.bind_app, getW_app, hsq]
    rw [if_pos hm]
    simp [typeErr, raiseC]
  · intro hsq hm
    simp only [getSqItem, M.bind_app, getW_app, hsq]
    have hns : (slotIn w s .mp_subscript).isSome = false := by
      cases h : slotIn w s .mp_subscript <;> simp_all
    rw [if_neg (by simp [hns])]
    simp [typeErr, raiseC]

/-! ## Sorted sequences and honest comparisons -/

/-- A strict weak order restricted to the values actually compared (`S`): the keys of the
elements in the searched range plus the search item (or `key(x)` for insort). -/
structure StrictWeakOn (S : Val → Prop) (lt : Val → Val → Bool) : Prop where
  irrefl : ∀ a, S a → lt a a = false
  trans : ∀ a b c, S a → S b → S c → lt a b = true → lt b c = true → lt a c = true
  negTrans : ∀ a b c, S a → S b → S c → lt a b = false → lt b c = false → lt a c = false

/-- The values a key is applied to in a search: the list elements `get m` (`0 ≤ m < n`). -/
def KeyDomain (get : Int → Val) (n : Int) : Val → Prop :=
  fun v => ∃ m : Int, 0 ≤ m ∧ m < n ∧ v = get m

/-- The key function `key`, as the C code receives it (`Py_None` means no key), computes
`k` without side effects at the search world `w0` on the values `P` it is applied to
(the list elements probed by the search; plus `x` for insort). -/
def KeyIsOn (w0 : World) (rt : Rt) (P : Val → Prop) (key : Val) (k : Val → Val) : Prop :=
  (key.is .none = true → ∀ x, k x = x) ∧
  (key.is .none = false → ∀ x, P x → rt.call key [x] [] w0 = .ok (k x) w0)

theorem keyIsOn_mono {w0 : World} {rt : Rt} {P Q : Val → Prop} {key : Val} {k : Val → Val}
    (hk : KeyIsOn w0 rt P key k) (hPQ : ∀ v, Q v → P v) : KeyIsOn w0 rt Q key k :=
  ⟨hk.1, fun hf v hv => hk.2 hf v (hPQ v hv)⟩

/-- The comparison assumption of the bisect partition, stated at the world `w0` where the
search runs and only for the values in `S` (never for values outside the list, such as a
NaN or an incomparable pair): `PyObject_RichCompareBool(_, _, Py_LT)` computes the pure
Boolean `lt` and leaves the world unchanged; the direct `tp_richcompare(item, other, Py_LT)`
fast path succeeds leaving the world unchanged and returns either the Boolean `lt item other`,
`NotImplemented` (then C clears the slot and falls back to `PyObject_RichCompareBool`), or
another object whose `PyObject_IsTrue` is `lt item other`. This holds in the standard world
for a list of ints or of floats without NaN (`honestLtAt_nonvacuous`). -/
def HonestLtOn (w0 : World) (rt : Rt) (S : Val → Prop) (lt : Val → Val → Bool) : Prop :=
  (∀ a b, S a → S b → richCompareBool rt a b .lt w0 = .ok (lt a b) w0) ∧
  (∀ a b f, S a → S b → slotOf w0 (typeOf w0 a) .tp_richcompare = some f →
    ∃ r, callRichcompare rt f a b .lt w0 = .ok r w0 ∧
      match r with
      | .bool b' => b' = lt a b
      | .notImpl => True
      | r => rt.isTrue r w0 = .ok (lt a b) w0)

/-- The values actually compared by a search over `n` elements: the search item and the
keys of all probed elements `get m` (`0 ≤ m < n`). -/
def ProbeSet (item : Val) (k : Val → Val) (get : Int → Val) (n : Int) : Val → Prop :=
  fun v => v = item ∨ ∃ m : Int, 0 ≤ m ∧ m < n ∧ v = k (get m)

/-- A standard comparison world with the real `int` `tp_richcompare`/`nb_absolute` slots
(`long_richcompare`, `long_abs`), the real `float` `tp_richcompare` slot
(`float_richcompare`), and a `builtin_function_or_method` cell (15) holding `abs`. -/
def stdCmpIntTD : TypeData :=
  { name := "int", asNumber := true,
    slots := [(.tp_richcompare, .c .int), (.nb_absolute, .c .int)] }
def stdCmpFloatTD : TypeData := { name := "float", slots := [(.tp_richcompare, .c .float)] }
def stdCmpBuiltinTD : TypeData :=
  { name := "builtin_function_or_method", slots := [(.tp_call, .c .builtinFn)] }
def stdCmpWorld : World :=
  { heap := #[default, default, .ty B.type stdCmpIntTD, default,
      .ty B.type stdCmpFloatTD, default, default, default, default,
      default, default, default, default, default,
      .ty B.type stdCmpBuiltinTD,
      .val { cls := B.builtinFn, body := .builtin .abs none }] }
def stdCmpRt : Rt := rtOf (fun _ _ _ _ => raise .fuel) 1

/-- Standard values without NaN: ints `0, 1, 2` and floats `0.0, 1.0, 2.0`. -/
def stdIntVals : List Val := [.int 0, .int 1, .int 2]
def stdFloatVals : List Val :=
  [.float (PyLean.Binary64.F64.zero false).bits, .float PyLean.Binary64.F64.one.bits,
   .float (PyLean.Binary64.F64.ofBits 0x4000000000000000).bits]

def stdIntLt (a b : Val) : Bool :=
  match a, b with
  | .int x, .int y => decide (x < y)
  | _, _ => false

def stdFloatLt (a b : Val) : Bool :=
  match a, b with
  | .float x, .float y =>
    PyLean.Binary64.F64.lt (PyLean.Binary64.F64.ofBits x) (PyLean.Binary64.F64.ofBits y)
  | _, _ => false

theorem stdCmp_ofBits_bits (x : PyLean.Binary64.F64) :
    PyLean.Binary64.F64.ofBits x.bits = x := by
  cases x with
  | mk bits h =>
    have hm : bits % 2 ^ 64 = bits := Nat.mod_eq_of_lt h
    simp only [PyLean.Binary64.F64.ofBits, hm]

theorem stdFloatLt_float (a b : PyLean.Binary64.F64) :
    stdFloatLt (.float a.bits) (.float b.bits) = PyLean.Binary64.F64.lt a b := by
  simp [stdFloatLt, stdCmp_ofBits_bits]

theorem richCompareBool_stdInt (a b : Int) :
    richCompareBool stdCmpRt (.int a) (.int b) .lt stdCmpWorld = .ok (decide (a < b)) stdCmpWorld := by
  simp [richCompareBool, stdCmpRt, rtOf, doRichcompare, typeOf, slotOf, tdata, World.get,
    stdCmpWorld, stdCmpIntTD, isSubtype, B.int, M.bind_app, M.pure_app, getW_app,
    callRichcompare, callRichcompareEq, longRichcompare, intOf, cmpInt]

theorem floatObj_float (w : World) (b : PyLean.Binary64.F64) :
    floatObj w (.float b.bits) = .float (PyLean.Binary64.F64.ofBits b.bits) := by
  simp [floatObj, floatOf, intOf, typeOf, B.float]

theorem richCompareBool_stdFloat (a b : PyLean.Binary64.F64) :
    richCompareBool stdCmpRt (.float a.bits) (.float b.bits) .lt stdCmpWorld =
      .ok (PyLean.Binary64.F64.lt a b) stdCmpWorld := by
  simp [richCompareBool, stdCmpRt, rtOf, doRichcompare, typeOf, slotOf, tdata, World.get,
    stdCmpWorld, stdCmpFloatTD, isSubtype, B.int, B.float, M.bind_app, M.pure_app, getW_app,
    callRichcompare, callRichcompareEq, PyLean.Binary64.float_richcompare, floatOf, floatObj_float,
    PyLean.Binary64.compareDoubles, stdCmp_ofBits_bits]

theorem callRichcompare_stdInt (a b : Int) :
    callRichcompare stdCmpRt (.c .int) (.int a) (.int b) .lt stdCmpWorld =
      .ok (.bool (decide (a < b))) stdCmpWorld := by
  simp [callRichcompare, callRichcompareEq, longRichcompare, intOf, cmpInt]

theorem callRichcompare_stdFloat (a b : PyLean.Binary64.F64) :
    callRichcompare stdCmpRt (.c .float) (.float a.bits) (.float b.bits) .lt stdCmpWorld =
      .ok (.bool (PyLean.Binary64.F64.lt a b)) stdCmpWorld := by
  simp [callRichcompare, callRichcompareEq, PyLean.Binary64.float_richcompare, floatOf, floatObj_float,
    PyLean.Binary64.compareDoubles, stdCmp_ofBits_bits]

theorem honest_stdInt_fast (x y : Int) (f : SlotFn)
    (hslot : slotOf stdCmpWorld (typeOf stdCmpWorld (.int x)) .tp_richcompare = some f) :
    ∃ r, callRichcompare stdCmpRt f (.int x) (.int y) .lt stdCmpWorld = .ok r stdCmpWorld ∧
      match r with
      | .bool b' => b' = stdIntLt (.int x) (.int y)
      | .notImpl => True
      | r => stdCmpRt.isTrue r stdCmpWorld = .ok (stdIntLt (.int x) (.int y)) stdCmpWorld := by
  simp only [typeOf] at hslot
  have hsl : slotOf stdCmpWorld B.int .tp_richcompare = some (.c .int) := rfl
  rw [hsl] at hslot
  injection hslot with hf
  subst hf
  refine ⟨.bool (stdIntLt (.int x) (.int y)), ?_, ?_⟩
  · simp [callRichcompare_stdInt, stdIntLt]
  · simp [stdIntLt]

theorem honest_stdFloat_fast (x y : PyLean.Binary64.F64) (f : SlotFn)
    (hslot : slotOf stdCmpWorld (typeOf stdCmpWorld (.float x.bits)) .tp_richcompare = some f) :
    ∃ r, callRichcompare stdCmpRt f (.float x.bits) (.float y.bits) .lt stdCmpWorld = .ok r stdCmpWorld ∧
      match r with
      | .bool b' => b' = stdFloatLt (.float x.bits) (.float y.bits)
      | .notImpl => True
      | r => stdCmpRt.isTrue r stdCmpWorld = .ok (stdFloatLt (.float x.bits) (.float y.bits)) stdCmpWorld := by
  simp only [typeOf] at hslot
  have hsl : slotOf stdCmpWorld B.float .tp_richcompare = some (.c .float) := rfl
  rw [hsl] at hslot
  injection hslot with hf
  subst hf
  refine ⟨.bool (stdFloatLt (.float x.bits) (.float y.bits)), ?_, ?_⟩
  · simp [callRichcompare_stdFloat, stdFloatLt, stdCmp_ofBits_bits]
  · simp [stdFloatLt, stdCmp_ofBits_bits]

/-- Non-vacuity of `HonestLtOn`/`StrictWeakOn` in the standard world: on ints `0, 1, 2`
and on floats `0.0, 1.0, 2.0` (no NaN) the comparison is the real `long_richcompare` /
`float_richcompare` and a strict weak order. -/
def HonestLtAtNonvacuous : Prop :=
  (HonestLtOn stdCmpWorld stdCmpRt (fun v => v ∈ stdIntVals) stdIntLt ∧
    StrictWeakOn (fun v => v ∈ stdIntVals) stdIntLt) ∧
  (HonestLtOn stdCmpWorld stdCmpRt (fun v => v ∈ stdFloatVals) stdFloatLt ∧
    StrictWeakOn (fun v => v ∈ stdFloatVals) stdFloatLt)

theorem honestLtAt_nonvacuous : HonestLtAtNonvacuous := by
  have hIntHon : HonestLtOn stdCmpWorld stdCmpRt (fun v => v ∈ stdIntVals) stdIntLt := by
    refine ⟨?_, ?_⟩
    · intro a b ha hb
      simp only [stdIntVals, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp [richCompareBool_stdInt, stdIntLt]
    · intro a b f ha hb hslot
      simp only [stdIntVals, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals exact honest_stdInt_fast _ _ f hslot
  have hIntSW : StrictWeakOn (fun v => v ∈ stdIntVals) stdIntLt := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [stdIntVals, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [stdIntLt]
    · intro a b c ha hb hc h1 h2
      simp only [stdIntVals, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> simp [stdIntLt] at h1 h2 ⊢ <;> omega
    · intro a b c ha hb hc h1 h2
      simp only [stdIntVals, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> simp [stdIntLt] at h1 h2 ⊢ <;> omega
  have hFloatHon : HonestLtOn stdCmpWorld stdCmpRt (fun v => v ∈ stdFloatVals) stdFloatLt := by
    refine ⟨?_, ?_⟩
    · intro a b ha hb
      simp only [stdFloatVals, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rw [richCompareBool_stdFloat, stdFloatLt_float]
    · intro a b f ha hb hslot
      simp only [stdFloatVals, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals exact honest_stdFloat_fast _ _ f hslot
  have hFloatSW : StrictWeakOn (fun v => v ∈ stdFloatVals) stdFloatLt := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [stdFloatVals, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide +kernel
    · intro a b c ha hb hc
      simp only [stdFloatVals, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> decide +kernel
    · intro a b c ha hb hc
      simp only [stdFloatVals, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> decide +kernel
  exact ⟨⟨hIntHon, hIntSW⟩, ⟨hFloatHon, hFloatSW⟩⟩

/-- The key `abs` (heap cell 15 of `stdCmpWorld`) on the standard ints `-1, 0, 1`:
`abs(-1) = 1`, `abs(0) = 0`, `abs(1) = 1`, leaving the world unchanged. -/
def stdAbsVal : Val := .obj 15
def stdAbsGet (m : Int) : Val := .int (m - 1)
def stdAbsK : Val → Val
  | .int i => .int (i.natAbs : Int)
  | v => v

@[simp] theorem stdCmpWorld_get_2 : stdCmpWorld.get 2 = .ty B.type stdCmpIntTD := rfl
@[simp] theorem stdCmpWorld_get_4 : stdCmpWorld.get 4 = .ty B.type stdCmpFloatTD := rfl
@[simp] theorem stdCmpWorld_get_14 : stdCmpWorld.get 14 = .ty B.type stdCmpBuiltinTD := rfl
@[simp] theorem stdCmpWorld_get_15 :
    stdCmpWorld.get 15 = .val { cls := B.builtinFn, body := .builtin .abs none } := rfl
@[simp] theorem stdCmpWorld_builtin_slot :
    slotOf stdCmpWorld B.builtinFn .tp_call = some (.c .builtinFn) := rfl
@[simp] theorem stdCmpWorld_builtin_payload :
    payloadOf stdCmpWorld (.obj 15) = some (.builtin .abs none) := rfl
@[simp] theorem stdCmpWorld_int_abs_slot (i : Int) :
    slotIn stdCmpWorld (.int i) .nb_absolute = some (.c .int) := rfl

theorem checkBuiltinArgs_abs (i : Int) (w : World) :
    checkBuiltinArgs .abs none [.int i] [] none w = .ok () w := by
  simp [checkBuiltinArgs, builtinConv]

theorem callBuiltin_abs_stdCmpWorld (i : Int) :
    callBuiltin (rtOf (fun _ _ _ _ => raise .fuel) 0) .abs none [.int i] [] none stdCmpWorld =
      .ok (.int ((i.natAbs : Nat) : Int)) stdCmpWorld := by
  unfold callBuiltin
  rw [M.bind_app, checkBuiltinArgs_abs]
  dsimp only
  rw [M.bind_app, getW_app]
  dsimp only
  unfold pyNumberAbsolute unaryFunc
  rw [M.bind_app, getW_app]
  dsimp only
  rw [stdCmpWorld_int_abs_slot]
  dsimp only
  unfold callUnaryNb
  rw [M.bind_app, getW_app]
  dsimp only
  rw [M.pure_app]
  simp [intOf]

theorem callAbs_stdCmpWorld (i : Int) (hi : i = -1 ∨ i = 0 ∨ i = 1) :
    stdCmpRt.call stdAbsVal [.int i] [] stdCmpWorld = .ok (stdAbsK (.int i)) stdCmpWorld := by
  rcases hi with rfl | rfl | rfl
  all_goals
    unfold stdCmpRt rtOf pyCall stdAbsVal
    simp only [M.bind_app, getW_app, typeOf, stdCmpWorld_get_15,
      stdCmpWorld_builtin_slot,
      show ((15:Nat) == B.super) = false from rfl,
      show ((15:Nat) == B.type) = false from rfl,
      Bool.false_eq_true, Bool.false_and, if_false]
    unfold callTpCall
    simp only [M.bind_app, getW_app, stdCmpWorld_builtin_payload]
    rw [callBuiltin_abs_stdCmpWorld]
    simp [stdAbsK]

/-- Non-vacuity of the keyed branch in the standard world: `abs` as the key on the
standard ints `-1, 0, 1` (the list elements and `x`) computes `stdAbsK` and leaves the
world unchanged. -/
def KeyedNonvacuous : Prop :=
  KeyIsOn stdCmpWorld stdCmpRt
    (fun v => v = .int (-1) ∨ KeyDomain stdAbsGet 3 v)
    stdAbsVal stdAbsK

theorem keyed_nonvacuous : KeyedNonvacuous := by
  constructor
  · intro h
    simp [stdAbsVal, Val.is] at h
  · intro hf x hx
    rcases hx with rfl | ⟨m, hm0, hm1, rfl⟩
    · exact callAbs_stdCmpWorld (-1) (Or.inl rfl)
    · have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl
      · simpa [stdAbsGet] using callAbs_stdCmpWorld (-1) (Or.inl rfl)
      · simpa [stdAbsGet] using callAbs_stdCmpWorld 0 (Or.inr (Or.inl rfl))
      · simpa [stdAbsGet] using callAbs_stdCmpWorld 1 (Or.inr (Or.inr rfl))

/-- `sq_item(list, m)` succeeds and returns `get m` for `0 ≤ m < n`, without changing
the world. -/
def SeqProbe (rt : Rt) (list : Val) (sqItem : SlotFn) (get : Int → Val) (n : Int)
    (w : World) : Prop :=
  ∀ m, 0 ≤ m → m < n → callSqItem rt sqItem list m w = .ok (get m) w

/-- The sequence is sorted by key: no later element's key is `<` an earlier one. -/
def SortedBy (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (n : Int) : Prop :=
  ∀ i j, 0 ≤ i → i ≤ j → j < n → lt (k (get j)) (k (get i)) = false

/-- `internal_bisect_right`'s loop decision: go right when `not (item < key(elem))`. -/
def RightGo (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val) (m : Int) :
    Bool :=
  !lt item (k (get m))

/-- `internal_bisect_left`'s loop decision: go right when `key(elem) < item`. -/
def LeftGo (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val) (m : Int) :
    Bool :=
  lt (k (get m)) item

theorem keyCall_honest (rt : Rt) (w0 : World) (P : Val → Prop) (key : Val) (k : Val → Val)
    (hk : KeyIsOn w0 rt P key k) (v : Val) (hv : P v) :
    (if key.is .none then pure v else pyCallOneArg rt key v) w0 = .ok (k v) w0 := by
  by_cases hn : key.is .none = true
  · rw [if_pos hn]
    rw [hk.1 hn v]
    rfl
  · have hf : key.is .none = false := Bool.eq_false_iff.mpr hn
    rw [if_neg hn]
    simp only [pyCallOneArg]
    exact hk.2 hf v hv

/-- The comparison step of `internal_bisect_right` under `HonestLtOn`: returns
`(!lt item litem, compare')` with `compare'` either the old slot or `none` (after
`NotImplemented`), and leaves the world unchanged. -/
theorem compareRight_honest (rt : Rt) (lt : Val → Val → Bool) (w0 : World)
    (S : Val → Prop) (item litem : Val) (h : HonestLtOn w0 rt S lt)
    (hSitem : S item) (hSlitem : S litem)
    (compare : Option SlotFn) (tp : Addr) (htp : tp = typeOf w0 item)
    (hcmp : compare = slotOf w0 (typeOf w0 item) .tp_richcompare ∨ compare = none) :
    ∃ compare', (compare' = compare ∨ compare' = none) ∧
      compareRight rt compare tp item litem w0 = .ok ((!lt item litem), compare') w0 := by
  cases compare with
  | none =>
    refine ⟨none, Or.inr rfl, ?_⟩
    simp only [compareRight, M.bind_app, getW_app]
    rw [h.1 item litem hSitem hSlitem]
    simp
  | some f =>
    have hslot : slotOf w0 (typeOf w0 item) .tp_richcompare = some f := by
      rcases hcmp with hc | hc <;> simp_all
    simp only [compareRight, M.bind_app, getW_app]
    by_cases hty : (typeOf w0 litem == tp) = true
    · simp only [if_pos hty]
      obtain ⟨r, hr, hmatch⟩ := h.2 item litem f hSitem hSlitem hslot
      simp only [M.bind_app, hr]
      cases r with
      | bool b =>
        have hb : b = lt item litem := hmatch
        subst hb
        refine ⟨some f, Or.inl rfl, ?_⟩
        by_cases h : lt item litem = true <;> simp [h]
      | notImpl =>
        simp only [M.bind_app, h.1 item litem hSitem hSlitem]
        refine ⟨none, Or.inr rfl, ?_⟩
        simp
      | none =>
        have hm : rt.isTrue (.none) w0 = .ok (lt item litem) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | ellipsis =>
        have hm : rt.isTrue .ellipsis w0 = .ok (lt item litem) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | int i =>
        have hm : rt.isTrue (.int i) w0 = .ok (lt item litem) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | float bits =>
        have hm : rt.isTrue (.float bits) w0 = .ok (lt item litem) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | str strv =>
        have hm : rt.isTrue (.str strv) w0 = .ok (lt item litem) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | tuple xs =>
        have hm : rt.isTrue (.tuple xs) w0 = .ok (lt item litem) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | obj a =>
        have hm : rt.isTrue (.obj a) w0 = .ok (lt item litem) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
    · simp only [if_neg hty]
      rw [M.bind_app, h.1 item litem hSitem hSlitem]
      refine ⟨some f, Or.inl rfl, ?_⟩
      simp

/-- The comparison step of `internal_bisect_left` under `HonestLtOn`. -/
theorem compareLeft_honest (rt : Rt) (lt : Val → Val → Bool) (w0 : World)
    (S : Val → Prop) (item litem : Val) (h : HonestLtOn w0 rt S lt)
    (hSitem : S item) (hSlitem : S litem)
    (compare : Option SlotFn) (tp : Addr)
    (htp : tp = typeOf w0 item)
    (hcmp : compare = slotOf w0 (typeOf w0 item) .tp_richcompare ∨ compare = none) :
    ∃ compare', (compare' = compare ∨ compare' = none) ∧
      compareLeft rt compare tp item litem w0 = .ok (lt litem item, compare') w0 := by
  cases compare with
  | none =>
    refine ⟨none, Or.inr rfl, ?_⟩
    simp only [compareLeft, M.bind_app, getW_app]
    rw [h.1 litem item hSlitem hSitem]
    simp
  | some f =>
    have hslot : slotOf w0 (typeOf w0 item) .tp_richcompare = some f := by
      rcases hcmp with hc | hc <;> simp_all
    simp only [compareLeft, M.bind_app, getW_app]
    by_cases hty : (typeOf w0 litem == tp) = true
    · have hty' : typeOf w0 litem = typeOf w0 item := by
        rw [htp] at hty
        exact eq_of_beq hty
      have hsl' : slotOf w0 (typeOf w0 litem) .tp_richcompare = some f := by
        rw [hty']; exact hslot
      simp only [if_pos hty]
      obtain ⟨r, hr, hmatch⟩ := h.2 litem item f hSlitem hSitem hsl'
      simp only [M.bind_app, hr]
      cases r with
      | bool b =>
        have hb : b = lt litem item := hmatch
        subst hb
        refine ⟨some f, Or.inl rfl, ?_⟩
        by_cases h : lt litem item = true <;> simp [h]
      | notImpl =>
        simp only [M.bind_app, h.1 litem item hSlitem hSitem]
        refine ⟨none, Or.inr rfl, ?_⟩
        simp
      | none =>
        have hm : rt.isTrue (.none) w0 = .ok (lt litem item) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | ellipsis =>
        have hm : rt.isTrue .ellipsis w0 = .ok (lt litem item) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | int i =>
        have hm : rt.isTrue (.int i) w0 = .ok (lt litem item) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | float bits =>
        have hm : rt.isTrue (.float bits) w0 = .ok (lt litem item) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | str strv =>
        have hm : rt.isTrue (.str strv) w0 = .ok (lt litem item) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | tuple xs =>
        have hm : rt.isTrue (.tuple xs) w0 = .ok (lt litem item) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
      | obj a =>
        have hm : rt.isTrue (.obj a) w0 = .ok (lt litem item) w0 := by simpa using hmatch
        refine ⟨some f, Or.inl rfl, ?_⟩
        simp only [M.bind_app, hm]; simp
    · simp only [if_neg hty]
      rw [M.bind_app, h.1 litem item hSlitem hSitem]
      refine ⟨some f, Or.inl rfl, ?_⟩
      simp

/-! ### Monotonicity of the loop decision -/

theorem rightGo_mono (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val)
    (n : Int) (S : Val → Prop) (hsw : StrictWeakOn S lt) (hord : SortedBy lt k get n)
    (hSitem : S item) (hSget : ∀ m, 0 ≤ m → m < n → S (k (get m))) :
    ∀ i j, 0 ≤ i → i ≤ j → j < n →
      RightGo lt k get item j = true → RightGo lt k get item i = true := by
  intro i j hi0 hij hj hgj
  unfold RightGo at hgj ⊢
  simp only [Bool.not_eq_true'] at hgj ⊢
  have hno : lt (k (get j)) (k (get i)) = false := hord i j hi0 hij hj
  exact hsw.negTrans item (k (get j)) (k (get i)) hSitem (hSget j (by omega) hj)
    (hSget i (by omega) (by omega)) hgj hno

theorem rightGo_antitone (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val)
    (n : Int) (S : Val → Prop) (hsw : StrictWeakOn S lt) (hord : SortedBy lt k get n)
    (hSitem : S item) (hSget : ∀ m, 0 ≤ m → m < n → S (k (get m))) :
    ∀ i j, 0 ≤ i → i ≤ j → j < n →
      RightGo lt k get item i = false → RightGo lt k get item j = false := by
  intro i j hi0 hij hj hgi
  cases hgj : RightGo lt k get item j with
  | false => rfl
  | true =>
    have := rightGo_mono lt k get item n S hsw hord hSitem hSget i j hi0 hij hj hgj
    rw [hgi] at this
    cases this

theorem leftGo_mono (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val)
    (n : Int) (S : Val → Prop) (hsw : StrictWeakOn S lt) (hord : SortedBy lt k get n)
    (hSitem : S item) (hSget : ∀ m, 0 ≤ m → m < n → S (k (get m))) :
    ∀ i j, 0 ≤ i → i ≤ j → j < n →
      LeftGo lt k get item j = true → LeftGo lt k get item i = true := by
  intro i j hi0 hij hj hgj
  unfold LeftGo at hgj ⊢
  have hno : lt (k (get j)) (k (get i)) = false := hord i j hi0 hij hj
  cases hgi : lt (k (get i)) item with
  | true => rfl
  | false =>
    have := hsw.negTrans (k (get j)) (k (get i)) item (hSget j (by omega) hj)
      (hSget i (by omega) (by omega)) hSitem hno hgi
    rw [hgj] at this
    cases this

theorem leftGo_antitone (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (item : Val)
    (n : Int) (S : Val → Prop) (hsw : StrictWeakOn S lt) (hord : SortedBy lt k get n)
    (hSitem : S item) (hSget : ∀ m, 0 ≤ m → m < n → S (k (get m))) :
    ∀ i j, 0 ≤ i → i ≤ j → j < n →
      LeftGo lt k get item i = false → LeftGo lt k get item j = false := by
  intro i j hi0 hij hj hgi
  cases hgj : LeftGo lt k get item j with
  | false => rfl
  | true =>
    have := leftGo_mono lt k get item n S hsw hord hSitem hSget i j hi0 hij hj hgj
    rw [hgi] at this
    cases this

/-! ## Arithmetic of the unsigned midpoint -/

theorem sizeT_eq_toNat {i : Int} (h0 : 0 ≤ i) (h1 : i < 2 ^ 64) : sizeT i = i.toNat := by
  unfold sizeT
  rw [Int.emod_eq_of_lt h0 h1]

theorem bisectMid_eq {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ ssizeMax) :
    bisectMid lo hi = (lo + hi) / 2 := by
  have hhi0 : 0 ≤ hi := by omega
  have hlo64 : lo < 2 ^ 64 := by unfold ssizeMax at h2; omega
  have hhi64 : hi < 2 ^ 64 := by unfold ssizeMax at h2; omega
  have hsum0 : 0 ≤ lo + hi := by omega
  have hsum64 : lo + hi < 2 ^ 64 := by unfold ssizeMax at h2; omega
  have hlt := sizeT_eq_toNat h0 hlo64
  have hht := sizeT_eq_toNat hhi0 hhi64
  unfold bisectMid
  rw [hlt, hht]
  have hsum_nat : lo.toNat + hi.toNat = (lo + hi).toNat := by
    have hcast : ((lo.toNat + hi.toNat : Nat) : Int) = ((lo + hi).toNat : Int) := by
      rw [Int.natCast_add, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg hhi0,
        Int.toNat_of_nonneg hsum0]
    exact Int.ofNat.inj hcast
  rw [hsum_nat]
  have hltnat : (lo + hi).toNat < 2 ^ 64 := by
    have hc := Int.toNat_of_nonneg hsum0
    omega
  rw [Nat.mod_eq_of_lt hltnat]
  rw [Int.natCast_ediv, Int.toNat_of_nonneg hsum0]
  rfl

theorem bisectMid_ge {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ ssizeMax) :
    lo ≤ bisectMid lo hi := by
  rw [bisectMid_eq h0 (Int.le_of_lt h1) h2]
  exact Int.le_ediv_of_mul_le (show (0 : Int) < 2 by omega) (by omega)

theorem bisectMid_lt {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ ssizeMax) :
    bisectMid lo hi < hi := by
  rw [bisectMid_eq h0 (Int.le_of_lt h1) h2]
  rw [Int.ediv_lt_iff_lt_mul (show (0 : Int) < 2 by omega)]
  omega

theorem bisectMid_width_left {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ ssizeMax) :
    2 * (bisectMid lo hi - lo).toNat ≤ (hi - lo).toNat := by
  have hmid := bisectMid_eq h0 (Int.le_of_lt h1) h2
  have hM0 : 0 ≤ bisectMid lo hi := Int.le_trans h0 (bisectMid_ge h0 h1 h2)
  have hmul : bisectMid lo hi * 2 ≤ lo + hi := by
    rw [hmid]
    exact Int.ediv_mul_le (lo + hi) (by decide : (2 : Int) ≠ 0)
  have hX : ((bisectMid lo hi - lo).toNat : Int) = bisectMid lo hi - lo :=
    Int.toNat_of_nonneg (by omega)
  have hW : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg (by omega)
  have hineq : ((2 * (bisectMid lo hi - lo).toNat : Nat) : Int) ≤ ((hi - lo).toNat : Int) := by
    have h2 : ((2 * (bisectMid lo hi - lo).toNat : Nat) : Int) =
        2 * (bisectMid lo hi - lo) := by
      rw [Int.natCast_mul, Int.cast_ofNat_Int, hX]
    rw [h2, hW]
    omega
  exact Int.ofNat_le.mp hineq

theorem bisectMid_width_right {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ ssizeMax) :
    2 * (hi - (bisectMid lo hi + 1)).toNat ≤ (hi - lo).toNat := by
  have hmid := bisectMid_eq h0 (Int.le_of_lt h1) h2
  have hMlt : bisectMid lo hi < hi := bisectMid_lt h0 h1 h2
  have hlt := Int.lt_ediv_mul (lo + hi) (show (0 : Int) < 2 by omega)
  have hmul2 : lo + hi - 1 ≤ bisectMid lo hi * 2 := by
    rw [hmid]; omega
  have hX : ((hi - (bisectMid lo hi + 1)).toNat : Int) = hi - (bisectMid lo hi + 1) :=
    Int.toNat_of_nonneg (by omega)
  have hW : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg (by omega)
  have hineq : ((2 * (hi - (bisectMid lo hi + 1)).toNat : Nat) : Int) ≤ ((hi - lo).toNat : Int) := by
    have h2 : ((2 * (hi - (bisectMid lo hi + 1)).toNat : Nat) : Int) =
        2 * (hi - (bisectMid lo hi + 1)) := by
      rw [Int.natCast_mul, Int.cast_ofNat_Int, hX]
    rw [h2, hW]
    omega
  exact Int.ofNat_le.mp hineq

theorem key_ite_bind_honest (rt : Rt) (w0 : World) (P : Val → Prop) (key : Val) (k : Val → Val)
    (hk : KeyIsOn w0 rt P key k) (v : Val) (hv : P v) {β : Type} {rest : Val → M β} :
    (if key.is .none then (pure v >>= rest) else (pyCallOneArg rt key v >>= rest)) w0 =
      rest (k v) w0 := by
  by_cases hn : key.is .none = true
  · rw [if_pos hn]
    rw [M.bind_app, M.pure_app]
    rw [hk.1 hn v]
  · have hf : key.is .none = false := Bool.eq_false_iff.mpr hn
    rw [if_neg hn]
    rw [M.bind_app]
    simp only [pyCallOneArg]
    rw [hk.2 hf v hv]

/-! ## Loop partition -/

theorem bisectRightLoop_partition
    (rt : Rt) (sqItem : SlotFn) (tp : Addr) (list item key : Val)
    (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (n : Int) (w0 : World)
    (S : Val → Prop) (P : Val → Prop) (hhon : HonestLtOn w0 rt S lt)
    (hkey : KeyIsOn w0 rt P key k) (hPget : ∀ m, 0 ≤ m → m < n → P (get m))
    (hsw : StrictWeakOn S lt) (hSitem : S item)
    (hSget : ∀ m, 0 ≤ m → m < n → S (k (get m)))
    (hprobe : SeqProbe rt list sqItem get n w0) (hord : SortedBy lt k get n)
    (htp : tp = typeOf w0 item) :
    ∀ (fuel : Nat) (lo hi : Int) (compare : Option SlotFn),
      compare = slotOf w0 (typeOf w0 item) .tp_richcompare ∨ compare = none →
      0 ≤ lo → lo ≤ hi → hi ≤ ssizeMax → n ≤ ssizeMax →
      (hi - lo).toNat < 2 ^ fuel →
      ∀ (L H : Int), 0 ≤ L → L ≤ lo → hi ≤ H → H ≤ n →
      (∀ m, L ≤ m → m < lo → m < n → RightGo lt k get item m = true) →
      (∀ m, hi ≤ m → m < H → m < n → RightGo lt k get item m = false) →
      ∃ ip, bisectRightLoop rt sqItem tp list item key fuel lo hi compare w0 = .ok ip w0 ∧
        lo ≤ ip ∧ ip ≤ hi ∧
        (∀ m, L ≤ m → m < ip → m < n → RightGo lt k get item m = true) ∧
        (∀ m, ip ≤ m → m < H → m < n → RightGo lt k get item m = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi compare hcmp0 h0 hle hhi hn hfuel L H hL hLlo hhiH hHn hleft hright
    have heq : lo = hi := by
      have hw : (hi - lo).toNat < 1 := by simpa using hfuel
      omega
    subst heq
    refine ⟨lo, ?_, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
    · simp only [bisectRightLoop]
      rw [if_neg (show ¬ lo < lo by omega)]
      rfl
    · intro m hm1 hm2 hm3
      exact hleft m hm1 hm2 hm3
    · intro m hm1 hm2 hm3
      exact hright m hm1 hm2 hm3
  | succ f ih =>
    intro lo hi compare hcmp0 h0 hle hhi hn hfuel L H hL hLlo hhiH hHn hleft hright
    by_cases hlt : lo < hi
    · have hmid_bounds := bisectMid_ge h0 hlt hhi
      have hmid_lt := bisectMid_lt h0 hlt hhi
      have hmid_n : bisectMid lo hi < n := by omega
      have hmid_nonneg : 0 ≤ bisectMid lo hi := by omega
      simp only [bisectRightLoop]
      rw [if_pos hlt]
      rw [M.bind_app]
      have hprobe_mid := hprobe (bisectMid lo hi) hmid_nonneg hmid_n
      rw [hprobe_mid]
      dsimp only
      rw [key_ite_bind_honest rt w0 P key k hkey (get (bisectMid lo hi))
        (hPget (bisectMid lo hi) hmid_nonneg hmid_n)]
      rw [M.bind_app]
      obtain ⟨compare', hcmp', hcmp_mid⟩ := compareRight_honest rt lt w0 S item
        (k (get (bisectMid lo hi))) hhon hSitem
        (hSget (bisectMid lo hi) hmid_nonneg hmid_n) compare tp htp hcmp0
      have hcmp'loop : compare' = slotOf w0 (typeOf w0 item) .tp_richcompare ∨ compare' = none := by
        rcases hcmp' with hc | hc
        · subst hc; exact hcmp0
        · exact Or.inr hc
      rw [hcmp_mid]
      dsimp only
      by_cases hgo : RightGo lt k get item (bisectMid lo hi) = true
      · have hgo' : (!lt item (k (get (bisectMid lo hi)))) = true := hgo
        rw [if_pos hgo']
        have hnew_le : bisectMid lo hi + 1 ≤ hi := by omega
        have hnew_width : (hi - (bisectMid lo hi + 1)).toNat < 2 ^ f := by
          have hw := hfuel
          rw [Nat.pow_succ] at hw
          have hw2 := bisectMid_width_right h0 hlt hhi
          omega
        have hleft' : ∀ m, L ≤ m → m < bisectMid lo hi + 1 → m < n →
            RightGo lt k get item m = true := by
          intro m hm1 hm2 hm3
          by_cases hmlo : m < lo
          · exact hleft m hm1 hmlo hm3
          · exact rightGo_mono lt k get item n S hsw hord hSitem hSget m (bisectMid lo hi)
              (by omega) (by omega) hmid_n hgo
        have hright' : ∀ m, hi ≤ m → m < H → m < n →
            RightGo lt k get item m = false := hright
        obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ :=
          ih (bisectMid lo hi + 1) hi compare' hcmp'loop (by omega) hnew_le hhi hn hnew_width
            L H hL (by omega) hhiH hHn hleft' hright'
        exact ⟨ip, hip, by omega, hip2, hp1, hp2⟩
      · have hgo' : (!lt item (k (get (bisectMid lo hi)))) = false :=
          Bool.eq_false_iff.mpr hgo
        rw [if_neg (by simp [hgo'])]
        have hnew_le : lo ≤ bisectMid lo hi := hmid_bounds
        have hnew_width : (bisectMid lo hi - lo).toNat < 2 ^ f := by
          have hw := hfuel
          rw [Nat.pow_succ] at hw
          have hw2 := bisectMid_width_left h0 hlt hhi
          omega
        have hleft' : ∀ m, L ≤ m → m < lo → m < n →
            RightGo lt k get item m = true := hleft
        have hright' : ∀ m, bisectMid lo hi ≤ m → m < H → m < n →
            RightGo lt k get item m = false := by
          intro m hm1 hm2 hm3
          by_cases hmhi : hi ≤ m
          · exact hright m hmhi hm2 hm3
          · exact rightGo_antitone lt k get item n S hsw hord hSitem hSget (bisectMid lo hi) m
              hmid_nonneg (by omega) hm3 (by simpa [RightGo] using hgo')
        obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ :=
          ih lo (bisectMid lo hi) compare' hcmp'loop h0 hnew_le (by omega) hn hnew_width
            L H hL hLlo (by omega) hHn hleft' hright'
        exact ⟨ip, hip, hip1, by omega, hp1, hp2⟩
    · have heq : lo = hi := by omega
      subst heq
      simp only [bisectRightLoop]
      rw [if_neg (show ¬ lo < lo by omega)]
      refine ⟨lo, rfl, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
      · intro m hm1 hm2 hm3
        exact hleft m hm1 hm2 hm3
      · intro m hm1 hm2 hm3
        exact hright m hm1 hm2 hm3

theorem bisectLeftLoop_partition
    (rt : Rt) (sqItem : SlotFn) (tp : Addr) (list item key : Val)
    (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val) (n : Int) (w0 : World)
    (S : Val → Prop) (P : Val → Prop) (hhon : HonestLtOn w0 rt S lt)
    (hkey : KeyIsOn w0 rt P key k) (hPget : ∀ m, 0 ≤ m → m < n → P (get m))
    (hsw : StrictWeakOn S lt) (hSitem : S item)
    (hSget : ∀ m, 0 ≤ m → m < n → S (k (get m)))
    (hprobe : SeqProbe rt list sqItem get n w0) (hord : SortedBy lt k get n)
    (htp : tp = typeOf w0 item) :
    ∀ (fuel : Nat) (lo hi : Int) (compare : Option SlotFn),
      compare = slotOf w0 (typeOf w0 item) .tp_richcompare ∨ compare = none →
      0 ≤ lo → lo ≤ hi → hi ≤ ssizeMax → n ≤ ssizeMax →
      (hi - lo).toNat < 2 ^ fuel →
      ∀ (L H : Int), 0 ≤ L → L ≤ lo → hi ≤ H → H ≤ n →
      (∀ m, L ≤ m → m < lo → m < n → LeftGo lt k get item m = true) →
      (∀ m, hi ≤ m → m < H → m < n → LeftGo lt k get item m = false) →
      ∃ ip, bisectLeftLoop rt sqItem tp list item key fuel lo hi compare w0 = .ok ip w0 ∧
        lo ≤ ip ∧ ip ≤ hi ∧
        (∀ m, L ≤ m → m < ip → m < n → LeftGo lt k get item m = true) ∧
        (∀ m, ip ≤ m → m < H → m < n → LeftGo lt k get item m = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi compare hcmp0 h0 hle hhi hn hfuel L H hL hLlo hhiH hHn hleft hright
    have heq : lo = hi := by
      have hw : (hi - lo).toNat < 1 := by simpa using hfuel
      omega
    subst heq
    refine ⟨lo, ?_, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
    · simp only [bisectLeftLoop]
      rw [if_neg (show ¬ lo < lo by omega)]
      rfl
    · intro m hm1 hm2 hm3
      exact hleft m hm1 hm2 hm3
    · intro m hm1 hm2 hm3
      exact hright m hm1 hm2 hm3
  | succ f ih =>
    intro lo hi compare hcmp0 h0 hle hhi hn hfuel L H hL hLlo hhiH hHn hleft hright
    by_cases hlt : lo < hi
    · have hmid_bounds := bisectMid_ge h0 hlt hhi
      have hmid_lt := bisectMid_lt h0 hlt hhi
      have hmid_n : bisectMid lo hi < n := by omega
      have hmid_nonneg : 0 ≤ bisectMid lo hi := by omega
      simp only [bisectLeftLoop]
      rw [if_pos hlt]
      rw [M.bind_app]
      have hprobe_mid := hprobe (bisectMid lo hi) hmid_nonneg hmid_n
      rw [hprobe_mid]
      dsimp only
      rw [key_ite_bind_honest rt w0 P key k hkey (get (bisectMid lo hi))
        (hPget (bisectMid lo hi) hmid_nonneg hmid_n)]
      rw [M.bind_app]
      obtain ⟨compare', hcmp', hcmp_mid⟩ := compareLeft_honest rt lt w0 S item
        (k (get (bisectMid lo hi))) hhon hSitem
        (hSget (bisectMid lo hi) hmid_nonneg hmid_n) compare tp htp hcmp0
      have hcmp'loop : compare' = slotOf w0 (typeOf w0 item) .tp_richcompare ∨ compare' = none := by
        rcases hcmp' with hc | hc
        · subst hc; exact hcmp0
        · exact Or.inr hc
      rw [hcmp_mid]
      dsimp only
      by_cases hgo : LeftGo lt k get item (bisectMid lo hi) = true
      · have hgo' : lt (k (get (bisectMid lo hi))) item = true := hgo
        rw [if_pos hgo']
        have hnew_le : bisectMid lo hi + 1 ≤ hi := by omega
        have hnew_width : (hi - (bisectMid lo hi + 1)).toNat < 2 ^ f := by
          have hw := hfuel
          rw [Nat.pow_succ] at hw
          have hw2 := bisectMid_width_right h0 hlt hhi
          omega
        have hleft' : ∀ m, L ≤ m → m < bisectMid lo hi + 1 → m < n →
            LeftGo lt k get item m = true := by
          intro m hm1 hm2 hm3
          by_cases hmlo : m < lo
          · exact hleft m hm1 hmlo hm3
          · exact leftGo_mono lt k get item n S hsw hord hSitem hSget m (bisectMid lo hi)
              (by omega) (by omega) hmid_n hgo
        have hright' : ∀ m, hi ≤ m → m < H → m < n →
            LeftGo lt k get item m = false := hright
        obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ :=
          ih (bisectMid lo hi + 1) hi compare' hcmp'loop (by omega) hnew_le hhi hn hnew_width
            L H hL (by omega) hhiH hHn hleft' hright'
        exact ⟨ip, hip, by omega, hip2, hp1, hp2⟩
      · have hgo' : lt (k (get (bisectMid lo hi))) item = false :=
          Bool.eq_false_iff.mpr hgo
        rw [if_neg (by simp [hgo'])]
        have hnew_le : lo ≤ bisectMid lo hi := hmid_bounds
        have hnew_width : (bisectMid lo hi - lo).toNat < 2 ^ f := by
          have hw := hfuel
          rw [Nat.pow_succ] at hw
          have hw2 := bisectMid_width_left h0 hlt hhi
          omega
        have hleft' : ∀ m, L ≤ m → m < lo → m < n →
            LeftGo lt k get item m = true := hleft
        have hright' : ∀ m, bisectMid lo hi ≤ m → m < H → m < n →
            LeftGo lt k get item m = false := by
          intro m hm1 hm2 hm3
          by_cases hmhi : hi ≤ m
          · exact hright m hmhi hm2 hm3
          · exact leftGo_antitone lt k get item n S hsw hord hSitem hSget (bisectMid lo hi) m
              hmid_nonneg (by omega) hm3 (by simpa [LeftGo] using hgo')
        obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ :=
          ih lo (bisectMid lo hi) compare' hcmp'loop h0 hnew_le (by omega) hn hnew_width
            L H hL hLlo (by omega) hHn hleft' hright'
        exact ⟨ip, hip, hip1, by omega, hp1, hp2⟩
    · have heq : lo = hi := by omega
      subst heq
      simp only [bisectLeftLoop]
      rw [if_neg (show ¬ lo < lo by omega)]
      refine ⟨lo, rfl, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
      · intro m hm1 hm2 hm3
        exact hleft m hm1 hm2 hm3
      · intro m hm1 hm2 hm3
        exact hright m hm1 hm2 hm3

theorem width_lt_fuel {lo hi : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ ssizeMax) :
    (hi - lo).toNat < 2 ^ bisectFuel := by
  unfold bisectFuel
  have hsub : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg (by omega)
  have hc : ((hi - lo).toNat : Int) < ((2 ^ 64 : Nat) : Int) := by
    rw [hsub, Int.natCast_pow]
    unfold ssizeMax at h2
    omega
  exact Int.ofNat_lt.mp hc

theorem internalBisectRight_eq_loop
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val)
    (lo hi n : Int) (sqItem : SlotFn) (w : World)
    (hrec : ∀ loc w', enterRec loc w' = .ok () w')
    (hsize : hi = -1 → pySequenceSize rt list w = .ok n w)
    (hget : getSqItem list w = .ok sqItem w) :
    internalBisectRight rt enterRec list item lo hi key w =
      bisectRightLoop rt sqItem (typeOf w item) list item key bisectFuel lo
        (if hi = -1 then n else hi)
        (slotOf w (typeOf w item) .tp_richcompare) w := by
  unfold internalBisectRight
  by_cases hh : hi = -1
  · have hbeq : (hi == -1) = true := by simp [hh]
    simp only [hbeq, if_pos, M.bind_app]
    rw [hsize hh]
    dsimp only
    rw [hget]
    dsimp only
    rw [hrec " in _bisect.bisect_right" w]
    dsimp only
    rw [getW_app]
    simp [hh]
  · have hbeq : (hi == -1) = false := by simp [hh]
    have hnot : ¬ ((hi == -1) = true) := by simp [hbeq]
    rw [if_neg hnot]
    rw [M.bind_app, M.pure_app]
    dsimp only
    rw [M.bind_app, hget]
    dsimp only
    rw [M.bind_app]
    rw [hrec " in _bisect.bisect_right" w]
    dsimp only
    rw [M.bind_app, getW_app]
    simp [hh]

theorem internalBisectLeft_eq_loop
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val)
    (lo hi n : Int) (sqItem : SlotFn) (w : World)
    (hrec : ∀ loc w', enterRec loc w' = .ok () w')
    (hsize : hi = -1 → pySequenceSize rt list w = .ok n w)
    (hget : getSqItem list w = .ok sqItem w) :
    internalBisectLeft rt enterRec list item lo hi key w =
      bisectLeftLoop rt sqItem (typeOf w item) list item key bisectFuel lo
        (if hi = -1 then n else hi)
        (slotOf w (typeOf w item) .tp_richcompare) w := by
  unfold internalBisectLeft
  by_cases hh : hi = -1
  · have hbeq : (hi == -1) = true := by simp [hh]
    simp only [hbeq, if_pos, M.bind_app]
    rw [hsize hh]
    dsimp only
    rw [hget]
    dsimp only
    rw [hrec " in _bisect.bisect_left" w]
    dsimp only
    rw [getW_app]
    simp [hh]
  · have hbeq : (hi == -1) = false := by simp [hh]
    have hnot : ¬ ((hi == -1) = true) := by simp [hbeq]
    rw [if_neg hnot]
    rw [M.bind_app, M.pure_app]
    dsimp only
    rw [M.bind_app, hget]
    dsimp only
    rw [M.bind_app]
    rw [hrec " in _bisect.bisect_left" w]
    dsimp only
    rw [M.bind_app, getW_app]
    simp [hh]

/-- The documented `bisect_right` partition, for a list sorted under a comparison that is
a strict weak order on the values actually compared (`ProbeSet item k get n`: the search
item and the keys of the probed elements) and does not raise there: with
`0 ≤ lo ≤ hiEff ≤ n` (`hi = -1` or `None` means `PySequence_Size(list) = n`), the search
returns `ip ∈ [lo, hiEff]` with `not (item < key(a[m]))` for `lo ≤ m < ip` and
`item < key(a[m])` for `ip ≤ m < hiEff`. -/
def BisectRightPartition : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (list item key : Val)
    (lo hi n : Int) (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val)
    (sqItem : SlotFn) (w : World),
    (∀ loc w', enterRec loc w' = .ok () w') →
    HonestLtOn w rt (ProbeSet item k get n) lt → KeyIsOn w rt (KeyDomain get n) key k →
    StrictWeakOn (ProbeSet item k get n) lt → SortedBy lt k get n →
    (hi = -1 → pySequenceSize rt list w = .ok n w) →
    getSqItem list w = .ok sqItem w →
    SeqProbe rt list sqItem get n w →
    0 ≤ lo → lo ≤ (if hi = -1 then n else hi) →
    (if hi = -1 then n else hi) ≤ n → n ≤ ssizeMax →
    ∃ ip, bisectRightImpl rt enterRec list item lo hi key w = .ok ip w ∧
      lo ≤ ip ∧ ip ≤ (if hi = -1 then n else hi) ∧
      (∀ m, lo ≤ m → m < ip → m < n → lt item (k (get m)) = false) ∧
      (∀ m, ip ≤ m → m < (if hi = -1 then n else hi) → m < n →
        lt item (k (get m)) = true)

theorem bisectRightPartition_proven : BisectRightPartition := by
  intro rt enterRec list item key lo hi n lt k get sqItem w hrec hhon hkey hsw hord hsize
    hget hprobe h0 hle hhi hn
  have hhiEff : (if hi = -1 then n else hi) ≤ ssizeMax := Int.le_trans hhi hn
  have hfuel := width_lt_fuel h0 hle hhiEff
  have hloop := bisectRightLoop_partition rt sqItem (typeOf w item) list item key lt k get n w
    (ProbeSet item k get n) (KeyDomain get n) hhon hkey
    (fun m hm0 hm1 => ⟨m, hm0, hm1, rfl⟩) hsw (Or.inl rfl)
    (fun m hm0 hm1 => Or.inr ⟨m, hm0, hm1, rfl⟩) hprobe hord rfl bisectFuel lo
    (if hi = -1 then n else hi)
    (slotOf w (typeOf w item) .tp_richcompare) (Or.inl rfl) h0 hle hhiEff hn hfuel
    lo (if hi = -1 then n else hi) (by omega) (Int.le_refl _) (Int.le_refl _) hhi
    (fun m hm1 hm2 hm3 => by omega) (fun m hm1 hm2 hm3 => by omega)
  obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ := hloop
  have hbody := internalBisectRight_eq_loop rt enterRec list item key lo hi n sqItem w
    hrec hsize hget
  refine ⟨ip, ?_, hip1, hip2, ?_, ?_⟩
  · rw [bisectRightImpl, hbody]; exact hip
  · intro m hm1 hm2 hm3
    have := hp1 m hm1 hm2 hm3
    simpa [RightGo] using this
  · intro m hm1 hm2 hm3
    have := hp2 m hm1 hm2 hm3
    simpa [RightGo] using this

/-- The documented `bisect_left` partition, over the values actually compared
(`ProbeSet item k get n`): `key(a[m]) < item` for `lo ≤ m < ip` and
`not (key(a[m]) < item)` for `ip ≤ m < hiEff`. -/
def BisectLeftPartition : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (list item key : Val)
    (lo hi n : Int) (lt : Val → Val → Bool) (k : Val → Val) (get : Int → Val)
    (sqItem : SlotFn) (w : World),
    (∀ loc w', enterRec loc w' = .ok () w') →
    HonestLtOn w rt (ProbeSet item k get n) lt → KeyIsOn w rt (KeyDomain get n) key k →
    StrictWeakOn (ProbeSet item k get n) lt → SortedBy lt k get n →
    (hi = -1 → pySequenceSize rt list w = .ok n w) →
    getSqItem list w = .ok sqItem w →
    SeqProbe rt list sqItem get n w →
    0 ≤ lo → lo ≤ (if hi = -1 then n else hi) →
    (if hi = -1 then n else hi) ≤ n → n ≤ ssizeMax →
    ∃ ip, bisectLeftImpl rt enterRec list item lo hi key w = .ok ip w ∧
      lo ≤ ip ∧ ip ≤ (if hi = -1 then n else hi) ∧
      (∀ m, lo ≤ m → m < ip → m < n → lt (k (get m)) item = true) ∧
      (∀ m, ip ≤ m → m < (if hi = -1 then n else hi) → m < n →
        lt (k (get m)) item = false)

theorem bisectLeftPartition_proven : BisectLeftPartition := by
  intro rt enterRec list item key lo hi n lt k get sqItem w hrec hhon hkey hsw hord hsize
    hget hprobe h0 hle hhi hn
  have hhiEff : (if hi = -1 then n else hi) ≤ ssizeMax := Int.le_trans hhi hn
  have hfuel := width_lt_fuel h0 hle hhiEff
  have hloop := bisectLeftLoop_partition rt sqItem (typeOf w item) list item key lt k get n w
    (ProbeSet item k get n) (KeyDomain get n) hhon hkey
    (fun m hm0 hm1 => ⟨m, hm0, hm1, rfl⟩) hsw (Or.inl rfl)
    (fun m hm0 hm1 => Or.inr ⟨m, hm0, hm1, rfl⟩) hprobe hord rfl bisectFuel lo
    (if hi = -1 then n else hi)
    (slotOf w (typeOf w item) .tp_richcompare) (Or.inl rfl) h0 hle hhiEff hn hfuel
    lo (if hi = -1 then n else hi) (by omega) (Int.le_refl _) (Int.le_refl _) hhi
    (fun m hm1 hm2 hm3 => by omega) (fun m hm1 hm2 hm3 => by omega)
  obtain ⟨ip, hip, hip1, hip2, hp1, hp2⟩ := hloop
  have hbody := internalBisectLeft_eq_loop rt enterRec list item key lo hi n sqItem w
    hrec hsize hget
  refine ⟨ip, ?_, hip1, hip2, ?_, ?_⟩
  · rw [bisectLeftImpl, hbody]; exact hip
  · intro m hm1 hm2 hm3
    exact hp1 m hm1 hm2 hm3
  · intro m hm1 hm2 hm3
    exact hp2 m hm1 hm2 hm3


/-! ## Argument Clinic conversions and the bounds -/

theorem numberIndex_int (rt : Rt) (i : Int) (w : World) :
    numberIndex rt (.int i) w = .ok (.int i) w := by
  simp [numberIndex, intOf, M.bind_app, getW_app]

theorem pyNumberIndex_int (rt : Rt) (i : Int) (w : World) :
    pyNumberIndex rt (.int i) w = .ok i w := by
  unfold pyNumberIndex
  rw [M.bind_app, numberIndex_int]
  dsimp only
  rw [M.bind_app, getW_app]
  dsimp only
  simp [intOf]

theorem numberAsSsize_int (rt : Rt) (i : Int) (w : World) :
    numberAsSsize rt (.int i) (some B.OverflowError) w =
      if inSsize i then .ok i w
      else .err (.exc B.OverflowError
        s!"cannot fit '{trunc 200 (typeName w (.int i))}' into an index-sized integer" none) w := by
  unfold numberAsSsize
  rw [M.bind_app, pyNumberIndex_int]
  dsimp only
  by_cases hin : inSsize i = true
  · simp [hin]
  · simp only [hin, Bool.false_eq_true, if_false]
    rw [M.bind_app, getW_app]
    dsimp only
    simp [raiseC]

theorem convLo_spec (rt : Rt) (v : Val) (w : World) (iobj : Val) (i : Int) (w' : World)
    (hni : numberIndex rt v w = .ok iobj w') (hint : intOf w' iobj = some i) :
    convLo rt v w =
      if i < ssizeMin ∨ i > ssizeMax then
        .err (.exc B.OverflowError "Python int too large to convert to C ssize_t" none) w'
      else if i < 0 then
        .err (.exc B.ValueError "lo cannot be negative" none) w'
      else .ok i w' := by
  unfold convLo
  rw [M.bind_app, hni]
  dsimp only
  rw [M.bind_app, getW_app]
  dsimp only
  rw [hint]
  by_cases hbig : i < ssizeMin ∨ i > ssizeMax
  · simp [hbig, overflowErr, raiseC]
  · by_cases hneg : i < 0
    · simp [hbig, hneg, valueErr, raiseC]
    · simp [hbig, hneg]

theorem convLo_int (rt : Rt) (i : Int) (w : World) :
    convLo rt (.int i) w =
      if i < ssizeMin ∨ i > ssizeMax then
        .err (.exc B.OverflowError "Python int too large to convert to C ssize_t" none) w
      else if i < 0 then
        .err (.exc B.ValueError "lo cannot be negative" none) w
      else .ok i w := by
  exact convLo_spec rt (.int i) w (.int i) i w (numberIndex_int rt i w) rfl

theorem convHi_none (rt : Rt) (w : World) : convHi rt .none w = .ok (-1) w := by
  unfold convHi
  simp [Val.is]

theorem convHi_of_index (rt : Rt) (v : Val) (w : World) (hnone : v.is .none = false)
    (hidx : indexCheck w v = true) :
    convHi rt v w = numberAsSsize rt v (some B.OverflowError) w := by
  unfold convHi
  simp [hnone, hidx]

theorem convHi_of_not_index (rt : Rt) (v : Val) (w : World) (hnone : v.is .none = false)
    (hidx : indexCheck w v = false) :
    convHi rt v w =
      .err (.exc B.TypeError
        s!"argument should be integer or None, not '{trunc 200 (typeName w v)}'" none) w := by
  unfold convHi
  simp [hnone, hidx, typeErr, raiseC]

theorem convHi_int (rt : Rt) (i : Int) (w : World) (hidx : indexCheck w (.int i) = true) :
    convHi rt (.int i) w =
      if inSsize i then .ok i w
      else .err (.exc B.OverflowError
        s!"cannot fit '{trunc 200 (typeName w (.int i))}' into an index-sized integer" none) w := by
  rw [convHi_of_index rt (.int i) w (by simp [Val.is]) hidx, numberAsSsize_int]

/-- All four public wrappers with the same `lo`/`hi`/`key` arguments raise the same
exception (class and message) and leave the world unchanged. -/
def AllFourErr (rt : Rt) (enterRec : String → M Unit) (a x : Val)
    (loArg hiArg keyVal : Option Val) (w : World) (cls : Addr) (msg : String) : Prop :=
  bisectRightPublic rt enterRec a x loArg hiArg keyVal w = .err (.exc cls msg none) w ∧
  bisectLeftPublic rt enterRec a x loArg hiArg keyVal w = .err (.exc cls msg none) w ∧
  insortRightPublic rt enterRec a x loArg hiArg keyVal w = .err (.exc cls msg none) w ∧
  insortLeftPublic rt enterRec a x loArg hiArg keyVal w = .err (.exc cls msg none) w

/-- With successful conversions, all four public wrappers are their `_impl` bodies on
the converted `Py_ssize_t` `lo`, `hi` and `key`. -/
def AllFourPublicEqImpl (rt : Rt) (enterRec : String → M Unit) (a x : Val)
    (loArg hiArg keyVal : Option Val) (lo hi : Int) (key : Val) (w : World) : Prop :=
  bisectRightPublic rt enterRec a x loArg hiArg keyVal w =
    bisectRightImpl rt enterRec a x lo hi key w ∧
  bisectLeftPublic rt enterRec a x loArg hiArg keyVal w =
    bisectLeftImpl rt enterRec a x lo hi key w ∧
  insortRightPublic rt enterRec a x loArg hiArg keyVal w =
    insortRightImpl rt enterRec a x lo hi key w ∧
  insortLeftPublic rt enterRec a x loArg hiArg keyVal w =
    insortLeftImpl rt enterRec a x lo hi key w

theorem allFourErr_of_lo (rt : Rt) (enterRec : String → M Unit) (a x : Val)
    (v : Val) (hiArg keyVal : Option Val) (w : World) (cls : Addr) (msg : String)
    (h : convLo rt v w = .err (.exc cls msg none) w) :
    AllFourErr rt enterRec a x (some v) hiArg keyVal w cls msg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bisectRightPublic; simp only [M.bind_app]; rw [h]
  · unfold bisectLeftPublic; simp only [M.bind_app]; rw [h]
  · unfold insortRightPublic; simp only [M.bind_app]; rw [h]
  · unfold insortLeftPublic; simp only [M.bind_app]; rw [h]

theorem allFourErr_of_hi (rt : Rt) (enterRec : String → M Unit) (a x : Val)
    (v : Val) (keyVal : Option Val) (w : World) (cls : Addr) (msg : String)
    (h : convHi rt v w = .err (.exc cls msg none) w) :
    AllFourErr rt enterRec a x none (some v) keyVal w cls msg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bisectRightPublic; simp only [M.bind_app, M.pure_app]; rw [h]
  · unfold bisectLeftPublic; simp only [M.bind_app, M.pure_app]; rw [h]
  · unfold insortRightPublic; simp only [M.bind_app, M.pure_app]; rw [h]
  · unfold insortLeftPublic; simp only [M.bind_app, M.pure_app]; rw [h]

theorem allFourEqImpl_none_none (rt : Rt) (enterRec : String → M Unit) (a x : Val)
    (keyVal : Option Val) (w : World) :
    AllFourPublicEqImpl rt enterRec a x none none keyVal 0 (-1) (keyVal.getD .none) w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bisectRightPublic; simp only [M.bind_app, M.pure_app]
  · unfold bisectLeftPublic; simp only [M.bind_app, M.pure_app]
  · unfold insortRightPublic; simp only [M.bind_app, M.pure_app]
  · unfold insortLeftPublic; simp only [M.bind_app, M.pure_app]

theorem allFourEqImpl_none_some_none (rt : Rt) (enterRec : String → M Unit) (a x : Val)
    (keyVal : Option Val) (w : World) :
    AllFourPublicEqImpl rt enterRec a x none (some .none) keyVal 0 (-1) (keyVal.getD .none) w := by
  have hh := convHi_none rt w
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bisectRightPublic; simp only [M.bind_app, M.pure_app]; rw [hh]
  · unfold bisectLeftPublic; simp only [M.bind_app, M.pure_app]; rw [hh]
  · unfold insortRightPublic; simp only [M.bind_app, M.pure_app]; rw [hh]
  · unfold insortLeftPublic; simp only [M.bind_app, M.pure_app]; rw [hh]

theorem allFourEqImpl_none_int (rt : Rt) (enterRec : String → M Unit) (a x : Val)
    (h : Int) (keyVal : Option Val) (w : World) (hidx : indexCheck w (.int h) = true)
    (hlo : ssizeMin ≤ h) (hhi : h ≤ ssizeMax) :
    AllFourPublicEqImpl rt enterRec a x none (some (.int h)) keyVal 0 h (keyVal.getD .none) w := by
  have hin : inSsize h = true := by simp [inSsize, hlo, hhi]
  have hconv : convHi rt (.int h) w = .ok h w := by
    rw [convHi_int rt h w hidx]
    simp [hin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bisectRightPublic; simp only [M.bind_app, M.pure_app]; rw [hconv]
  · unfold bisectLeftPublic; simp only [M.bind_app, M.pure_app]; rw [hconv]
  · unfold insortRightPublic; simp only [M.bind_app, M.pure_app]; rw [hconv]
  · unfold insortLeftPublic; simp only [M.bind_app, M.pure_app]; rw [hconv]

/-- The documented bounds of `bisect_left`/`bisect_right`/`insort_left`/`insort_right`:
a negative `lo` raises `ValueError("lo cannot be negative")` before `hi` is converted;
a `lo` outside `Py_ssize_t` raises `OverflowError("Python int too large to convert to C
ssize_t")`; an int `hi` in range is passed through (`hi = -1` reaches the internal
search, which treats it as `PySequence_Size(list)`); a `hi` outside `Py_ssize_t` raises
`OverflowError("cannot fit '...' into an index-sized integer")`; a non-index `hi` raises
`TypeError("argument should be integer or None, not '...'")`; `hi = None` and an
explicit `None` pass `-1`. -/
def BisectBounds : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (a x : Val) (hiArg keyVal : Option Val) (w : World),
    (∀ lo, ssizeMin ≤ lo → lo < 0 →
      AllFourErr rt enterRec a x (some (.int lo)) hiArg keyVal w
        B.ValueError "lo cannot be negative") ∧
    (∀ lo, (lo < ssizeMin ∨ ssizeMax < lo) →
      AllFourErr rt enterRec a x (some (.int lo)) hiArg keyVal w
        B.OverflowError "Python int too large to convert to C ssize_t") ∧
    (∀ h, indexCheck w (.int h) = true → ssizeMin ≤ h → h ≤ ssizeMax →
      AllFourPublicEqImpl rt enterRec a x none (some (.int h)) keyVal 0 h
        (keyVal.getD .none) w) ∧
    (∀ h, indexCheck w (.int h) = true → (h < ssizeMin ∨ ssizeMax < h) →
      AllFourErr rt enterRec a x none (some (.int h)) keyVal w
        B.OverflowError
        s!"cannot fit '{trunc 200 (typeName w (.int h))}' into an index-sized integer") ∧
    (∀ v, v.is .none = false → indexCheck w v = false →
      AllFourErr rt enterRec a x none (some v) keyVal w
        B.TypeError
        s!"argument should be integer or None, not '{trunc 200 (typeName w v)}'") ∧
    AllFourPublicEqImpl rt enterRec a x none none keyVal 0 (-1) (keyVal.getD .none) w ∧
    AllFourPublicEqImpl rt enterRec a x none (some .none) keyVal 0 (-1) (keyVal.getD .none) w

theorem bisectBounds_proven : BisectBounds := by
  intro rt enterRec a x hiArg keyVal w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lo hlo1 hlo2
    have hnotbig : ¬ (lo < ssizeMin ∨ lo > ssizeMax) := by
      simp only [ssizeMin, ssizeMax] at hlo1 ⊢
      omega
    have hconv : convLo rt (.int lo) w =
        .err (.exc B.ValueError "lo cannot be negative" none) w := by
      rw [convLo_int rt lo w]
      simp [hnotbig, hlo2, valueErr, raiseC]
    exact allFourErr_of_lo rt enterRec a x (.int lo) hiArg keyVal w
      B.ValueError "lo cannot be negative" hconv
  · intro lo hout
    have hconv : convLo rt (.int lo) w =
        .err (.exc B.OverflowError "Python int too large to convert to C ssize_t" none) w := by
      rw [convLo_int rt lo w]
      simp [hout, overflowErr, raiseC]
    exact allFourErr_of_lo rt enterRec a x (.int lo) hiArg keyVal w
      B.OverflowError "Python int too large to convert to C ssize_t" hconv
  · intro h hidx hlo hhi
    exact allFourEqImpl_none_int rt enterRec a x h keyVal w hidx hlo hhi
  · intro h hidx hout
    have hconv : convHi rt (.int h) w =
        .err (.exc B.OverflowError
          s!"cannot fit '{trunc 200 (typeName w (.int h))}' into an index-sized integer" none) w := by
      rw [convHi_int rt h w hidx]
      have hnotin : inSsize h = false := by
        by_cases h1 : ssizeMin ≤ h
        · have h2 : ¬ h ≤ ssizeMax := by
            simp only [ssizeMin, ssizeMax] at hout h1 ⊢
            omega
          simp [inSsize, h1, h2]
        · simp [inSsize, h1]
      simp [hnotin, raiseC]
    exact allFourErr_of_hi rt enterRec a x (.int h) keyVal w
      B.OverflowError
      s!"cannot fit '{trunc 200 (typeName w (.int h))}' into an index-sized integer" hconv
  · intro v hnone hidx
    have hconv := convHi_of_not_index rt v w hnone hidx
    exact allFourErr_of_hi rt enterRec a x v keyVal w B.TypeError
      s!"argument should be integer or None, not '{trunc 200 (typeName w v)}'" hconv
  · exact allFourEqImpl_none_none rt enterRec a x keyVal w
  · exact allFourEqImpl_none_some_none rt enterRec a x keyVal w

/-- `hi = -1` is Argument Clinic's encoding of `hi = None` and of an explicit `-1`
(`Modules/_bisectmodule.c:60-64`, `:240-244`): the internal search replaces it with
`PySequence_Size(list)`, propagating a failure; on success with `n = len(list)` it is
the loop with `hi = n`. -/
theorem internalBisectRight_hi_minus_one_err
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val) (lo : Int)
    (w w' : World) (e : PyErr)
    (hsize : pySequenceSize rt list w = .err e w') :
    internalBisectRight rt enterRec list item lo (-1) key w = .err e w' := by
  unfold internalBisectRight
  have hbeq : ((-1 : Int) == -1) = true := by decide
  simp only [hbeq, if_pos, M.bind_app, hsize]

theorem internalBisectLeft_hi_minus_one_err
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val) (lo : Int)
    (w w' : World) (e : PyErr)
    (hsize : pySequenceSize rt list w = .err e w') :
    internalBisectLeft rt enterRec list item lo (-1) key w = .err e w' := by
  unfold internalBisectLeft
  have hbeq : ((-1 : Int) == -1) = true := by decide
  simp only [hbeq, if_pos, M.bind_app, hsize]

def BisectHiMinusOne : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (list item key : Val) (lo : Int)
    (w w' : World) (n : Int) (sqItem : SlotFn),
    (∀ loc w'', enterRec loc w'' = .ok () w'') →
    (∀ e, pySequenceSize rt list w = .err e w' →
      bisectRightImpl rt enterRec list item lo (-1) key w = .err e w' ∧
      bisectLeftImpl rt enterRec list item lo (-1) key w = .err e w') ∧
    (pySequenceSize rt list w = .ok n w →
      getSqItem list w = .ok sqItem w →
      bisectRightImpl rt enterRec list item lo (-1) key w =
        bisectRightLoop rt sqItem (typeOf w item) list item key bisectFuel lo n
          (slotOf w (typeOf w item) .tp_richcompare) w ∧
      bisectLeftImpl rt enterRec list item lo (-1) key w =
        bisectLeftLoop rt sqItem (typeOf w item) list item key bisectFuel lo n
          (slotOf w (typeOf w item) .tp_richcompare) w)

theorem bisectHiMinusOne_proven : BisectHiMinusOne := by
  intro rt enterRec list item key lo w w' n sqItem hrec
  refine ⟨?_, ?_⟩
  · intro e hsize
    exact ⟨by rw [bisectRightImpl]; exact internalBisectRight_hi_minus_one_err rt enterRec list item key lo w w' e hsize,
      by rw [bisectLeftImpl]; exact internalBisectLeft_hi_minus_one_err rt enterRec list item key lo w w' e hsize⟩
  · intro hsize hget
    constructor
    · rw [bisectRightImpl]
      have h := internalBisectRight_eq_loop rt enterRec list item key lo (-1) n sqItem w
        hrec (fun _ => hsize) hget
      simpa using h
    · rw [bisectLeftImpl]
      have h := internalBisectLeft_eq_loop rt enterRec list item key lo (-1) n sqItem w
        hrec (fun _ => hsize) hget
      simpa using h

/-! ## Exact lists, insertion and sortedness -/

theorem get_setCell_same' (w : World) (a : Addr) (c : Cell) (h : a < w.heap.size) :
    (w.setCell a c).get a = c := by
  simp [World.get, World.setCell, Array.getD, h]

theorem size_setCell' (w : World) (a : Addr) (c : Cell) :
    (w.setCell a c).heap.size = w.heap.size := by
  simp [World.setCell]

/-- An exact `list` object with contents `xs` in a bootstrapped world: its two builtin
sequence slots are the list slots. -/
def ExactList (w : World) (a : Val) (xs : List Val) : Prop :=
  ∃ (addr : Addr) (o : Obj),
    a = .obj addr ∧ addr < w.heap.size ∧ w.get addr = .val o ∧
    o.cls = B.list ∧ o.body = .list xs ∧
    slotIn w a .sq_item = some (.c .list) ∧ slotIn w a .sq_length = some (.c .list)

theorem exactList_typeOf {w : World} {a : Val} {xs : List Val} (hex : ExactList w a xs) :
    typeOf w a = B.list := by
  obtain ⟨addr, o, rfl, _, hget, hcls, _, _, _⟩ := hex
  simp [typeOf, hget, hcls]

theorem exactList_listOf {w : World} {a : Val} {xs : List Val} (hex : ExactList w a xs) :
    listOf w a = some xs := by
  obtain ⟨addr, o, rfl, _, hget, _, hbody, _, _⟩ := hex
  simp [listOf, payloadOf, hget, hbody]

theorem exactList_sqItem {w : World} {a : Val} {xs : List Val} (hex : ExactList w a xs) :
    slotIn w a .sq_item = some (.c .list) := by
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hex; exact h

theorem exactList_sqLength {w : World} {a : Val} {xs : List Val} (hex : ExactList w a xs) :
    slotIn w a .sq_length = some (.c .list) := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hex; exact h

theorem getSqItem_exactList {w : World} {a : Val} {xs : List Val} (hex : ExactList w a xs) :
    getSqItem a w = .ok (.c .list) w :=
  (getSqItemExact_proven a w).1 (.c .list) (exactList_sqItem hex)

theorem pySequenceSize_exactList (rt : Rt) {w : World} {a : Val} {xs : List Val}
    (hex : ExactList w a xs) :
    pySequenceSize rt a w = .ok (xs.length : Int) w := by
  unfold pySequenceSize
  rw [M.bind_app, getW_app]
  simp only [exactList_sqLength hex]
  unfold callLen
  simp [exactList_listOf hex]

theorem callSqItem_exactList (rt : Rt) {w : World} {a : Val} {xs : List Val}
    (hex : ExactList w a xs) (m : Int) (hm0 : 0 ≤ m) (hm1 : m < xs.length) :
    callSqItem rt (.c .list) a m w = .ok (xs.getD m.toNat .none) w := by
  unfold callSqItem
  rw [M.bind_app, getW_app]
  simp only [exactList_listOf hex]
  have hnotneg : ¬ m < 0 := by omega
  have hlt : m.toNat < xs.length := by omega
  simp [hnotneg, List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD]

/-- `listInsertExact`'s position computation (`ins1`, `Objects/listobject.c:503-528`). -/
def listInsertAt (xs : List Val) (index : Int) (x : Val) : List Val :=
  let n : Int := xs.length
  let pos := if index < 0 then (if index + n < 0 then 0 else index + n) else index
  let pos := if pos > n then n else pos
  xs.insertIdx pos.toNat x

theorem listInsertAt_eq (xs : List Val) (x : Val) (ip : Int)
    (h0 : 0 ≤ ip) (h1 : ip ≤ xs.length) :
    listInsertAt xs ip x = xs.insertIdx ip.toNat x := by
  unfold listInsertAt
  have hnotneg : ¬ ip < 0 := by omega
  have hn : (xs.length : Int) = (xs.length : Nat) := rfl
  simp only [hnotneg, if_false]
  have hle : ¬ ip > (xs.length : Int) := by omega
  simp only [hle, if_false]

theorem listInsertExact_spec {w : World} {a : Val} {xs : List Val}
    (hex : ExactList w a xs) (x : Val) (index : Int) :
    ∃ (addr : Addr) (o : Obj),
      a = .obj addr ∧ addr < w.heap.size ∧ w.get addr = .val o ∧
      o.cls = B.list ∧ o.body = .list xs ∧
      listInsertExact a x index w =
        .ok () (w.setCell addr (.val { o with body := .list (listInsertAt xs index x) })) := by
  obtain ⟨addr, o, rfl, hsize, hget, hcls, hbody, _, _⟩ := hex
  refine ⟨addr, o, rfl, hsize, hget, hcls, hbody, ?_⟩
  unfold listInsertExact
  rw [M.bind_app, getW_app]
  simp only [hget, hbody]
  unfold modObj modW
  dsimp only
  simp [hget, listInsertAt]

theorem listInsertExact_eq {w : World} {addr : Addr} {o : Obj} {xs : List Val}
    (hsize : addr < w.heap.size) (hget : w.get addr = .val o) (hbody : o.body = .list xs)
    (x : Val) (index : Int) :
    listInsertExact (.obj addr) x index w =
      .ok () (w.setCell addr (.val { o with body := .list (listInsertAt xs index x) })) := by
  unfold listInsertExact
  rw [M.bind_app, getW_app]
  simp only [hget, hbody]
  unfold modObj modW
  dsimp only
  simp [hget, listInsertAt]

theorem listOf_setCell_same {w : World} {addr : Addr} {o : Obj} {xs : List Val}
    (hsize : addr < w.heap.size) (hget : w.get addr = .val o) :
    listOf (w.setCell addr (.val { o with body := .list xs })) (.obj addr) = some xs := by
  simp [listOf, payloadOf, get_setCell_same' w addr _ hsize]

/-- A list sorted by key: no later element's key is `<` an earlier one. -/
def ListSortedBy (lt : Val → Val → Bool) (k : Val → Val) (xs : List Val) : Prop :=
  ∀ i j : Nat, i < j → j < xs.length →
    lt (k (xs.getD j .none)) (k (xs.getD i .none)) = false

theorem listSortedBy_to_SortedBy (lt : Val → Val → Bool) (k : Val → Val) (xs : List Val)
    (S : Val → Prop) (hsw : StrictWeakOn S lt)
    (hSget : ∀ j : Nat, j < xs.length → S (k (xs.getD j .none)))
    (h : ListSortedBy lt k xs) :
    SortedBy lt k (fun m => xs.getD m.toNat .none) xs.length := by
  intro i j hi0 hij hj
  by_cases heq : i = j
  · subst heq
    exact hsw.irrefl _ (hSget i.toNat (by omega))
  · have hlt : i.toNat < j.toNat := by omega
    have hj' : j.toNat < xs.length := by omega
    exact h i.toNat j.toNat hlt hj'

theorem sorted_insertIdx (lt : Val → Val → Bool) (k : Val → Val) (xs : List Val) (x : Val)
    (ip : Nat) (hs : ListSortedBy lt k xs) (hip : ip ≤ xs.length)
    (hl : ∀ j : Nat, j < ip → lt (k x) (k (xs.getD j .none)) = false)
    (hr : ∀ j : Nat, ip ≤ j → j < xs.length → lt (k (xs.getD j .none)) (k x) = false) :
    ListSortedBy lt k (xs.insertIdx ip x) := by
  intro i j hij hj
  have hlen : (xs.insertIdx ip x).length = xs.length + 1 :=
    List.length_insertIdx_of_le_length hip x
  simp only [List.getD_eq_getElem?_getD]
  by_cases hji : j < ip
  · have hii : i < ip := by omega
    rw [List.getElem?_insertIdx_of_lt hji, List.getElem?_insertIdx_of_lt hii]
    have hj' : j < xs.length := by omega
    have h := hs i j hij hj'
    simpa [List.getD_eq_getElem?_getD] using h
  · by_cases hjeq : j = ip
    · subst j
      have hii : i < ip := by omega
      rw [List.getElem?_insertIdx_of_lt hii, List.getElem?_insertIdx_self]
      simp only [if_pos hip, Option.getD_some]
      have h := hl i hii
      simpa [List.getD_eq_getElem?_getD] using h
    · have hjgt : ip < j := by omega
      have hj1 : j - 1 < xs.length := by omega
      rw [List.getElem?_insertIdx_of_gt hjgt]
      by_cases hiip : i < ip
      · rw [List.getElem?_insertIdx_of_lt hiip]
        have h := hs i (j - 1) (by omega) hj1
        simpa [List.getD_eq_getElem?_getD] using h
      · by_cases hieq : i = ip
        · subst i
          rw [List.getElem?_insertIdx_self]
          simp only [if_pos hip, Option.getD_some]
          have h := hr (j - 1) (by omega) hj1
          simpa [List.getD_eq_getElem?_getD] using h
        · have hiigt : ip < i := by omega
          rw [List.getElem?_insertIdx_of_gt hiigt]
          have h := hs (i - 1) (j - 1) (by omega) hj1
          simpa [List.getD_eq_getElem?_getD] using h

/-- `insort_right` on an exact sorted list, for a comparison that is a strict weak order
on the values actually compared (`ProbeSet (k x) k get xs.length`) and any pure key: it
returns `None`, inserts exactly one element at the rightmost valid position: every
element before `ip` has `not (x < elem)` and every element from `ip` on has `x < elem`
(so elements equal to `x` lie before `ip`, and the list stays sorted by the key); the
result is a permutation of `x :: xs`. -/
def InsortRightList : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (a x key : Val) (xs : List Val) (w : World)
    (lt : Val → Val → Bool) (k : Val → Val),
    (∀ loc w', enterRec loc w' = .ok () w') →
    HonestLtOn w rt (ProbeSet (k x) k (fun m : Int => xs.getD m.toNat .none) xs.length) lt →
    KeyIsOn w rt (fun v => v = x ∨ KeyDomain (fun m : Int => xs.getD m.toNat .none) xs.length v) key k →
    StrictWeakOn (ProbeSet (k x) k (fun m : Int => xs.getD m.toNat .none) xs.length) lt →
    ExactList w a xs → (xs.length : Int) ≤ ssizeMax →
    ListSortedBy lt k xs →
    ∃ ip : Int, ∃ w' : World,
      insortRightImpl rt enterRec a x 0 (-1) key w = .ok .none w' ∧
      listOf w' a = some (xs.insertIdx ip.toNat x) ∧
      0 ≤ ip ∧ ip ≤ xs.length ∧
      (∀ j : Nat, j < ip.toNat → lt (k x) (k (xs.getD j .none)) = false) ∧
      (∀ j : Nat, ip.toNat ≤ j → j < xs.length → lt (k x) (k (xs.getD j .none)) = true) ∧
      ListSortedBy lt k (xs.insertIdx ip.toNat x) ∧
      (xs.insertIdx ip.toNat x).Perm (x :: xs)

theorem insortRightList_proven : InsortRightList := by
  intro rt enterRec a x key xs w lt k hrec hhon hkey hsw hex hlen hsorted
  obtain ⟨addr, o, rfl, hsize, hget, hcls, hbody, hsq, hsqLen⟩ := hex
  have hex' : ExactList w (.obj addr) xs :=
    ⟨addr, o, rfl, hsize, hget, hcls, hbody, hsq, hsqLen⟩
  let get : Int → Val := fun m => xs.getD m.toNat .none
  let S : Val → Prop := ProbeSet (k x) k get xs.length
  have hkeyGet : KeyIsOn w rt (KeyDomain get xs.length) key k :=
    keyIsOn_mono hkey (fun v hv => Or.inr hv)
  have hSgetNat : ∀ j : Nat, j < xs.length → S (k (xs.getD j .none)) := by
    intro j hj
    exact Or.inr ⟨(j : Int), by omega, by omega, rfl⟩
  have hord : SortedBy lt k get xs.length :=
    listSortedBy_to_SortedBy lt k xs S hsw hSgetNat hsorted
  have hprobe : SeqProbe rt (.obj addr) (.c .list) get xs.length w := by
    intro m hm0 hm1
    exact callSqItem_exactList rt hex' m hm0 hm1
  have hpart := bisectRightPartition_proven rt enterRec (.obj addr) (k x) key 0 (-1) xs.length
    lt k get (.c .list) w hrec hhon hkeyGet hsw hord
    (fun _ => pySequenceSize_exactList rt hex') (getSqItem_exactList hex') hprobe
    (by omega) (by simp) (by simp) hlen
  obtain ⟨ip, hip, hip0, hip1, hleft, hright⟩ := hpart
  simp only [if_pos rfl] at hip1 hleft hright
  have hsearch : internalBisectRight rt enterRec (.obj addr) (k x) 0 (-1) key w = .ok ip w := by
    simpa [bisectRightImpl] using hip
  have hins : insortRightImpl rt enterRec (.obj addr) x 0 (-1) key w =
      .ok .none (w.setCell addr (.val { o with body := .list (xs.insertIdx ip.toNat x) })) := by
    unfold insortRightImpl
    by_cases hnone : key.is .none = true
    · rw [if_pos hnone]
      rw [M.bind_app]
      have hsearch_x : internalBisectRight rt enterRec (.obj addr) x 0 (-1) key w = .ok ip w := by
        rw [← hkey.1 hnone x]
        exact hsearch
      rw [hsearch_x]
      dsimp only
      rw [M.bind_app, getW_app]
      dsimp only
      have htype : (typeOf w (.obj addr) == B.list) = true := by
        simp [exactList_typeOf hex']
      simp only [htype, if_pos]
      rw [M.bind_app, listInsertExact_eq hsize hget hbody x ip]
      rw [listInsertAt_eq xs x ip hip0 hip1]
      rfl
    · rw [if_neg hnone]
      rw [M.bind_app]
      have hf : key.is .none = false := Bool.eq_false_iff.mpr hnone
      have hkeycall : pyCallOneArg rt key x w = .ok (k x) w := by
        simpa [pyCallOneArg] using hkey.2 hf x (Or.inl rfl)
      rw [hkeycall]
      dsimp only
      rw [M.bind_app, hsearch]
      dsimp only
      rw [M.bind_app, getW_app]
      dsimp only
      have htype : (typeOf w (.obj addr) == B.list) = true := by
        simp [exactList_typeOf hex']
      simp only [htype, if_pos]
      rw [M.bind_app, listInsertExact_eq hsize hget hbody x ip]
      rw [listInsertAt_eq xs x ip hip0 hip1]
      rfl
  have hipNat : ip.toNat ≤ xs.length := by omega
  have hpartL : ∀ j : Nat, j < ip.toNat → lt (k x) (k (xs.getD j .none)) = false := by
    intro j hj
    have h := hleft (j : Int) (by omega) (by omega) (by omega)
    simpa [get] using h
  have hpartR : ∀ j : Nat, ip.toNat ≤ j → j < xs.length →
      lt (k x) (k (xs.getD j .none)) = true := by
    intro j hj1 hj2
    have h := hright (j : Int) (by omega) (by omega) (by omega)
    simpa [get] using h
  have hl : ∀ j : Nat, j < ip.toNat → lt (k x) (k (xs.getD j .none)) = false := hpartL
  have hr : ∀ j : Nat, ip.toNat ≤ j → j < xs.length →
      lt (k (xs.getD j .none)) (k x) = false := by
    intro j hj1 hj2
    cases h : lt (k (xs.getD j .none)) (k x) with
    | false => rfl
    | true =>
      have htrue : lt (k x) (k (get (j : Int))) = true :=
        hright (j : Int) (by omega) (by omega) (by omega)
      have hgetj : get (j : Int) = xs.getD j .none := rfl
      rw [hgetj] at htrue
      have hSx : S (k x) := Or.inl rfl
      have hSe : S (k (xs.getD j .none)) := hSgetNat j hj2
      have := hsw.trans (k x) (k (xs.getD j .none)) (k x) hSx hSe hSx htrue h
      rw [hsw.irrefl (k x) hSx] at this
      cases this
  have hsorted' := sorted_insertIdx lt k xs x ip.toNat hsorted hipNat hl hr
  have hperm := List.perm_insertIdx x xs hipNat
  refine ⟨ip, w.setCell addr (.val { o with body := .list (xs.insertIdx ip.toNat x) }),
    hins, ?_, hip0, hip1, hpartL, hpartR, hsorted', hperm⟩
  exact listOf_setCell_same hsize hget

/-- `insort_left` on an exact sorted list, over the values actually compared
(`ProbeSet (k x) k get xs.length`): it returns `None`, inserts exactly one element at the
leftmost valid position: every element before `ip` has `elem < x` and every element from
`ip` on has `not (elem < x)` (so elements equal to `x` lie from `ip` on), the list stays
sorted by the key, and the result is a permutation of `x :: xs`. -/
def InsortLeftList : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (a x key : Val) (xs : List Val) (w : World)
    (lt : Val → Val → Bool) (k : Val → Val),
    (∀ loc w', enterRec loc w' = .ok () w') →
    HonestLtOn w rt (ProbeSet (k x) k (fun m : Int => xs.getD m.toNat .none) xs.length) lt →
    KeyIsOn w rt (fun v => v = x ∨ KeyDomain (fun m : Int => xs.getD m.toNat .none) xs.length v) key k →
    StrictWeakOn (ProbeSet (k x) k (fun m : Int => xs.getD m.toNat .none) xs.length) lt →
    ExactList w a xs → (xs.length : Int) ≤ ssizeMax →
    ListSortedBy lt k xs →
    ∃ ip : Int, ∃ w' : World,
      insortLeftImpl rt enterRec a x 0 (-1) key w = .ok .none w' ∧
      listOf w' a = some (xs.insertIdx ip.toNat x) ∧
      0 ≤ ip ∧ ip ≤ xs.length ∧
      (∀ j : Nat, j < ip.toNat → lt (k (xs.getD j .none)) (k x) = true) ∧
      (∀ j : Nat, ip.toNat ≤ j → j < xs.length → lt (k (xs.getD j .none)) (k x) = false) ∧
      ListSortedBy lt k (xs.insertIdx ip.toNat x) ∧
      (xs.insertIdx ip.toNat x).Perm (x :: xs)

theorem insortLeftList_proven : InsortLeftList := by
  intro rt enterRec a x key xs w lt k hrec hhon hkey hsw hex hlen hsorted
  obtain ⟨addr, o, rfl, hsize, hget, hcls, hbody, hsq, hsqLen⟩ := hex
  have hex' : ExactList w (.obj addr) xs :=
    ⟨addr, o, rfl, hsize, hget, hcls, hbody, hsq, hsqLen⟩
  let get : Int → Val := fun m => xs.getD m.toNat .none
  let S : Val → Prop := ProbeSet (k x) k get xs.length
  have hkeyGet : KeyIsOn w rt (KeyDomain get xs.length) key k :=
    keyIsOn_mono hkey (fun v hv => Or.inr hv)
  have hSgetNat : ∀ j : Nat, j < xs.length → S (k (xs.getD j .none)) := by
    intro j hj
    exact Or.inr ⟨(j : Int), by omega, by omega, rfl⟩
  have hord : SortedBy lt k get xs.length :=
    listSortedBy_to_SortedBy lt k xs S hsw hSgetNat hsorted
  have hprobe : SeqProbe rt (.obj addr) (.c .list) get xs.length w := by
    intro m hm0 hm1
    exact callSqItem_exactList rt hex' m hm0 hm1
  have hpart := bisectLeftPartition_proven rt enterRec (.obj addr) (k x) key 0 (-1) xs.length
    lt k get (.c .list) w hrec hhon hkeyGet hsw hord
    (fun _ => pySequenceSize_exactList rt hex') (getSqItem_exactList hex') hprobe
    (by omega) (by simp) (by simp) hlen
  obtain ⟨ip, hip, hip0, hip1, hleft, hright⟩ := hpart
  simp only [if_pos rfl] at hip1 hleft hright
  have hsearch : internalBisectLeft rt enterRec (.obj addr) (k x) 0 (-1) key w = .ok ip w := by
    simpa [bisectLeftImpl] using hip
  have hins : insortLeftImpl rt enterRec (.obj addr) x 0 (-1) key w =
      .ok .none (w.setCell addr (.val { o with body := .list (xs.insertIdx ip.toNat x) })) := by
    unfold insortLeftImpl
    by_cases hnone : key.is .none = true
    · rw [if_pos hnone]
      rw [M.bind_app]
      have hsearch_x : internalBisectLeft rt enterRec (.obj addr) x 0 (-1) key w = .ok ip w := by
        rw [← hkey.1 hnone x]
        exact hsearch
      rw [hsearch_x]
      dsimp only
      rw [M.bind_app, getW_app]
      dsimp only
      have htype : (typeOf w (.obj addr) == B.list) = true := by
        simp [exactList_typeOf hex']
      simp only [htype, if_pos]
      rw [M.bind_app, listInsertExact_eq hsize hget hbody x ip]
      rw [listInsertAt_eq xs x ip hip0 hip1]
      rfl
    · rw [if_neg hnone]
      rw [M.bind_app]
      have hf : key.is .none = false := Bool.eq_false_iff.mpr hnone
      have hkeycall : pyCallOneArg rt key x w = .ok (k x) w := by
        simpa [pyCallOneArg] using hkey.2 hf x (Or.inl rfl)
      rw [hkeycall]
      dsimp only
      rw [M.bind_app, hsearch]
      dsimp only
      rw [M.bind_app, getW_app]
      dsimp only
      have htype : (typeOf w (.obj addr) == B.list) = true := by
        simp [exactList_typeOf hex']
      simp only [htype, if_pos]
      rw [M.bind_app, listInsertExact_eq hsize hget hbody x ip]
      rw [listInsertAt_eq xs x ip hip0 hip1]
      rfl
  have hipNat : ip.toNat ≤ xs.length := by omega
  have hpartL : ∀ j : Nat, j < ip.toNat → lt (k (xs.getD j .none)) (k x) = true := by
    intro j hj
    have h := hleft (j : Int) (by omega) (by omega) (by omega)
    simpa [get] using h
  have hpartR : ∀ j : Nat, ip.toNat ≤ j → j < xs.length →
      lt (k (xs.getD j .none)) (k x) = false := by
    intro j hj1 hj2
    have h := hright (j : Int) (by omega) (by omega) (by omega)
    simpa [get] using h
  have hl : ∀ j : Nat, j < ip.toNat → lt (k x) (k (xs.getD j .none)) = false := by
    intro j hj
    cases h : lt (k x) (k (xs.getD j .none)) with
    | false => rfl
    | true =>
      have htrue : lt (k (get (j : Int))) (k x) = true :=
        hleft (j : Int) (by omega) (by omega) (by omega)
      have hgetj : get (j : Int) = xs.getD j .none := rfl
      rw [hgetj] at htrue
      have hSx : S (k x) := Or.inl rfl
      have hSe : S (k (xs.getD j .none)) := hSgetNat j (by omega)
      have := hsw.trans (k (xs.getD j .none)) (k x) (k (xs.getD j .none)) hSe hSx hSe htrue h
      rw [hsw.irrefl (k (xs.getD j .none)) hSe] at this
      cases this
  have hr : ∀ j : Nat, ip.toNat ≤ j → j < xs.length →
      lt (k (xs.getD j .none)) (k x) = false := hpartR
  have hsorted' := sorted_insertIdx lt k xs x ip.toNat hsorted hipNat hl hr
  have hperm := List.perm_insertIdx x xs hipNat
  refine ⟨ip, w.setCell addr (.val { o with body := .list (xs.insertIdx ip.toNat x) }),
    hins, ?_, hip0, hip1, hpartL, hpartR, hsorted', hperm⟩
  exact listOf_setCell_same hsize hget

/-- Exact-list `insort_right` with explicit bounds `lo`, `hi`: for any `0 ≤ lo ≤ hi ≤ len(xs)`
and a sorted list (comparison a strict weak order on `ProbeSet (k x) k get xs.length`), it
returns `None`, inserts at `ip ∈ [lo, hi]` with the `bisect_right` partition on `[lo, hi]`
(so elements equal to `x` inside the range lie before `ip`), and the result is a
permutation of `x :: xs`. Global sortedness is not claimed outside the full range (see
`InsortRightList`). -/
def InsortRightBounds : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (a x key : Val) (xs : List Val) (w : World)
    (lt : Val → Val → Bool) (k : Val → Val) (lo hi : Int),
    (∀ loc w', enterRec loc w' = .ok () w') →
    HonestLtOn w rt (ProbeSet (k x) k (fun m : Int => xs.getD m.toNat .none) xs.length) lt →
    KeyIsOn w rt (fun v => v = x ∨ KeyDomain (fun m : Int => xs.getD m.toNat .none) xs.length v) key k →
    StrictWeakOn (ProbeSet (k x) k (fun m : Int => xs.getD m.toNat .none) xs.length) lt →
    ExactList w a xs → 0 ≤ lo → lo ≤ hi → hi ≤ xs.length →
    (xs.length : Int) ≤ ssizeMax → ListSortedBy lt k xs →
    ∃ ip : Int, ∃ w' : World,
      insortRightImpl rt enterRec a x lo hi key w = .ok .none w' ∧
      listOf w' a = some (xs.insertIdx ip.toNat x) ∧
      lo ≤ ip ∧ ip ≤ hi ∧
      (∀ j : Nat, lo ≤ (j : Int) → (j : Int) < ip → j < xs.length →
        lt (k x) (k (xs.getD j .none)) = false) ∧
      (∀ j : Nat, ip ≤ (j : Int) → (j : Int) < hi → j < xs.length →
        lt (k x) (k (xs.getD j .none)) = true) ∧
      (xs.insertIdx ip.toNat x).Perm (x :: xs)

theorem insortRightBounds_proven : InsortRightBounds := by
  intro rt enterRec a x key xs w lt k lo hi hrec hhon hkey hsw hex hlo hle hhi hlen hsorted
  obtain ⟨addr, o, rfl, hsize, hget, hcls, hbody, hsq, hsqLen⟩ := hex
  have hex' : ExactList w (.obj addr) xs :=
    ⟨addr, o, rfl, hsize, hget, hcls, hbody, hsq, hsqLen⟩
  let get : Int → Val := fun m => xs.getD m.toNat .none
  let S : Val → Prop := ProbeSet (k x) k get xs.length
  have hkeyGet : KeyIsOn w rt (KeyDomain get xs.length) key k :=
    keyIsOn_mono hkey (fun v hv => Or.inr hv)
  have hSgetNat : ∀ j : Nat, j < xs.length → S (k (xs.getD j .none)) := by
    intro j hj
    exact Or.inr ⟨(j : Int), by omega, by omega, rfl⟩
  have hord : SortedBy lt k get xs.length :=
    listSortedBy_to_SortedBy lt k xs S hsw hSgetNat hsorted
  have hprobe : SeqProbe rt (.obj addr) (.c .list) get xs.length w := by
    intro m hm0 hm1
    exact callSqItem_exactList rt hex' m hm0 hm1
  have hhiEff : (if hi = -1 then (xs.length : Int) else hi) = hi := by
    rw [if_neg (by omega)]
  have hpart := bisectRightPartition_proven rt enterRec (.obj addr) (k x) key lo hi xs.length
    lt k get (.c .list) w hrec hhon hkeyGet hsw hord
    (fun _ => pySequenceSize_exactList rt hex') (getSqItem_exactList hex') hprobe
    hlo (by simpa [hhiEff] using hle) (by simpa [hhiEff] using hhi) hlen
  obtain ⟨ip, hip, hip0, hip1, hleft, hright⟩ := hpart
  have hip1' : ip ≤ hi := by simpa [hhiEff] using hip1
  have hsearch : internalBisectRight rt enterRec (.obj addr) (k x) lo hi key w = .ok ip w := by
    simpa [bisectRightImpl] using hip
  have hins : insortRightImpl rt enterRec (.obj addr) x lo hi key w =
      .ok .none (w.setCell addr (.val { o with body := .list (xs.insertIdx ip.toNat x) })) := by
    unfold insortRightImpl
    by_cases hnone : key.is .none = true
    · rw [if_pos hnone]
      rw [M.bind_app]
      have hsearch_x : internalBisectRight rt enterRec (.obj addr) x lo hi key w = .ok ip w := by
        rw [← hkey.1 hnone x]; exact hsearch
      rw [hsearch_x]; dsimp only
      rw [M.bind_app, getW_app]; dsimp only
      have htype : (typeOf w (.obj addr) == B.list) = true := by simp [exactList_typeOf hex']
      simp only [htype, if_pos]
      rw [M.bind_app, listInsertExact_eq hsize hget hbody x ip]
      have h0ip : 0 ≤ ip := by omega
      have hlenip : ip ≤ xs.length := by omega
      rw [listInsertAt_eq xs x ip h0ip hlenip]
      rfl
    · rw [if_neg hnone]
      rw [M.bind_app]
      have hf : key.is .none = false := Bool.eq_false_iff.mpr hnone
      have hkeycall : pyCallOneArg rt key x w = .ok (k x) w := by
        simpa [pyCallOneArg] using hkey.2 hf x (Or.inl rfl)
      rw [hkeycall]; dsimp only
      rw [M.bind_app, hsearch]; dsimp only
      rw [M.bind_app, getW_app]; dsimp only
      have htype : (typeOf w (.obj addr) == B.list) = true := by simp [exactList_typeOf hex']
      simp only [htype, if_pos]
      rw [M.bind_app, listInsertExact_eq hsize hget hbody x ip]
      have h0ip : 0 ≤ ip := by omega
      have hlenip : ip ≤ xs.length := by omega
      rw [listInsertAt_eq xs x ip h0ip hlenip]
      rfl
  have hpartL : ∀ j : Nat, lo ≤ (j : Int) → (j : Int) < ip → j < xs.length →
      lt (k x) (k (xs.getD j .none)) = false := by
    intro j hj0 hj1 hj2
    have h := hleft (j : Int) hj0 hj1 (by omega : (j : Int) < (xs.length : Int))
    simpa [get] using h
  have hpartR : ∀ j : Nat, ip ≤ (j : Int) → (j : Int) < hi → j < xs.length →
      lt (k x) (k (xs.getD j .none)) = true := by
    intro j hj0 hj1 hj2
    have h := hright (j : Int) hj0 (by simpa [hhiEff] using hj1) (by omega : (j : Int) < (xs.length : Int))
    simpa [get] using h
  have hperm := List.perm_insertIdx x xs (by omega : ip.toNat ≤ xs.length)
  refine ⟨ip, w.setCell addr (.val { o with body := .list (xs.insertIdx ip.toNat x) }),
    hins, ?_, hip0, hip1', hpartL, hpartR, hperm⟩
  exact listOf_setCell_same hsize hget

/-- Exact-list `insort_left` with explicit bounds `lo`, `hi`, over the values actually
compared (`ProbeSet (k x) k get xs.length`): it returns `None`, inserts at `ip ∈ [lo, hi]`
with the `bisect_left` partition on `[lo, hi]` (elements equal to `x` inside the range lie
from `ip` on), and the result is a permutation of `x :: xs`. -/
def InsortLeftBounds : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (a x key : Val) (xs : List Val) (w : World)
    (lt : Val → Val → Bool) (k : Val → Val) (lo hi : Int),
    (∀ loc w', enterRec loc w' = .ok () w') →
    HonestLtOn w rt (ProbeSet (k x) k (fun m : Int => xs.getD m.toNat .none) xs.length) lt →
    KeyIsOn w rt (fun v => v = x ∨ KeyDomain (fun m : Int => xs.getD m.toNat .none) xs.length v) key k →
    StrictWeakOn (ProbeSet (k x) k (fun m : Int => xs.getD m.toNat .none) xs.length) lt →
    ExactList w a xs → 0 ≤ lo → lo ≤ hi → hi ≤ xs.length →
    (xs.length : Int) ≤ ssizeMax → ListSortedBy lt k xs →
    ∃ ip : Int, ∃ w' : World,
      insortLeftImpl rt enterRec a x lo hi key w = .ok .none w' ∧
      listOf w' a = some (xs.insertIdx ip.toNat x) ∧
      lo ≤ ip ∧ ip ≤ hi ∧
      (∀ j : Nat, lo ≤ (j : Int) → (j : Int) < ip → j < xs.length →
        lt (k (xs.getD j .none)) (k x) = true) ∧
      (∀ j : Nat, ip ≤ (j : Int) → (j : Int) < hi → j < xs.length →
        lt (k (xs.getD j .none)) (k x) = false) ∧
      (xs.insertIdx ip.toNat x).Perm (x :: xs)

theorem insortLeftBounds_proven : InsortLeftBounds := by
  intro rt enterRec a x key xs w lt k lo hi hrec hhon hkey hsw hex hlo hle hhi hlen hsorted
  obtain ⟨addr, o, rfl, hsize, hget, hcls, hbody, hsq, hsqLen⟩ := hex
  have hex' : ExactList w (.obj addr) xs :=
    ⟨addr, o, rfl, hsize, hget, hcls, hbody, hsq, hsqLen⟩
  let get : Int → Val := fun m => xs.getD m.toNat .none
  let S : Val → Prop := ProbeSet (k x) k get xs.length
  have hkeyGet : KeyIsOn w rt (KeyDomain get xs.length) key k :=
    keyIsOn_mono hkey (fun v hv => Or.inr hv)
  have hSgetNat : ∀ j : Nat, j < xs.length → S (k (xs.getD j .none)) := by
    intro j hj
    exact Or.inr ⟨(j : Int), by omega, by omega, rfl⟩
  have hord : SortedBy lt k get xs.length :=
    listSortedBy_to_SortedBy lt k xs S hsw hSgetNat hsorted
  have hprobe : SeqProbe rt (.obj addr) (.c .list) get xs.length w := by
    intro m hm0 hm1
    exact callSqItem_exactList rt hex' m hm0 hm1
  have hhiEff : (if hi = -1 then (xs.length : Int) else hi) = hi := by
    rw [if_neg (by omega)]
  have hpart := bisectLeftPartition_proven rt enterRec (.obj addr) (k x) key lo hi xs.length
    lt k get (.c .list) w hrec hhon hkeyGet hsw hord
    (fun _ => pySequenceSize_exactList rt hex') (getSqItem_exactList hex') hprobe
    hlo (by simpa [hhiEff] using hle) (by simpa [hhiEff] using hhi) hlen
  obtain ⟨ip, hip, hip0, hip1, hleft, hright⟩ := hpart
  have hip1' : ip ≤ hi := by simpa [hhiEff] using hip1
  have hsearch : internalBisectLeft rt enterRec (.obj addr) (k x) lo hi key w = .ok ip w := by
    simpa [bisectLeftImpl] using hip
  have hins : insortLeftImpl rt enterRec (.obj addr) x lo hi key w =
      .ok .none (w.setCell addr (.val { o with body := .list (xs.insertIdx ip.toNat x) })) := by
    unfold insortLeftImpl
    by_cases hnone : key.is .none = true
    · rw [if_pos hnone]
      rw [M.bind_app]
      have hsearch_x : internalBisectLeft rt enterRec (.obj addr) x lo hi key w = .ok ip w := by
        rw [← hkey.1 hnone x]; exact hsearch
      rw [hsearch_x]; dsimp only
      rw [M.bind_app, getW_app]; dsimp only
      have htype : (typeOf w (.obj addr) == B.list) = true := by simp [exactList_typeOf hex']
      simp only [htype, if_pos]
      rw [M.bind_app, listInsertExact_eq hsize hget hbody x ip]
      have h0ip : 0 ≤ ip := by omega
      have hlenip : ip ≤ xs.length := by omega
      rw [listInsertAt_eq xs x ip h0ip hlenip]
      rfl
    · rw [if_neg hnone]
      rw [M.bind_app]
      have hf : key.is .none = false := Bool.eq_false_iff.mpr hnone
      have hkeycall : pyCallOneArg rt key x w = .ok (k x) w := by
        simpa [pyCallOneArg] using hkey.2 hf x (Or.inl rfl)
      rw [hkeycall]; dsimp only
      rw [M.bind_app, hsearch]; dsimp only
      rw [M.bind_app, getW_app]; dsimp only
      have htype : (typeOf w (.obj addr) == B.list) = true := by simp [exactList_typeOf hex']
      simp only [htype, if_pos]
      rw [M.bind_app, listInsertExact_eq hsize hget hbody x ip]
      have h0ip : 0 ≤ ip := by omega
      have hlenip : ip ≤ xs.length := by omega
      rw [listInsertAt_eq xs x ip h0ip hlenip]
      rfl
  have hpartL : ∀ j : Nat, lo ≤ (j : Int) → (j : Int) < ip → j < xs.length →
      lt (k (xs.getD j .none)) (k x) = true := by
    intro j hj0 hj1 hj2
    have h := hleft (j : Int) hj0 hj1 (by omega : (j : Int) < (xs.length : Int))
    simpa [get] using h
  have hpartR : ∀ j : Nat, ip ≤ (j : Int) → (j : Int) < hi → j < xs.length →
      lt (k (xs.getD j .none)) (k x) = false := by
    intro j hj0 hj1 hj2
    have h := hright (j : Int) hj0 (by simpa [hhiEff] using hj1) (by omega : (j : Int) < (xs.length : Int))
    simpa [get] using h
  have hperm := List.perm_insertIdx x xs (by omega : ip.toNat ≤ xs.length)
  refine ⟨ip, w.setCell addr (.val { o with body := .list (xs.insertIdx ip.toNat x) }),
    hins, ?_, hip0, hip1', hpartL, hpartR, hperm⟩
  exact listOf_setCell_same hsize hget

/-- The tail of both `insort` bodies after the search index `index`: on a non-exact target
(`typeOf w a ≠ B.list`) `callMethodInsert` runs and its outcome is the body's outcome (the
returned value on success is `None`; an exception propagates). -/
def InsortTail (rt : Rt) (a x : Val) (index : Int) (w : World) (res : R Val) : Prop :=
  match callMethodInsert rt a index x w with
  | .ok () w' => res = .ok .none w'
  | .err e w' => res = .err e w'

/-- The non-exact branch of `insort_right` and `insort_left`
(`Modules/_bisectmodule.c:221-227`, `:402-408`): when the type check `PyList_CheckExact(a)`
after the search finds a non-list (`typeOf w1 a ≠ B.list`), the body calls `a.insert(ip, x)`
with the search's `ip` and `x`; the result is `None` when the call succeeds, the call's
exception when it raises, and a raising `key(x)` propagates before the search. -/
def InsortNonExact : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (a x key : Val) (lo hi : Int) (w : World),
    (key.is .none = true →
      (∀ ip w1, internalBisectRight rt enterRec a x lo hi key w = .ok ip w1 →
        typeOf w1 a ≠ B.list →
        InsortTail rt a x ip w1 (insortRightImpl rt enterRec a x lo hi key w)) ∧
      (∀ ip w1, internalBisectLeft rt enterRec a x lo hi key w = .ok ip w1 →
        typeOf w1 a ≠ B.list →
        InsortTail rt a x ip w1 (insortLeftImpl rt enterRec a x lo hi key w))) ∧
    (key.is .none = false →
      (∀ kx w1, pyCallOneArg rt key x w = .ok kx w1 →
        (∀ ip w2, internalBisectRight rt enterRec a kx lo hi key w1 = .ok ip w2 →
          typeOf w2 a ≠ B.list →
          InsortTail rt a x ip w2 (insortRightImpl rt enterRec a x lo hi key w)) ∧
        (∀ ip w2, internalBisectLeft rt enterRec a kx lo hi key w1 = .ok ip w2 →
          typeOf w2 a ≠ B.list →
          InsortTail rt a x ip w2 (insortLeftImpl rt enterRec a x lo hi key w))) ∧
      (∀ e w1, pyCallOneArg rt key x w = .err e w1 →
        insortRightImpl rt enterRec a x lo hi key w = .err e w1 ∧
        insortLeftImpl rt enterRec a x lo hi key w = .err e w1))

theorem insortNonExact_proven : InsortNonExact := by
  intro rt enterRec a x key lo hi w
  refine ⟨?_, ?_⟩
  · intro hnone
    refine ⟨?_, ?_⟩
    · intro ip w1 hsearch hne
      have hbeq : (typeOf w1 a == B.list) = false := by
        by_cases h : (typeOf w1 a == B.list) = true
        · exact absurd (eq_of_beq h) hne
        · exact Bool.eq_false_iff.mpr h
      unfold InsortTail insortRightImpl
      rw [if_pos hnone]
      rw [M.bind_app, hsearch]
      dsimp only
      rw [M.bind_app, getW_app]
      dsimp only
      simp only [hbeq, Bool.false_eq_true, ite_false]
      cases hci : (callMethodInsert rt a ip x) w1 with
      | ok u w2 => simp [M.bind_app, hci]
      | err e w2 => simp [M.bind_app, hci]
    · intro ip w1 hsearch hne
      have hbeq : (typeOf w1 a == B.list) = false := by
        by_cases h : (typeOf w1 a == B.list) = true
        · exact absurd (eq_of_beq h) hne
        · exact Bool.eq_false_iff.mpr h
      unfold InsortTail insortLeftImpl
      rw [if_pos hnone]
      rw [M.bind_app, hsearch]
      dsimp only
      rw [M.bind_app, getW_app]
      dsimp only
      simp only [hbeq, Bool.false_eq_true, ite_false]
      cases hci : (callMethodInsert rt a ip x) w1 with
      | ok u w2 => simp [M.bind_app, hci]
      | err e w2 => simp [M.bind_app, hci]
  · intro hf
    have hfalse : ¬ (key.is .none = true) := by simp [hf]
    refine ⟨?_, ?_⟩
    · intro kx w1 hkey
      refine ⟨?_, ?_⟩
      · intro ip w2 hsearch hne
        have hbeq : (typeOf w2 a == B.list) = false := by
          by_cases h : (typeOf w2 a == B.list) = true
          · exact absurd (eq_of_beq h) hne
          · exact Bool.eq_false_iff.mpr h
        unfold InsortTail insortRightImpl
        rw [if_neg hfalse]
        rw [M.bind_app, hkey]
        dsimp only
        rw [M.bind_app, hsearch]
        dsimp only
        rw [M.bind_app, getW_app]
        dsimp only
        simp only [hbeq, Bool.false_eq_true, ite_false]
        cases hci : (callMethodInsert rt a ip x) w2 with
        | ok u w3 => simp [M.bind_app, hci]
        | err e w3 => simp [M.bind_app, hci]
      · intro ip w2 hsearch hne
        have hbeq : (typeOf w2 a == B.list) = false := by
          by_cases h : (typeOf w2 a == B.list) = true
          · exact absurd (eq_of_beq h) hne
          · exact Bool.eq_false_iff.mpr h
        unfold InsortTail insortLeftImpl
        rw [if_neg hfalse]
        rw [M.bind_app, hkey]
        dsimp only
        rw [M.bind_app, hsearch]
        dsimp only
        rw [M.bind_app, getW_app]
        dsimp only
        simp only [hbeq, Bool.false_eq_true, ite_false]
        cases hci : (callMethodInsert rt a ip x) w2 with
        | ok u w3 => simp [M.bind_app, hci]
        | err e w3 => simp [M.bind_app, hci]
    · intro e w1 hkey
      constructor
      · unfold insortRightImpl
        rw [if_neg hfalse]
        rw [M.bind_app, hkey]
      · unfold insortLeftImpl
        rw [if_neg hfalse]
        rw [M.bind_app, hkey]

/-! ## Failure paths -/

theorem internalBisectRight_getSqItem_err
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val) (lo hi n : Int)
    (w w' : World) (e : PyErr)
    (hsize : hi = -1 → pySequenceSize rt list w = .ok n w)
    (hget : getSqItem list w = .err e w') :
    internalBisectRight rt enterRec list item lo hi key w = .err e w' := by
  unfold internalBisectRight
  by_cases hh : hi = -1
  · have hbeq : (hi == -1) = true := by simp [hh]
    simp only [hbeq, if_pos, M.bind_app]
    rw [hsize hh]; dsimp only; rw [hget]
  · have hbeq : (hi == -1) = false := by simp [hh]
    have hnot : ¬ ((hi == -1) = true) := by simp [hbeq]
    rw [if_neg hnot]
    rw [M.bind_app, M.pure_app]; dsimp only
    rw [M.bind_app, hget]

theorem internalBisectLeft_getSqItem_err
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val) (lo hi n : Int)
    (w w' : World) (e : PyErr)
    (hsize : hi = -1 → pySequenceSize rt list w = .ok n w)
    (hget : getSqItem list w = .err e w') :
    internalBisectLeft rt enterRec list item lo hi key w = .err e w' := by
  unfold internalBisectLeft
  by_cases hh : hi = -1
  · have hbeq : (hi == -1) = true := by simp [hh]
    simp only [hbeq, if_pos, M.bind_app]
    rw [hsize hh]; dsimp only; rw [hget]
  · have hbeq : (hi == -1) = false := by simp [hh]
    have hnot : ¬ ((hi == -1) = true) := by simp [hbeq]
    rw [if_neg hnot]
    rw [M.bind_app, M.pure_app]; dsimp only
    rw [M.bind_app, hget]

theorem internalBisectRight_enterRec_err
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val) (lo hi n : Int)
    (w w' : World) (sqItem : SlotFn) (e : PyErr)
    (hsize : hi = -1 → pySequenceSize rt list w = .ok n w)
    (hget : getSqItem list w = .ok sqItem w)
    (hrec : enterRec " in _bisect.bisect_right" w = .err e w') :
    internalBisectRight rt enterRec list item lo hi key w = .err e w' := by
  unfold internalBisectRight
  by_cases hh : hi = -1
  · have hbeq : (hi == -1) = true := by simp [hh]
    simp only [hbeq, if_pos, M.bind_app]
    rw [hsize hh]; dsimp only; rw [hget]; dsimp only
    rw [hrec]
  · have hbeq : (hi == -1) = false := by simp [hh]
    have hnot : ¬ ((hi == -1) = true) := by simp [hbeq]
    rw [if_neg hnot]
    rw [M.bind_app, M.pure_app]; dsimp only
    rw [M.bind_app, hget]; dsimp only
    rw [M.bind_app, hrec]

theorem internalBisectLeft_enterRec_err
    (rt : Rt) (enterRec : String → M Unit) (list item key : Val) (lo hi n : Int)
    (w w' : World) (sqItem : SlotFn) (e : PyErr)
    (hsize : hi = -1 → pySequenceSize rt list w = .ok n w)
    (hget : getSqItem list w = .ok sqItem w)
    (hrec : enterRec " in _bisect.bisect_left" w = .err e w') :
    internalBisectLeft rt enterRec list item lo hi key w = .err e w' := by
  unfold internalBisectLeft
  by_cases hh : hi = -1
  · have hbeq : (hi == -1) = true := by simp [hh]
    simp only [hbeq, if_pos, M.bind_app]
    rw [hsize hh]; dsimp only; rw [hget]; dsimp only
    rw [hrec]
  · have hbeq : (hi == -1) = false := by simp [hh]
    have hnot : ¬ ((hi == -1) = true) := by simp [hbeq]
    rw [if_neg hnot]
    rw [M.bind_app, M.pure_app]; dsimp only
    rw [M.bind_app, hget]; dsimp only
    rw [M.bind_app, hrec]

/-- Failure paths of `_bisectmodule.c`: a `PySequence_Size` failure with `hi = -1`
(`BisectHiMinusOne`), a `get_sq_item` failure, a `Py_EnterRecursiveCall` failure, a
key-call failure in `insort`, and a failed search inside the `insort` bodies (`if (index
< 0) return NULL`, :215-216 and :397-398) all propagate the exception unchanged with the
world the callback left, before any insertion. -/
def BisectFailure : Prop :=
  ∀ (rt : Rt) (enterRec : String → M Unit) (list item key : Val) (lo hi n : Int)
    (w w' : World),
    (∀ e, (hi = -1 → pySequenceSize rt list w = .ok n w) →
      getSqItem list w = .err e w' →
      bisectRightImpl rt enterRec list item lo hi key w = .err e w' ∧
      bisectLeftImpl rt enterRec list item lo hi key w = .err e w') ∧
    (∀ sqItem e, (hi = -1 → pySequenceSize rt list w = .ok n w) →
      getSqItem list w = .ok sqItem w →
      enterRec " in _bisect.bisect_right" w = .err e w' →
      internalBisectRight rt enterRec list item lo hi key w = .err e w') ∧
    (∀ sqItem e, (hi = -1 → pySequenceSize rt list w = .ok n w) →
      getSqItem list w = .ok sqItem w →
      enterRec " in _bisect.bisect_left" w = .err e w' →
      internalBisectLeft rt enterRec list item lo hi key w = .err e w') ∧
    (∀ e x, key.is .none = false → pyCallOneArg rt key x w = .err e w' →
      insortRightImpl rt enterRec list x lo hi key w = .err e w' ∧
      insortLeftImpl rt enterRec list x lo hi key w = .err e w') ∧
    (∀ x e, key.is .none = true →
      internalBisectRight rt enterRec list x lo hi key w = .err e w' →
      insortRightImpl rt enterRec list x lo hi key w = .err e w') ∧
    (∀ x e, key.is .none = true →
      internalBisectLeft rt enterRec list x lo hi key w = .err e w' →
      insortLeftImpl rt enterRec list x lo hi key w = .err e w') ∧
    (∀ x kx w1 e, key.is .none = false → pyCallOneArg rt key x w = .ok kx w1 →
      internalBisectRight rt enterRec list kx lo hi key w1 = .err e w' →
      insortRightImpl rt enterRec list x lo hi key w = .err e w') ∧
    (∀ x kx w1 e, key.is .none = false → pyCallOneArg rt key x w = .ok kx w1 →
      internalBisectLeft rt enterRec list kx lo hi key w1 = .err e w' →
      insortLeftImpl rt enterRec list x lo hi key w = .err e w')

theorem bisectFailure_proven : BisectFailure := by
  intro rt enterRec list item key lo hi n w w'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e hsize hget
    exact ⟨by rw [bisectRightImpl]; exact internalBisectRight_getSqItem_err rt enterRec list item key lo hi n w w' e hsize hget,
      by rw [bisectLeftImpl]; exact internalBisectLeft_getSqItem_err rt enterRec list item key lo hi n w w' e hsize hget⟩
  · intro sqItem e hsize hget hrec
    exact internalBisectRight_enterRec_err rt enterRec list item key lo hi n w w' sqItem e hsize hget hrec
  · intro sqItem e hsize hget hrec
    exact internalBisectLeft_enterRec_err rt enterRec list item key lo hi n w w' sqItem e hsize hget hrec
  · intro e x hnone hkeycall
    have hnot : ¬ (key.is .none = true) := by simp [hnone]
    constructor
    · unfold insortRightImpl
      rw [if_neg hnot]
      rw [M.bind_app, hkeycall]
    · unfold insortLeftImpl
      rw [if_neg hnot]
      rw [M.bind_app, hkeycall]
  · intro x e hnone hsearch
    unfold insortRightImpl
    rw [if_pos hnone]
    rw [M.bind_app, hsearch]
  · intro x e hnone hsearch
    unfold insortLeftImpl
    rw [if_pos hnone]
    rw [M.bind_app, hsearch]
  · intro x kx w1 e hf hkeycall hsearch
    have hnot : ¬ (key.is .none = true) := by simp [hf]
    unfold insortRightImpl
    rw [if_neg hnot]
    rw [M.bind_app, hkeycall]
    dsimp only
    rw [M.bind_app, hsearch]
  · intro x kx w1 e hf hkeycall hsearch
    have hnot : ¬ (key.is .none = true) := by simp [hf]
    unfold insortLeftImpl
    rw [if_neg hnot]
    rw [M.bind_app, hkeycall]
    dsimp only
    rw [M.bind_app, hsearch]

end PyLean.Bisect
