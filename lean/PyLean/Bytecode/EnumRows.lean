import PyLean.Bytecode.IterObj

/-!
The remaining `Objects/enumobject.c` rows of CPython 3.15.2: `check_keyword`
(:90-100), `enum_reduce` (:275-289), `reversed_new_impl` (:366-407),
`reversed_vectorcall` (:410-423), `reversed_next` (:443-464), `reversed_len`
(:467-481), `reversed_reduce` (:486-496) and `reversed_setstate` (:499-520).

Everything these functions call out to (the `__reversed__` lookup and call,
`PySequence_Check`, `PySequence_Size`, `PySequence_GetItem`, `PyObject_Str` of a
keyword name) is a hook that may raise and may change the interpreter state `σ`.
-/

namespace PyLean.Bytecode.EnumRows

open PyLean
open PyLean.Bytecode.IterObj

/-! ## `check_keyword` (:90-100) -/

/-- The object `kwnames[index]` of `check_keyword`: its unicode text (str or str
subclass content, what `_PyUnicode_EqualToASCIIString` compares) and the outcome of
`PyObject_Str(kw)` (what `%S` calls only on the error path; a str subclass's
`__str__` can raise or return another string). -/
structure KwName where
  text : String
  strResult : Py String
  deriving Repr, Inhabited

/-- `check_keyword`, enumobject.c:90-100: a keyword name equal to `name` is accepted
(returns 1); otherwise `PyErr_Format(PyExc_TypeError, "'%S' is an invalid keyword
argument for enumerate()", kw)` calls `PyObject_Str(kw)` (Objects/unicodeobject.c:
3001-3015) and either propagates its exception or raises that `TypeError`. -/
def checkKeyword (kw : KwName) (name : String) : Py Bool :=
  if kw.text == name then .ok true
  else match kw.strResult with
  | .error e => .error e
  | .ok s => .error (.typeError ("'" ++ s ++ "' is an invalid keyword argument for enumerate()"))

def CheckKeywordSpec : Prop :=
  ∀ (kw : KwName) (name : String),
    (kw.text = name → checkKeyword kw name = .ok true) ∧
    (kw.text ≠ name →
      (∀ e, kw.strResult = .error e → checkKeyword kw name = .error e) ∧
      (∀ s, kw.strResult = .ok s →
        checkKeyword kw name =
          .error (.typeError ("'" ++ s ++ "' is an invalid keyword argument for enumerate()"))))

theorem checkKeywordSpec_proven : CheckKeywordSpec := by
  intro kw name
  constructor
  · intro h
    simp [checkKeyword, h]
  · intro h
    constructor
    · intro e he
      have hne : (kw.text == name) = false := by simp [h]
      simp [checkKeyword, hne, he]
    · intro s hs
      have hne : (kw.text == name) = false := by simp [h]
      simp [checkKeyword, hne, hs]

theorem checkKeyword_example :
    checkKeyword ⟨"start", .ok "start"⟩ "start" = .ok true ∧
    checkKeyword ⟨"x", .ok "K!"⟩ "start" =
      .error (.typeError "'K!' is an invalid keyword argument for enumerate()") ∧
    checkKeyword ⟨"x", .error (.named "RuntimeError" "boom")⟩ "start" =
      .error (.named "RuntimeError" "boom") := by
  decide

/-! ## `enum_reduce` (:275-289) -/

/-- `enum_reduce`: `Py_BuildValue("O(OO)", type, en_sit, en_longindex)` when
`en_longindex != NULL`, else `Py_BuildValue("O(On)", type, en_sit, en_index)`
(:279-286). The pair is `(type(en), (en_sit, index))`. -/
def enumReduceTuple {α : Type} (ty sit : α) (en : Enum) : α × (α × Int) :=
  match en.longindex with
  | some l => (ty, (sit, l))
  | none => (ty, (sit, en.index))

def EnumReduceTupleSpec : Prop :=
  ∀ (α : Type) (ty sit : α) (en : Enum),
    (enumReduceTuple ty sit en =
      match en.longindex with
      | some l => (ty, (sit, l))
      | none => (ty, (sit, en.index))) ∧
    enumReduceTuple ty sit en = (ty, (sit, enumReduce en))

theorem enumReduceTupleSpec_proven : EnumReduceTupleSpec := by
  intro α ty sit en
  constructor
  · rfl
  · unfold enumReduceTuple
    cases hl : en.longindex with
    | some l => simp [enumReduce, hl]
    | none => simp [enumReduce, hl]

theorem enumReduceTuple_example :
    enumReduceTuple "enumerate" "sit" ⟨5, none⟩ = ("enumerate", ("sit", 5)) ∧
    enumReduceTuple "enumerate" "sit" ⟨ssizeMax, some (ssizeMax + 1)⟩ =
      ("enumerate", ("sit", ssizeMax + 1)) := by
  decide

/-- Reachable `enumobject` states keep `en_index = PY_SSIZE_T_MAX` once the long
counter is in use (`enum_new_impl` :64-65, `increment_longindex_lock_held` :185-186). -/
def EnumInv (en : Enum) : Prop := en.longindex.isSome → en.index = ssizeMax

theorem enumNew_inv (start : Int) : EnumInv (enumNew start) := by
  unfold EnumInv enumNew
  split <;> simp

theorem enumNext_inv {en : Enum} (h : EnumInv en) : EnumInv (enumNext en).1 := by
  unfold enumNext
  by_cases hi : en.index = ssizeMax
  · simp only [hi, ite_true]
    unfold enumNextLong EnumInv
    cases hl : en.longindex <;> simp [hi]
  · simp only [hi, ite_false]
    have hnone : en.longindex = none := by
      cases hl : en.longindex with
      | none => rfl
      | some l => exact absurd (h (by simp [hl])) hi
    unfold EnumInv
    simp [hnone]

theorem enumNext_fst_reduce {en : Enum} (h : EnumInv en) :
    (enumNext en).2 = enumReduce en := by
  unfold enumNext
  by_cases hi : en.index = ssizeMax
  · simp only [hi, ite_true]
    unfold enumNextLong enumReduce
    cases hl : en.longindex with
    | some l => simp
    | none => simp [hi]
  · simp only [hi, ite_false]
    have hnone : en.longindex = none := by
      cases hl : en.longindex with
      | none => rfl
      | some l => exact absurd (h (by simp [hl])) hi
    unfold enumReduce
    simp [hnone]

theorem enumReduce_next {en : Enum} (h : EnumInv en) :
    enumReduce (enumNext en).1 = enumReduce en + 1 := by
  unfold enumNext
  by_cases hi : en.index = ssizeMax
  · simp only [hi, ite_true]
    unfold enumNextLong enumReduce
    cases hl : en.longindex with
    | some l => simp
    | none => simp [hi]
  · simp only [hi, ite_false]
    have hnone : en.longindex = none := by
      cases hl : en.longindex with
      | none => rfl
      | some l => exact absurd (h (by simp [hl])) hi
    unfold enumReduce
    simp [hnone]

theorem enumIndices_reduce {n : Nat} {en : Enum} (h : EnumInv en) :
    enumIndices n en = counter n (enumReduce en) := by
  induction n generalizing en with
  | zero => rfl
  | succ n ih =>
    simp only [enumIndices, counter]
    rw [enumNext_fst_reduce h, ih (enumNext_inv h), enumReduce_next h]

def enumFold (k : Nat) (start : Int) : Enum :=
  (List.range k).foldl (fun e _ => (enumNext e).1) (enumNew start)

theorem enumFold_succ (k : Nat) (start : Int) :
    enumFold (k + 1) start = (enumNext (enumFold k start)).1 := by
  unfold enumFold
  rw [List.range_succ, List.foldl_append]
  simp

theorem enumFold_inv (k : Nat) (start : Int) : EnumInv (enumFold k start) := by
  induction k with
  | zero =>
    have h : enumFold 0 start = enumNew start := by simp [enumFold]
    rw [h]; exact enumNew_inv start
  | succ k ih =>
    rw [enumFold_succ]
    exact enumNext_inv ih

theorem enumFold_reduce (k : Nat) (start : Int) :
    enumReduce (enumFold k start) = start + k := by
  induction k with
  | zero =>
    have h : enumFold 0 start = enumNew start := by simp [enumFold]
    rw [h]
    unfold enumNew
    split
    · simp [enumReduce]
    · simp [enumReduce]
  | succ k ih =>
    rw [enumFold_succ, enumReduce_next (enumFold_inv k start), ih]
    omega

/-- The previously open `enum_reduce` property: rebuilding `enumerate` from
`__reduce__` continues the count unbroken across the fast/slow switch. -/
theorem enumReduce_proven : IterObj.EnumReduce := by
  intro start k n
  have h1 : enumIndices n (enumFold k start) = counter n (enumReduce (enumFold k start)) :=
    enumIndices_reduce (enumFold_inv k start)
  rw [enumFold_reduce k start] at h1
  change enumIndices n (enumNew (enumReduce (enumFold k start))) = counter n (start + k)
  rw [enumFold_reduce k start]
  exact enumCounts_proven (start + k) n

/-! ## `reversed_new_impl` (:366-407), `reversed_vectorcall` (:410-423) -/

/-- What `_PyObject_LookupSpecial(seq, "__reversed__")` returns: absent (`NULL` with
no error), the object `None` (a `TypeError`), or an object (called with no args). -/
inductive Special (α : Type) where
  | absent
  | isNone
  | obj (m : α)
  deriving Repr

/-- `reversedobject`: its type, `index` and `seq` (`none` is `NULL` after
`Py_CLEAR(ro->seq)` in `reversed_next` :461). -/
structure RevObj (α : Type) where
  ty : α
  index : Int
  seq : Option α
  deriving Repr

/-- What `reversed_new_impl` returns: a fresh `reversedobject` or whatever
`__reversed__` returned. -/
inductive RevNewRes (α : Type) where
  | made (ro : RevObj α)
  | other (v : α)
  deriving Repr

/-- An exception raised by a sequence callback together with its class's MRO (most derived
first), so `PyErr_ExceptionMatches` is the subclass test (Done(IndexError) clears, a class
named FakeIndexError that inherits Exception does not). -/
structure RevExc where
  exc : PyExc
  mro : List String

/-- `PyErr_ExceptionMatches(PyExc_IndexError) || PyErr_ExceptionMatches(PyExc_StopIteration)`
(`Objects/enumobject.c:455-457`): true iff `IndexError` or `StopIteration` is in the MRO. -/
def RevExc.stops (e : RevExc) : Bool :=
  e.mro.contains "IndexError" || e.mro.contains "StopIteration"

/-- A `PySequence_GetItem` outcome: a value, or an exception with its class MRO. -/
inductive RevGet (α : Type) where
  | ok (v : α)
  | error (e : RevExc)

/-- What `reversed_new_impl`, `reversed_next`, `reversed_len` and
`reversed_setstate` call out to. -/
structure RevEnv (σ α : Type) where
  /-- `_PyObject_LookupSpecial(seq, "__reversed__")`, Objects/typeobject.c:2989-3002. -/
  lookupSpecial : α → σ → σ × Py (Special α)
  /-- `_PyObject_CallNoArgs(reversed_meth)`. -/
  callNoArgs : α → σ → σ × Py α
  /-- `PySequence_Check(seq)`, Objects/abstract.c:1681-1687. -/
  isSequence : α → Bool
  /-- `PySequence_Size(seq)`, Objects/abstract.c:1689-1710, with the iterator visible (a
  `__len__` callback can re-enter the same `reversedobject`, e.g. exhaust it): `ok n` is
  `n ≥ 0`, `error e` the `-1` return with `e` set (a `__len__` that raises, returns a
  negative int or a non-int). -/
  seqSize : α → RevObj α → σ → σ × RevObj α × Py Nat
  /-- `PySequence_GetItem(seq, index)`, Objects/abstract.c:1841-1867, with the iterator
  visible (a `__getitem__` callback can call `next(ro)` or `ro.__setstate__` on the same
  object); errors carry the class MRO for the `IndexError`/`StopIteration` test. -/
  getitem : α → Int → RevObj α → σ → σ × RevObj α × RevGet α
  /-- `Py_TYPE(o)->tp_name`. -/
  tpName : α → String

/-- `%.200s` of `tp_name` in `PyUnicode_FromFormat` (as `cellReprKind`). -/
def cut200 (s : String) : String := String.ofList (truncUtf8 200 s.toList)

def notReversible {σ α : Type} (E : RevEnv σ α) (seq : α) : PyExc :=
  .typeError ("'" ++ cut200 (E.tpName seq) ++ "' object is not reversible")

/-- `reversed_new_impl`, enumobject.c:366-407: look up `__reversed__`; `None` is
`TypeError`, a method is called and its result returned, a lookup error propagates;
with no `__reversed__`, a non-sequence is `TypeError`, then `PySequence_Size` (its
error propagates) and a fresh `reversedobject` with `index = n - 1` and
`seq = seq`. Allocation failure (`tp_alloc` NULL) is out of scope. -/
def reversedNew {σ α : Type} (E : RevEnv σ α) (ty seq : α) (s : σ) :
    σ × Py (RevNewRes α) :=
  match E.lookupSpecial seq s with
  | (s', .error e) => (s', .error e)
  | (s', .ok .isNone) => (s', .error (notReversible E seq))
  | (s', .ok (.obj m)) =>
    match E.callNoArgs m s' with
    | (s'', .error e) => (s'', .error e)
    | (s'', .ok v) => (s'', .ok (.other v))
  | (s', .ok .absent) =>
    if E.isSequence seq then
      match E.seqSize seq ⟨ty, -1, some seq⟩ s' with
      | (s'', _, .error e) => (s'', .error e)
      | (s'', _, .ok n) => (s'', .ok (.made ⟨ty, (n : Int) - 1, some seq⟩))
    else (s', .error (notReversible E seq))

def ReversedNewSpec : Prop :=
  ∀ (σ α : Type) (E : RevEnv σ α) (ty seq : α) (s : σ),
    (∀ s1 e, E.lookupSpecial seq s = (s1, .error e) →
      reversedNew E ty seq s = (s1, .error e)) ∧
    (∀ s1, E.lookupSpecial seq s = (s1, .ok .isNone) →
      reversedNew E ty seq s = (s1, .error (notReversible E seq))) ∧
    (∀ s1 m, E.lookupSpecial seq s = (s1, .ok (.obj m)) →
      (∀ s2 e, E.callNoArgs m s1 = (s2, .error e) →
        reversedNew E ty seq s = (s2, .error e)) ∧
      (∀ s2 v, E.callNoArgs m s1 = (s2, .ok v) →
        reversedNew E ty seq s = (s2, .ok (.other v)))) ∧
    (∀ s1, E.lookupSpecial seq s = (s1, .ok .absent) →
      (E.isSequence seq = false →
        reversedNew E ty seq s = (s1, .error (notReversible E seq))) ∧
      (E.isSequence seq = true →
        (∀ s2 ro2 e, E.seqSize seq ⟨ty, -1, some seq⟩ s1 = (s2, ro2, .error e) →
          reversedNew E ty seq s = (s2, .error e)) ∧
        (∀ s2 ro2 n, E.seqSize seq ⟨ty, -1, some seq⟩ s1 = (s2, ro2, .ok n) →
          reversedNew E ty seq s = (s2, .ok (.made ⟨ty, (n : Int) - 1, some seq⟩)))))

theorem reversedNewSpec_proven : ReversedNewSpec := by
  intro σ α E ty seq s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s1 e h
    simp [reversedNew, h]
  · intro s1 h
    simp [reversedNew, h]
  · intro s1 m h
    constructor
    · intro s2 e h2
      simp [reversedNew, h, h2]
    · intro s2 v h2
      simp [reversedNew, h, h2]
  · intro s1 h
    constructor
    · intro hs
      simp [reversedNew, h, hs]
    · intro hs
      constructor
      · intro s2 ro2 e h2
        simp [reversedNew, h, hs, h2]
      · intro s2 ro2 n h2
        simp [reversedNew, h, hs, h2]

/-- `reversed_vectorcall`, enumobject.c:410-423: `_PyArg_NoKwnames("reversed")`
(:412; `kwnames` NULL or an empty tuple passes, Python/getargs.c:2979-2993) before
`_PyArg_CheckPositional("reversed", nargs, 1, 1)` (:417; Python/getargs.c:2836-2876),
then `reversed_new_impl`. -/
def reversedVectorcall {σ α : Type} (E : RevEnv σ α) (ty : α) (args : List α)
    (kwnames : Option (List String)) (s : σ) : σ × Py (RevNewRes α) :=
  if (match kwnames with | none => false | some l => !l.isEmpty) then
    (s, .error (.typeError "reversed() takes no keyword arguments"))
  else
    let nargs := args.length
    if nargs < 1 then
      (s, .error (.typeError s!"reversed expected 1 argument, got {nargs}"))
    else if nargs > 1 then
      (s, .error (.typeError s!"reversed expected 1 argument, got {nargs}"))
    else match args with
      | [x] => reversedNew E ty x s
      | _ => (s, .error (.typeError s!"reversed expected 1 argument, got {nargs}"))

def ReversedVectorcallSpec : Prop :=
  ∀ (σ α : Type) (E : RevEnv σ α) (ty : α) (args : List α)
    (kwnames : Option (List String)) (s : σ),
    (∀ l, kwnames = some l → l ≠ [] →
      reversedVectorcall E ty args kwnames s =
        (s, .error (.typeError "reversed() takes no keyword arguments"))) ∧
    ((kwnames = none ∨ kwnames = some []) → args.length ≠ 1 →
      reversedVectorcall E ty args kwnames s =
        (s, .error (.typeError s!"reversed expected 1 argument, got {args.length}"))) ∧
    (∀ x, (kwnames = none ∨ kwnames = some []) → args = [x] →
      reversedVectorcall E ty args kwnames s = reversedNew E ty x s)

theorem reversedVectorcallSpec_proven : ReversedVectorcallSpec := by
  intro σ α E ty args kwnames s
  refine ⟨?_, ?_, ?_⟩
  · intro l hl hne
    subst hl
    have he : l.isEmpty = false := by simp [hne]
    simp [reversedVectorcall, he]
  · intro hk hlen
    by_cases h1 : args.length < 1
    · rcases hk with rfl | rfl <;> simp [reversedVectorcall, h1]
    · have h2 : args.length > 1 := by omega
      rcases hk with rfl | rfl <;> simp [reversedVectorcall, h1, h2]
  · intro x hk hargs
    subst hargs
    rcases hk with rfl | rfl <;> simp [reversedVectorcall]

/-! ## `reversed_next` (:443-464) -/

/-- `reversed_next`, enumobject.c:443-464: with `index >= 0`, `PySequence_GetItem(seq,
index)` (the callback sees `ro` and may mutate it: a nested `next(ro)` or
`ro.__setstate__` is left in `ro2`); success stores the local `index - 1` into `ro2` and
returns the item (leaving whatever `ro2.seq` the callback left, e.g. NULL after a nested
exhaustion); `IndexError`/`StopIteration` subclasses are cleared; then `index = -1`,
`Py_CLEAR(seq)` and `NULL` (a `SystemError` if the released state is reached with
`seq == NULL`, `null_error`, Objects/abstract.c:31-37). -/
def reversedNext {σ α : Type} (E : RevEnv σ α) (ro : RevObj α) (s : σ) :
    σ × RevObj α × Py (Option α) :=
  if ro.index ≥ 0 then
    match ro.seq with
    | none => (s, { ro with index := -1, seq := none },
        .error (.named "SystemError" "null argument to internal routine"))
    | some seq =>
      match E.getitem seq ro.index ro s with
      | (s', ro2, .ok v) => (s', { ro2 with index := ro.index - 1 }, .ok (some v))
      | (s', ro2, .error e) =>
        if e.stops then
          (s', { ro2 with index := -1, seq := none }, .ok none)
        else
          (s', { ro2 with index := -1, seq := none }, .error e.exc)
  else (s, { ro with index := -1, seq := none }, .ok none)

def ReversedNextSpec : Prop :=
  ∀ (σ α : Type) (E : RevEnv σ α) (ro : RevObj α) (s : σ),
    (ro.index ≥ 0 → ro.seq = none →
      reversedNext E ro s = (s, { ro with index := -1, seq := none },
        .error (.named "SystemError" "null argument to internal routine"))) ∧
    (∀ (seq : α) (ro2 : RevObj α) (v : α) (s' : σ), ro.index ≥ 0 → ro.seq = some seq →
      E.getitem seq ro.index ro s = (s', ro2, .ok v) →
      reversedNext E ro s = (s', { ro2 with index := ro.index - 1 }, .ok (some v))) ∧
    (∀ (seq : α) (ro2 : RevObj α) (e : RevExc) (s' : σ), ro.index ≥ 0 → ro.seq = some seq →
      E.getitem seq ro.index ro s = (s', ro2, .error e) → e.stops = true →
      reversedNext E ro s = (s', { ro2 with index := -1, seq := none }, .ok none)) ∧
    (∀ (seq : α) (ro2 : RevObj α) (e : RevExc) (s' : σ), ro.index ≥ 0 → ro.seq = some seq →
      E.getitem seq ro.index ro s = (s', ro2, .error e) → e.stops = false →
      reversedNext E ro s = (s', { ro2 with index := -1, seq := none }, .error e.exc)) ∧
    (ro.index < 0 →
      reversedNext E ro s = (s, { ro with index := -1, seq := none }, .ok none)) ∧
    -- the subclass test is the MRO, not the name: Done(IndexError) is cleared,
    -- FakeIndexError(Exception) propagates
    (∀ (seq : α) (ro2 : RevObj α) (s' : σ), ro.index ≥ 0 → ro.seq = some seq →
      E.getitem seq ro.index ro s =
        (s', ro2, .error ⟨.named "Done" "x",
          ["Done", "IndexError", "Exception", "BaseException", "object"]⟩) →
      reversedNext E ro s = (s', { ro2 with index := -1, seq := none }, .ok none)) ∧
    (∀ (seq : α) (ro2 : RevObj α) (s' : σ), ro.index ≥ 0 → ro.seq = some seq →
      E.getitem seq ro.index ro s =
        (s', ro2, .error ⟨.named "FakeIndexError" "x",
          ["FakeIndexError", "Exception", "BaseException", "object"]⟩) →
      reversedNext E ro s =
        (s', { ro2 with index := -1, seq := none }, .error (.named "FakeIndexError" "x"))) ∧
    -- a reentrant __getitem__ that exhausts the same iterator: success still stores the
    -- old index - 1 with seq cleared (the next call is the NULL-seq SystemError)
    (∀ (seq : α) (ro2 : RevObj α) (v : α) (s' : σ), ro.index ≥ 0 → ro.seq = some seq →
      E.getitem seq ro.index ro s = (s', { ro2 with index := -1, seq := none }, .ok v) →
      reversedNext E ro s =
        (s', { ro2 with index := ro.index - 1, seq := none }, .ok (some v)))

theorem reversedNextSpec_proven : ReversedNextSpec := by
  intro σ α E ro s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hi hs
    simp [reversedNext, hi, hs]
  · intro seq ro2 v s' hi hs hg
    simp [reversedNext, hi, hs, hg]
  · intro seq ro2 e s' hi hs hg hst
    simp [reversedNext, hi, hs, hg, hst]
  · intro seq ro2 e s' hi hs hg hst
    simp [reversedNext, hi, hs, hg, hst]
  · intro hi
    have hnot : ¬ (ro.index ≥ 0) := by omega
    simp [reversedNext, hnot]
  · intro seq ro2 s' hi hs hg
    simp [reversedNext, hi, hs, hg, RevExc.stops]
  · intro seq ro2 s' hi hs hg
    simp [reversedNext, hi, hs, hg, RevExc.stops]
  · intro seq ro2 v s' hi hs hg
    simp [reversedNext, hi, hs, hg]

/-! ## `reversed_len` (:467-481) -/

/-- `reversed_len`, enumobject.c:467-481: `index == -1` returns 0 without reading
`seq`; otherwise `PySequence_Size(seq)` (its error propagates) and
`min(seqsize, index + 1)`. -/
def reversedLen {σ α : Type} (E : RevEnv σ α) (ro : RevObj α) (s : σ) :
    σ × Py Int :=
  if ro.index = -1 then (s, .ok 0)
  else
    match ro.seq with
    | none => (s, .error (.named "SystemError" "null argument to internal routine"))
    | some seq =>
      match E.seqSize seq ro s with
      | (s', _, .error e) => (s', .error e)
      | (s', _, .ok n) =>
        let position := ro.index + 1
        (s', .ok (if (n : Int) < position then 0 else position))

def ReversedLenSpec : Prop :=
  ∀ (σ α : Type) (E : RevEnv σ α) (ro : RevObj α) (s : σ),
    (ro.index = -1 → reversedLen E ro s = (s, .ok 0)) ∧
    (ro.index ≠ -1 → ro.seq = none →
      reversedLen E ro s = (s, .error (.named "SystemError" "null argument to internal routine"))) ∧
    (∀ (seq : α) (ro2 : RevObj α) (s' : σ) (e : PyExc), ro.index ≠ -1 → ro.seq = some seq →
      E.seqSize seq ro s = (s', ro2, .error e) → reversedLen E ro s = (s', .error e)) ∧
    (∀ (seq : α) (ro2 : RevObj α) (s' : σ) (n : Nat), ro.index ≠ -1 → ro.seq = some seq →
      E.seqSize seq ro s = (s', ro2, .ok n) →
      reversedLen E ro s =
        (s', .ok (if (n : Int) < ro.index + 1 then 0 else ro.index + 1))) ∧
    (∀ (seq : α) (ro2 : RevObj α) (v : Int) (s' : σ) (n : Nat), ro.index ≠ -1 → ro.seq = some seq → ro.index ≥ -1 →
      E.seqSize seq ro s = (s', ro2, .ok n) →
      reversedLen E ro s = (s', .ok v) → 0 ≤ v ∧ v ≤ (n : Int))

theorem reversedLenSpec_proven : ReversedLenSpec := by
  intro σ α E ro s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hi
    simp [reversedLen, hi]
  · intro hi hs
    simp [reversedLen, hi, hs]
  · intro seq ro2 s' e hi hs hsz
    simp [reversedLen, hi, hs, hsz]
  · intro seq ro2 s' n hi hs hsz
    simp [reversedLen, hi, hs, hsz]
  · intro seq ro2 v s' n hi hs hge hsz hv
    have hv' : reversedLen E ro s =
        (s', .ok (if (n : Int) < ro.index + 1 then 0 else ro.index + 1)) := by
      simp [reversedLen, hi, hs, hsz]
    rw [hv'] at hv
    simp only [Prod.mk.injEq, Except.ok.injEq, true_and] at hv
    rw [← hv]
    split <;> omega

/-! ## `reversed_reduce` (:486-496) -/

/-- What `reversed_reduce` builds: `(type, (seq,), index)` for a live index
(`Py_BuildValue("O(O)n")`) and `(type, ((),))` when `index == -1`
(`Py_BuildValue("O(())")`). -/
inductive RevReduceRes (α : Type) where
  | live (ty seq : α) (index : Int)
  | done (ty : α)
  deriving Repr, DecidableEq

/-- `reversed_reduce`, enumobject.c:486-496. A live object with `seq == NULL` is
not reachable from the C bodies; `Py_BuildValue` reports a NULL object as
`SystemError("NULL object passed to Py_BuildValue")` (Python/modsupport.c:470-476). -/
def reversedReduce {α : Type} (ro : RevObj α) : Py (RevReduceRes α) :=
  if ro.index ≠ -1 then
    match ro.seq with
    | some seq => .ok (.live ro.ty seq ro.index)
    | none => .error (.named "SystemError" "NULL object passed to Py_BuildValue")
  else .ok (.done ro.ty)

def ReversedReduceSpec : Prop :=
  ∀ (α : Type) (ro : RevObj α),
    (∀ seq, ro.index ≠ -1 → ro.seq = some seq →
      reversedReduce ro = .ok (.live ro.ty seq ro.index)) ∧
    (ro.index ≠ -1 → ro.seq = none →
      reversedReduce ro =
        .error (.named "SystemError" "NULL object passed to Py_BuildValue")) ∧
    (ro.index = -1 → reversedReduce ro = .ok (.done ro.ty))

theorem reversedReduceSpec_proven : ReversedReduceSpec := by
  intro α ro
  refine ⟨?_, ?_, ?_⟩
  · intro seq hi hs
    simp [reversedReduce, hi, hs]
  · intro hi hs
    simp [reversedReduce, hi, hs]
  · intro hi
    simp [reversedReduce, hi]

/-! ## `reversed_setstate` (:499-520) -/

/-- The `state` argument as `PyLong_AsSsize_t` sees it: `int` and its subclasses
(`bool` included) are `long`; anything else is `other` (no `__index__` is called). -/
inductive RevStateArg where
  | long (v : Int)
  | other

/-- `PyLong_AsSsize_t`, Objects/longobject.c:708-751. -/
def revStateAsSsize : RevStateArg → Py Int
  | .other => .error (.typeError "an integer is required")
  | .long v =>
    if ssizeMin ≤ v ∧ v ≤ ssizeMax then .ok v
    else .error (.overflowError "Python int too large to convert to C ssize_t")

/-- `reversed_setstate`, enumobject.c:499-520: `PyLong_AsSsize_t(state)` always
runs; an exhausted iterator (`index == -1`) is left alone; otherwise
`PySequence_Size(seq)` (its error propagates) and the index is clamped to
`[-1, n-1]`. -/
def reversedSetstate {σ α : Type} (E : RevEnv σ α) (ro : RevObj α)
    (arg : RevStateArg) (s : σ) : σ × Py (RevObj α) :=
  match revStateAsSsize arg with
  | .error e => (s, .error e)
  | .ok index =>
    if ro.index ≠ -1 then
      match ro.seq with
      | none => (s, .error (.named "SystemError" "null argument to internal routine"))
      | some seq =>
        match E.seqSize seq ro s with
        | (s', _, .error e) => (s', .error e)
        | (s', ro2, .ok n) =>
          let i := if index < -1 then -1 else if index > (n : Int) - 1 then (n : Int) - 1 else index
          (s', .ok { ro2 with index := i })
    else (s, .ok ro)

theorem clampBounds (v n : Int) (hn : 0 ≤ n) :
    -1 ≤ (if v < -1 then -1 else if v > n - 1 then n - 1 else v) ∧
    (if v < -1 then -1 else if v > n - 1 then n - 1 else v) ≤ n - 1 := by
  by_cases h1 : v < -1
  · simp [h1]; omega
  · by_cases h2 : v > n - 1
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

def ReversedSetstateSpec : Prop :=
  ∀ (σ α : Type) (E : RevEnv σ α) (ro : RevObj α) (s : σ),
    (reversedSetstate E ro .other s = (s, .error (.typeError "an integer is required"))) ∧
    (∀ v, (v < ssizeMin ∨ v > ssizeMax) →
      reversedSetstate E ro (.long v) s =
        (s, .error (.overflowError "Python int too large to convert to C ssize_t"))) ∧
    (ro.index = -1 → ∀ v, ssizeMin ≤ v → v ≤ ssizeMax →
      reversedSetstate E ro (.long v) s = (s, .ok ro)) ∧
    (∀ v seq, ssizeMin ≤ v → v ≤ ssizeMax → ro.index ≠ -1 → ro.seq = some seq →
      (∀ (s' : σ) (ro2 : RevObj α) (e : PyExc), E.seqSize seq ro s = (s', ro2, .error e) →
        reversedSetstate E ro (.long v) s = (s', .error e)) ∧
      (∀ (s' : σ) (ro2 : RevObj α) (n : Nat), E.seqSize seq ro s = (s', ro2, .ok n) →
        reversedSetstate E ro (.long v) s =
          (s', .ok { ro2 with index :=
            if v < -1 then -1 else if v > (n : Int) - 1 then (n : Int) - 1 else v })) ∧
      (∀ (s' : σ) (ro2 : RevObj α) (n : Nat), E.seqSize seq ro s = (s', ro2, .ok n) →
        ∀ ro', reversedSetstate E ro (.long v) s = (s', .ok ro') →
          -1 ≤ ro'.index ∧ ro'.index ≤ (n : Int) - 1) ∧
      -- a reentrant __len__ that exhausts the same iterator: C still stores the clamped
      -- index into the state the callback left (index >= 0 with seq NULL)
      (∀ (s' : σ) (ro2 : RevObj α) (n : Nat), E.seqSize seq ro s = (s', ro2, .ok n) → ro2.seq = none →
        reversedSetstate E ro (.long v) s =
          (s', .ok { ro2 with index :=
            if v < -1 then -1 else if v > (n : Int) - 1 then (n : Int) - 1 else v }))) ∧
    (∀ v, ssizeMin ≤ v → v ≤ ssizeMax → ro.index ≠ -1 → ro.seq = none →
      reversedSetstate E ro (.long v) s =
        (s, .error (.named "SystemError" "null argument to internal routine")))

theorem reversedSetstateSpec_proven : ReversedSetstateSpec := by
  intro σ α E ro s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [reversedSetstate, revStateAsSsize]
  · intro v hv
    have hnot : ¬ (ssizeMin ≤ v ∧ v ≤ ssizeMax) := by omega
    simp [reversedSetstate, revStateAsSsize, hnot]
  · intro hi v hlo hhi
    have hfit : ssizeMin ≤ v ∧ v ≤ ssizeMax := ⟨hlo, hhi⟩
    simp [reversedSetstate, revStateAsSsize, hfit, hi]
  · intro v seq hlo hhi hi hs
    have hfit : ssizeMin ≤ v ∧ v ≤ ssizeMax := ⟨hlo, hhi⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s' ro2 e hsz
      simp [reversedSetstate, revStateAsSsize, hfit, hi, hs, hsz]
    · intro s' ro2 n hsz
      simp [reversedSetstate, revStateAsSsize, hfit, hi, hs, hsz]
    · intro s' ro2 n hsz ro' hro'
      have hro2 : reversedSetstate E ro (.long v) s =
          (s', .ok { ro2 with index :=
            if v < -1 then -1 else if v > (n : Int) - 1 then (n : Int) - 1 else v }) := by
        simp [reversedSetstate, revStateAsSsize, hfit, hi, hs, hsz]
      rw [hro2] at hro'
      simp only [Prod.mk.injEq, Except.ok.injEq, true_and] at hro'
      rw [← hro']
      exact clampBounds v (n : Int) (by omega)
    · intro s' ro2 n hsz hseq
      simp [reversedSetstate, revStateAsSsize, hfit, hi, hs, hsz]
  · intro v hlo hhi hi hs
    have hfit : ssizeMin ≤ v ∧ v ≤ ssizeMax := ⟨hlo, hhi⟩
    simp [reversedSetstate, revStateAsSsize, hfit, hi, hs]

/-- The `reversed_setstate`/`reversed_len` entry of the bytecode layer: the full
`reversed_setstate` body (conversion, exhausted check, `PySequence_Size` including
reentrancy, clamp and NULL-seq SystemError) together with `reversed_len`'s bounds. -/
def BytecodeRevSetstate : Prop := ReversedSetstateSpec ∧ ReversedLenSpec

theorem bytecodeRevSetstate_proven : BytecodeRevSetstate :=
  ⟨reversedSetstateSpec_proven, reversedLenSpec_proven⟩

/-- The previously open `reversed_setstate`/`reversed_len` property: the clamp
keeps the index in `[-1, n-1]` and leaves an exhausted iterator alone. -/
theorem revSetstate_proven : IterObj.RevSetstate := by
  intro ro n i r hn h
  unfold revSetstate at h
  by_cases hri : ro.index = -1
  · have hcond : (ro.index != -1) = false := by simp [hri]
    simp only [hcond, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
    subst r
    constructor
    · intro _; rfl
    · intro hne; exact absurd hri hne
  · have hcond : (ro.index != -1) = true := by simp [hri]
    simp only [hcond, ite_true, Except.ok.injEq] at h
    rw [← h]
    constructor
    · intro heq; exact absurd heq hri
    · intro _
      constructor
      · dsimp
        split
        · omega
        · split <;> omega
      · constructor
        · dsimp
          split
          · omega
          · split <;> omega
        · intro h hh
          unfold revLen at hh
          dsimp at hh
          by_cases hj : (if i < -1 then -1 else if i > n - 1 then n - 1 else i) = -1
          · rw [if_pos hj] at hh
            simp only [Except.ok.injEq] at hh
            rw [← hh]
            omega
          · have hjlo : 0 ≤ (if i < -1 then -1 else if i > n - 1 then n - 1 else i) := by
              split
              · omega
              · split <;> omega
            have hjhi : (if i < -1 then -1 else if i > n - 1 then n - 1 else i) ≤ n - 1 := by
              split
              · omega
              · split <;> omega
            rw [if_neg hj] at hh
            simp only [Except.ok.injEq] at hh
            rw [← hh]
            split
            · omega
            · omega

end PyLean.Bytecode.EnumRows
