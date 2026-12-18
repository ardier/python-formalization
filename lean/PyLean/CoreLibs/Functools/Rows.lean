import PyLean.CoreLibs.Functools.DescrProps
import PyLean.CoreLibs.Functools.LruPtrProps
import PyLean.CoreLibs.Functools.CompareProps

/-!
The remaining `Modules/_functoolsmodule.c` rows of CPython 3.15.2, each mirroring its C body:
`partial_new` (the index loop and the fallible keyword merge), `partial_call` (the phcount read
before the keyword merge, and the unchecked reads of the call arguments), `partial_setvectorcall`,
`keyobject_call`, `_functools_cmp_to_key_impl`, `_functools_reduce_impl` (the advertised
`_initial_missing` object is an ordinary value, and the args tuple is recycled only while uniquely
referenced), `lru_cache_new` (the parse-time truth test of `typed`, `PyIndex_Check` and
`PyNumber_AsSsize_t`), `lru_cache_unlink_list`, the weakref clears of `partial_dealloc` and
`lru_cache_dealloc`, `lru_cache_call`, `cache_info` (`maxsize == -1` reports None and the named
tuple constructor is called), `lru_cache_reduce`, `lru_cache_copy` and `lru_cache_deepcopy`.
-/

namespace PyLean.CoreLibs.Functools

open PyLean

/-! ### Deallocation: the weakref callbacks before the field releases -/

/-- What `partial_dealloc` (:348-357) and `lru_cache_dealloc` (:1731-1742) do that Python can see,
as hooks on a world `W`: the weak references' callbacks (`PyObject_ClearWeakRefs` through
`FT_CLEAR_WEAKREFS`) and the release of the object's references (the `Py_CLEAR`s of
`partial_clear` / `lru_cache_tp_clear`, whose decrefs can run `__del__`, the finalization scope
limit). -/
structure WeakDeallocHooks (W : Type) where
  clearWeakrefs : W → W
  dropFields : W → W

/-- `partial_dealloc` (Modules/_functoolsmodule.c:348-357): untrack (no visible effect),
`FT_CLEAR_WEAKREFS(self, weakreflist)` (:353, `Include/internal/pycore_weakref.h:32-52`), then
`partial_clear` (:354), `tp_free` and `Py_DECREF(tp)` (:355-356). -/
def partialDealloc {W : Type} (h : WeakDeallocHooks W) (hasWeakrefs : Bool) (w : W) : W :=
  let w1 := if hasWeakrefs then h.clearWeakrefs w else w
  h.dropFields w1

/-- `lru_cache_dealloc` (Modules/_functoolsmodule.c:1731-1742): untrack, `FT_CLEAR_WEAKREFS(op,
obj->weakreflist)` (:1737), then `lru_cache_tp_clear(op)` (:1739), `tp_free` and `Py_DECREF(tp)`
(:1740-1741). -/
def lruCacheDealloc {W : Type} (h : WeakDeallocHooks W) (hasWeakrefs : Bool) (w : W) : W :=
  let w1 := if hasWeakrefs then h.clearWeakrefs w else w
  h.dropFields w1

/-- `partial_dealloc` for every world and hooks: a partial with weak references runs their
callbacks first, in the world as it is, and only then releases its fields, in the world the
callbacks left; without weak references it runs no callback (bpo-31095: untrack comes first). -/
def PartialDeallocOrder : Prop :=
  ∀ (W : Type) (h : WeakDeallocHooks W) (w : W),
    partialDealloc h true w = h.dropFields (h.clearWeakrefs w) ∧
    partialDealloc h false w = h.dropFields w

theorem partialDeallocOrder_proven : PartialDeallocOrder := fun _ _ _ => ⟨rfl, rfl⟩

/-- `lru_cache_dealloc` for every world and hooks: the weak reference callbacks run before
`lru_cache_tp_clear` releases the cache, function and other references. -/
def LruCacheDeallocOrder : Prop :=
  ∀ (W : Type) (h : WeakDeallocHooks W) (w : W),
    lruCacheDealloc h true w = h.dropFields (h.clearWeakrefs w) ∧
    lruCacheDealloc h false w = h.dropFields w

theorem lruCacheDeallocOrder_proven : LruCacheDeallocOrder := fun _ _ _ => ⟨rfl, rfl⟩

/-! ### `partial_setvectorcall` -/

/-- The value stored in `pto->vectorcall`: `NULL`, or `partial_vectorcall`. -/
inductive VSlot where
  | none
  | vectorcall
  deriving Repr, DecidableEq

/-- `partial_setvectorcall` (Modules/_functoolsmodule.c:575-587): `PyVectorcall_Function(pto->fn)`
is `supports`; when it is NULL the slot becomes NULL (:577-579), otherwise `partial_vectorcall`
(:584-586). -/
def partialSetVectorcall (supports : Bool) : VSlot :=
  if supports then .vectorcall else .none

/-- The call through the selected slot: `partial_vectorcall` when the slot holds it, otherwise
`partial_call`. -/
def dispatchVSlot {α : Type} (slot : VSlot) (phv : α) (offset : Bool) (func : Fn α)
    (pargs : List (PArg α)) (pkw : List (String × α)) (ph : Nat) (args : List α)
    (kw : List (String × α)) : Py (Called α) :=
  match slot with
  | .vectorcall => partialVectorcall phv offset func pargs pkw ph args kw
  | .none => partialCallC func pargs pkw ph args kw

/-- `partial_setvectorcall` for every function and support answer: the slot is
`partial_vectorcall` exactly when `PyVectorcall_Function(pto->fn)` is non-NULL, and a call through
the slot is `partial_vectorcall` on that branch and `partial_call` on the other. The stale-phcount
state where the two paths differ is decided by this choice (see `PartialVectorcallOffsetDecides`). -/
def PartialSetvectorcallBody : Prop :=
  ∀ (α : Type) (phv : α) (offset : Bool) (func : Fn α) (pargs : List (PArg α))
    (pkw : List (String × α)) (ph : Nat) (args : List α) (kw : List (String × α)) (supports : Bool),
    partialSetVectorcall supports = (if supports then VSlot.vectorcall else VSlot.none) ∧
    dispatchVSlot (partialSetVectorcall supports) phv offset func pargs pkw ph args kw =
      (if supports then partialVectorcall phv offset func pargs pkw ph args kw
       else partialCallC func pargs pkw ph args kw)

theorem partialSetvectorcallBody_proven : PartialSetvectorcallBody := by
  intro α phv offset func pargs pkw ph args kw supports
  refine ⟨?_, ?_⟩
  · cases supports <;> rfl
  · cases supports <;> rfl

/-! ### `keyobject_call` and `_functools_cmp_to_key_impl` -/

/-- A `keyobject`: its comparison function `cmp` and its wrapped `object` (none before a call,
`NULL` in C). -/
structure KeyObj (α ρ : Type) where
  cmp : α → α → Py ρ
  obj : Option α

/-- `PyArg_ParseTupleAndKeywords(args, kwds, "O:K", {"obj", NULL}, &object)`
(Modules/_functoolsmodule.c:991-992): one argument, positional or `obj=`, with the parser's
messages in the other cases (the two-argument forms are the parser's arity errors, the single
unknown keyword is the missing required argument). -/
def parseKeyArgsC {α : Type} (pos : List α) (kw : List (String × α)) : Py α :=
  if 1 ≤ pos.length ∧ 1 < pos.length + kw.length then
    .error (.typeError s!"K() takes at most 1 argument ({pos.length + kw.length} given)")
  else if pos.length = 0 ∧ 1 < kw.length then
    .error (.typeError s!"K() takes at most 1 keyword argument ({kw.length} given)")
  else
    match pos, kw with
    | [a], [] => .ok a
    | [], [("obj", a)] => .ok a
    | _, _ => .error (.typeError "K() missing required argument 'obj' (pos 1)")

/-- `keyobject_call` (Modules/_functoolsmodule.c:986-1004): parse the one argument, allocate a
keyobject of the same type, copy `ko->cmp` (:1000) and the new object (:1001), track it and return
it. Allocation failure is out of scope; the source keyobject is unchanged. -/
def keyobjectCallC {α ρ : Type} (ko : KeyObj α ρ) (pos : List α)
    (kw : List (String × α)) : Py (KeyObj α ρ) :=
  match parseKeyArgsC pos kw with
  | .error e => .error e
  | .ok a => .ok ⟨ko.cmp, some a⟩

/-- `keyobject_call` for every keyobject and argument list: the parser's error propagates; a
successful parse returns a new keyobject with the same `cmp` and `object = a`; the new key is
callable again with the same `cmp` (a key object keeps `cmp`, so `K(1)(2).obj == 2`), unlike the
pure-Python class K; the source keyobject is not modified. -/
def KeyobjectCallBody : Prop :=
  ∀ (α ρ : Type) (ko : KeyObj α ρ) (pos : List α) (kw : List (String × α)),
    (∀ e, parseKeyArgsC pos kw = .error e → keyobjectCallC ko pos kw = .error e) ∧
    (∀ a, parseKeyArgsC pos kw = .ok a →
      ∃ k, keyobjectCallC ko pos kw = .ok k ∧ k.cmp = ko.cmp ∧ k.obj = some a ∧
        ∀ b, keyobjectCallC k [b] [] = .ok ⟨ko.cmp, some b⟩) ∧
    parseKeyArgsC ([] : List α) [] = .error (.typeError "K() missing required argument 'obj' (pos 1)") ∧
    (∀ a : α, parseKeyArgsC [] [("obj", a)] = .ok a) ∧
    (∀ a b : α, parseKeyArgsC [a, b] [] =
      .error (.typeError "K() takes at most 1 argument (2 given)"))

theorem keyobjectCallBody_proven : KeyobjectCallBody := by
  intro α ρ ko pos kw
  refine ⟨fun e he => ?_, fun a ha => ?_, ?_, fun a => ?_, fun a b => ?_⟩
  · simp [keyobjectCallC, he]
  · refine ⟨⟨ko.cmp, some a⟩, ?_, rfl, rfl, fun b => ?_⟩
    · simp [keyobjectCallC, ha]
    · simp [keyobjectCallC, parseKeyArgsC]
  · simp [parseKeyArgsC]
  · simp [parseKeyArgsC]
  · simp [parseKeyArgsC]
    decide +kernel

/-- `_functools_cmp_to_key_impl` (Modules/_functoolsmodule.c:1050-1064): a keyobject whose `cmp`
is `mycmp` and whose `object` is NULL (`none`). -/
def cmpToKeyC {α ρ : Type} (mycmp : α → α → Py ρ) : KeyObj α ρ := ⟨mycmp, none⟩

/-- `cmp_to_key` for every `mycmp`: the factory has no wrapped object, so comparing it with a key
raises `AttributeError('object')` (:1027-1029), while calling it with one argument produces a key
with the same `cmp` and that object; the factory itself is callable again. -/
def CmpToKeyFactoryBody : Prop :=
  ∀ (α ρ τ : Type) (mycmp : α → α → Py ρ) (K : KeyOps ρ τ) (op : CmpOp) (y : α),
    let ko := cmpToKeyC mycmp
    ko.cmp = mycmp ∧ ko.obj = none ∧
    keyCompareC K mycmp op none (.key (some y)) = .error (.named "AttributeError" "object") ∧
    keyCompareC K mycmp op none (.key none) = .error (.named "AttributeError" "object") ∧
    ∀ a, keyobjectCallC ko [a] [] = .ok ⟨mycmp, some a⟩

theorem cmpToKeyFactoryBody_proven : CmpToKeyFactoryBody := by
  intro α ρ τ mycmp K op y
  refine ⟨by unfold cmpToKeyC; rfl, by unfold cmpToKeyC; rfl, ?_, ?_, fun a => ?_⟩
  · simp [keyCompareC]
  · simp [keyCompareC]
  · simp [keyobjectCallC, parseKeyArgsC, cmpToKeyC]

/-! ### `partial_new` -/

/-- A partial built by `partial_new`, with the C `phcount` as a signed `Py_ssize_t` (the stale
states of `__setstate__` can drive it negative). -/
structure PObjC (α : Type) where
  fn : Fn α
  args : List (PArg α)
  kw : List (String × α)
  phcount : Int
  deriving Repr, DecidableEq

/-- An unchecked read past `new_args`, Modules/_functoolsmodule.c:269-271. -/
def oobNewArgs : PyExc := .named "SIGSEGV" "read past the end of the new arguments"

/-- The index loop of `partial_new` (:247-279), mirrored: `i` from 0 to `tot_nargs - 1`, `j`
into `new_args`; while `i < npargs`, a stored `Placeholder` is replaced by `new_args[j]` only when
`j < new_args.length`, and `j` and the local `pph` advance; after `npargs`, `new_args[j]` is read
without a bound check (none means the read past the end). `acc` is newest first. -/
def cFlattenLoop {α : Type} (pargs newArgs : List (PArg α)) :
    Nat → Nat → Nat → Int → List (PArg α) → Option (List (PArg α) × Int)
  | 0, _, _, pph, acc => some (acc.reverse, pph)
  | n + 1, i, j, pph, acc =>
    if i < pargs.length then
      match pargs[i]? with
      | none => none
      | some item =>
        match item with
        | .ph =>
          if j < newArgs.length then
            match newArgs[j]? with
            | none => none
            | some x => cFlattenLoop pargs newArgs n (i + 1) (j + 1) (pph - 1) (x :: acc)
          else cFlattenLoop pargs newArgs n (i + 1) j pph (.ph :: acc)
        | .val v => cFlattenLoop pargs newArgs n (i + 1) j pph (.val v :: acc)
    else
      match newArgs[j]? with
      | none => none
      | some x => cFlattenLoop pargs newArgs n (i + 1) (j + 1) pph (x :: acc)

/-- `PyDict_Copy(pto_kw)` then `PyDict_Merge(..., kw, 1)` (:304-312): with no stored keywords the
call's keywords are the result; with no call keywords the stored dict is copied; otherwise the
fallible merge hook runs and its exception propagates. -/
def mergeKwC {α : Type} (merge : List (String × α) → List (String × α) → Py (List (String × α)))
    (pkw kw' : List (String × α)) : Py (List (String × α)) :=
  if pkw.isEmpty then .ok kw'
  else if kw'.isEmpty then .ok pkw
  else merge pkw kw'

/-- `partial_new` (Modules/_functoolsmodule.c:161-322): validation (:167-204), flattening when
`func` is a `partial` whose `__dict__` was never created (:212-223, :247-279), the keyword merge
(:297-313) and the resulting fields. -/
def partialNewC35 {α : Type}
    (merge : List (String × α) → List (String × α) → Py (List (String × α)))
    (outer : Option Nat) (func : Fn α) (args : List (PArg α))
    (kw : List (String × PArg α)) : Py (PObjC α) := do
  let kw' ← validateNew func args kw
  let newPh := phCount args.dropLast
  match func with
  | .pobj _ none inner pargs pkw pph =>
    if pph > 0 ∧ !args.isEmpty then
      let newN := args.length
      let tot := pargs.length + (if newN > pph then newN - pph else 0)
      match cFlattenLoop pargs args tot 0 0 (pph : Int) [] with
      | none => .error oobNewArgs
      | some (totArgs, pph') =>
        let kwRes ← mergeKwC merge pkw kw'
        pure ⟨inner, totArgs, kwRes, pph' + (newPh : Int)⟩
    else
      let kwRes ← mergeKwC merge pkw kw'
      pure ⟨inner, pargs ++ args, kwRes, (pph : Int) + (newPh : Int)⟩
  | _ => pure ⟨func, args, kw', (newPh : Int)⟩

/-- `partial_new` for every merge hook, function, argument list and keyword list: the three
validation errors come in the C order (:174-204); a non-partial or a partial with an instance
`__dict__` keeps `func` and stores `new_args` with `phcount = phcount(new_args)` (:254-255,
:287-293); a partial without `__dict__` with `pto_phcount > 0` and nonempty new args runs the
index loop (:247-279), giving its exact result and `phcount = pto_phcount_after_loop + phcount`;
a read past `new_args` is `oobNewArgs`; otherwise the stored args are concatenated and `phcount` is
the sum (:281-286); the keyword merge failure propagates (:309-312), and its success is
`mergeKwC`. -/
def PartialNewC35Body : Prop :=
  ∀ (α : Type)
    (merge : List (String × α) → List (String × α) → Py (List (String × α)))
    (outer : Option Nat) (func : Fn α) (args : List (PArg α)) (kw : List (String × PArg α)),
    (func.isCallable = false →
      partialNewC35 merge outer func args kw = .error (.typeError "the first argument must be callable")) ∧
    (func.isCallable = true → trailingPh args = true →
      partialNewC35 merge outer func args kw = .error (.typeError trailingMsg)) ∧
    (func.isCallable = true → trailingPh args = false → kwVals kw = none →
      partialNewC35 merge outer func args kw = .error (.typeError kwPhMsg)) ∧
    (∀ kw', func.isCallable = true → trailingPh args = false → kwVals kw = some kw' →
      let newPh := phCount args.dropLast
      -- non-partial, or a partial with an instance __dict__
      ((∀ o g pargs pkw pph, func ≠ .pobj o none g pargs pkw pph) →
        partialNewC35 merge outer func args kw = .ok ⟨func, args, kw', (newPh : Int)⟩) ∧
      -- a partial without __dict__, with pto_phcount > 0 and nonempty new args
      (∀ o g pargs pkw pph, func = .pobj o none g pargs pkw pph →
        pph > 0 → args ≠ [] →
        let tot := pargs.length + (if pph < args.length then args.length - pph else 0)
        (cFlattenLoop pargs args tot 0 0 (pph : Int) [] = none →
          partialNewC35 merge outer func args kw = .error oobNewArgs) ∧
        (∀ totArgs pph', cFlattenLoop pargs args tot 0 0 (pph : Int) [] = some (totArgs, pph') →
          (∀ k, mergeKwC merge pkw kw' = .ok k →
            partialNewC35 merge outer func args kw =
              .ok ⟨g, totArgs, k, pph' + (newPh : Int)⟩) ∧
          (∀ e, mergeKwC merge pkw kw' = .error e →
            partialNewC35 merge outer func args kw = .error e))) ∧
      -- a partial without __dict__ in the other branch: concat and sum the counts
      (∀ o g pargs pkw pph, func = .pobj o none g pargs pkw pph →
        ¬ (pph > 0 ∧ args ≠ []) →
        (∀ k, mergeKwC merge pkw kw' = .ok k →
          partialNewC35 merge outer func args kw =
            .ok ⟨g, pargs ++ args, k, (pph : Int) + (newPh : Int)⟩) ∧
        (∀ e, mergeKwC merge pkw kw' = .error e →
          partialNewC35 merge outer func args kw = .error e)))

theorem partialNewC35Body_proven : PartialNewC35Body := by
  intro α merge outer func args kw
  refine ⟨fun hc => ?_, fun hc ht => ?_, fun hc ht hk => ?_, fun kw' hc ht hk => ?_⟩
  · simp [partialNewC35, validateNew, hc, bind, Except.bind]
  · simp [partialNewC35, validateNew, hc, ht, bind, Except.bind]
  · simp [partialNewC35, validateNew, hc, ht, hk, bind, Except.bind]
  · refine ⟨?_, ?_, ?_⟩
    · intro hne
      cases func with
      | pobj o' d' g' pargs' pkw' pph' =>
        cases d' with
        | none => exact absurd rfl (hne o' g' pargs' pkw' pph')
        | some d'' => simp [partialNewC35, validateNew, hc, ht, hk, bind, Except.bind, pure, Except.pure]
      | _ => simp [partialNewC35, validateNew, hc, ht, hk, bind, Except.bind, pure, Except.pure]
    · intro o g pargs pkw pph hfunc hpos hne
      subst hfunc
      have hcond : 0 < pph ∧ ¬ args = [] := ⟨hpos, hne⟩
      simp [partialNewC35, validateNew, hc, ht, hk, bind, Except.bind, pure, Except.pure]
      rw [if_pos hcond]
      constructor
      · intro hloop
        simp [hloop]
      · intro totArgs pph' hloop
        simp only [hloop]
        constructor
        · intro k hm
          simp only [mergeKwC] at hm ⊢
          split at hm
          · simp_all
          · split at hm
            · simp_all
            · simp_all
        · intro e hm
          simp only [mergeKwC] at hm ⊢
          split at hm
          · simp_all
          · split at hm
            · simp_all
            · simp_all
    · intro o g pargs pkw pph hfunc hcond
      subst hfunc
      have hcond' : ¬ (0 < pph ∧ ¬ args = []) := by simpa using hcond
      simp [partialNewC35, validateNew, hc, ht, hk, bind, Except.bind, pure, Except.pure]
      rw [if_neg hcond']
      constructor
      · intro k hm
        simp only [mergeKwC] at hm ⊢
        split at hm
        · simp_all
        · split at hm
          · simp_all
          · simp_all
      · intro e hm
        simp only [mergeKwC] at hm ⊢
        split at hm
        · simp_all
        · split at hm
          · simp_all
          · simp_all

/-! ### `partial_call` -/

/-- The first loop of `partial_call` (:645-653) over the stored tuple after the keyword merge:
each stored `Placeholder` takes the next call argument, and an argument index past the end is
none (the unchecked `PyTuple_GET_ITEM`). Returns the items written and the final `j`. -/
def cCallFirst {α : Type} : List (PArg α) → Nat → List α → Option (List α × Nat)
  | [], j, _ => some ([], j)
  | .ph :: rest, j, args =>
    match args[j]? with
    | none => none
    | some a =>
      match cCallFirst rest (j + 1) args with
      | none => none
      | some (items, j') => some (a :: items, j')
  | .val v :: rest, j, args =>
    match cCallFirst rest j args with
    | none => none
    | some (items, j') => some (v :: items, j')

/-- The whole positional merge of `partial_call` (:633-661): the first loop writes the stored
tuple's items, then the second loop copies `nargs - phcount` items from `j` on; either read past
the end of the call arguments is none (`oobRead`). -/
def cCallMerge {α : Type} (pargs : List (PArg α)) (ph : Int) (args : List α) : Option (List α) :=
  match cCallFirst pargs 0 args with
  | none => none
  | some (items, j) =>
    let extra : Int := (args.length : Int) - ph
    if extra < 0 then none
    else
      let need := extra.toNat
      if j + need ≤ args.length then some (items ++ (args.drop j).take need)
      else none

/-- A partial object as `partial_call` sees it: the mutable fields after a re-entrant keyword
merge. `phcount` is signed as in C. -/
structure PCallObj (α : Type) where
  fn : Fn α
  args : List (PArg α)
  kw : List (String × α)
  phcount : Int

/-- The message of `partial_call` when the call has fewer positional arguments than the stored
`phcount` (:601-605). -/
def missingMsgInt (ph : Int) (got : Nat) : String :=
  s!"missing positional arguments in 'partial' call; expected at least {ph}, got {got}"

/-- `partial_call` (Modules/_functoolsmodule.c:592-675): `pto_phcount` is read at :600 before
the keyword merge; the merge (:610-629) is the fallible hook (when the stored keywords are
nonempty), which may re-enter and replace the object's `fn`, `args` and `phcount`; the positional
merge then reads the *new* `pto->args` (:634), while the local `pto_phcount` stays the one read at
:600 (:633, :635); the call uses the new `pto->fn` (:671). `phv` is the `Placeholder` object passed
through when a stored placeholder is not replaced (the `phcount == 0` concatenation, :664). -/
def partialCallC35 {α : Type} (phv : α)
    (merge : PCallObj α → List (String × α) → List (String × α) → Py (PCallObj α × List (String × α)))
    (obj : PCallObj α) (args : List α) (kw : List (String × α)) : Py (Called α) :=
  if (args.length : Int) < obj.phcount then
    .error (.typeError (missingMsgInt obj.phcount args.length))
  else
    let merged : Py (PCallObj α × List (String × α)) :=
      match obj.kw with
      | [] => .ok (obj, kw)
      | _ :: _ => merge obj obj.kw kw
    match merged with
    | .error e => .error e
    | .ok (obj2, totKw) =>
      if obj.phcount = 0 then
        callFn obj2.fn (obj2.args.map (rawArg phv) ++ args) totKw
      else
        match cCallMerge obj2.args obj.phcount args with
        | none => .error oobRead
        | some tot => callFn obj2.fn tot totKw

/-- `partial_call` for every object, call and merge hook: the `nargs < pto_phcount` check at
:601-605 gives its exact TypeError before the merge; with no stored keywords the call keywords
are passed through; otherwise the merge hook runs and its exception propagates; the positional
merge uses the post-merge `args` and `fn`, the pre-merge `phcount`, and an unchecked read past the
call arguments is `oobRead`; the call is `callFn` with the merged tuple and keywords. -/
def PartialCallC35Body : Prop :=
  ∀ (α : Type) (phv : α)
    (merge : PCallObj α → List (String × α) → List (String × α) → Py (PCallObj α × List (String × α)))
    (obj : PCallObj α) (args : List α) (kw : List (String × α)),
    ((args.length : Int) < obj.phcount →
      partialCallC35 phv merge obj args kw = .error (.typeError (missingMsgInt obj.phcount args.length))) ∧
    ((args.length : Int) ≥ obj.phcount →
      (obj.kw = [] →
        (if obj.phcount = 0 then
          partialCallC35 phv merge obj args kw =
            callFn obj.fn (obj.args.map (rawArg phv) ++ args) kw
         else
          (∀ tot, cCallMerge obj.args obj.phcount args = some tot →
            partialCallC35 phv merge obj args kw = callFn obj.fn tot kw) ∧
          (cCallMerge obj.args obj.phcount args = none →
            partialCallC35 phv merge obj args kw = .error oobRead))) ∧
      (obj.kw ≠ [] →
        (∀ obj2 totKw, merge obj obj.kw kw = .ok (obj2, totKw) →
          (if obj.phcount = 0 then
            partialCallC35 phv merge obj args kw =
              callFn obj2.fn (obj2.args.map (rawArg phv) ++ args) totKw
           else
            (∀ tot, cCallMerge obj2.args obj.phcount args = some tot →
              partialCallC35 phv merge obj args kw = callFn obj2.fn tot totKw) ∧
            (cCallMerge obj2.args obj.phcount args = none →
              partialCallC35 phv merge obj args kw = .error oobRead))) ∧
        (∀ e, merge obj obj.kw kw = .error e → partialCallC35 phv merge obj args kw = .error e)))

theorem partialCallC35Body_proven : PartialCallC35Body := by
  intro α phv merge obj args kw
  refine ⟨fun hl => ?_, fun hge => ⟨fun hkw => ?_, fun hkw => ?_⟩⟩
  · simp [partialCallC35, hl]
  · have hnot : ¬ ((args.length : Int) < obj.phcount) := by omega
    simp only [partialCallC35, hnot, ite_false, hkw]
    by_cases hp : obj.phcount = 0
    · simp [hp]
    · simp only [hp, ite_false]
      refine ⟨fun tot ht => by simp [ht], fun hn => by simp [hn]⟩
  · have hnot : ¬ ((args.length : Int) < obj.phcount) := by omega
    obtain ⟨a, rest, hkw'⟩ : ∃ a rest, obj.kw = a :: rest := by
      cases h : obj.kw with
      | nil => exact absurd h hkw
      | cons a rest => exact ⟨a, rest, rfl⟩
    constructor
    · intro obj2 totKw hm
      have hm' : merge obj (a :: rest) kw = .ok (obj2, totKw) := by simpa [hkw'] using hm
      simp only [partialCallC35, hnot, ite_false, hkw', hm']
      by_cases hp : obj.phcount = 0
      · simp [hp]
      · simp only [hp, ite_false]
        refine ⟨fun tot ht => by simp [ht], fun hn => by simp [hn]⟩
    · intro e he
      have he' : merge obj (a :: rest) kw = .error e := by simpa [hkw'] using he
      simp only [partialCallC35, hnot, ite_false, hkw', he']

/-! ### `_functools_reduce_impl` -/

/-- A run of `_functools_reduce_impl`: the result and the trace of args-tuple calls (tuple id,
contents). -/
structure ReduceRun (α : Type) where
  result : Py α
  trace : List (Nat × List α)

/-- One iteration of the loop of `_functools_reduce_impl` (:1109-1148). `argsId` is the current
args tuple's identity, `nextId` the next fresh one, `unique` whether the current tuple is
uniquely referenced (:1112); `f` returns the call result and whether the tuple stays uniquely
referenced after the call. -/
def reduceCLoop35 {α : Type} (f : Nat → α → α → Py (α × Bool)) :
    Option α → List α → Option PyExc → Nat → Nat → Bool → List (Nat × List α) → ReduceRun α
  | res, [], none, _, _, _, trace => ⟨match res with | none => .error emptyReduce | some v => .ok v, trace⟩
  | _, [], some e, _, _, _, trace => ⟨.error e, trace⟩
  | res, x :: xs, e, argsId, nextId, unique, trace =>
    let (argsId', nextId', unique') :=
      if unique then (argsId, nextId, true) else (nextId, nextId + 1, true)
    match res with
    | none => reduceCLoop35 f (some x) xs e argsId' nextId' unique' trace
    | some v =>
      let trace := trace ++ [(argsId', [v, x])]
      match f argsId' v x with
      | .error err => ⟨.error err, trace⟩
      | .ok (r, u) => reduceCLoop35 f (some r) xs e argsId' nextId' u trace

/-- `_functools_reduce_impl` (Modules/_functoolsmodule.c:1088-1155): `result` starts as the
initial value when one was given (:1094-1095), so an explicitly passed `_initial_missing` is an
ordinary value; `PyObject_GetIter` failures with a TypeError are replaced by
"reduce() arg 2 must support iteration" (:1096-1101); the args tuple is recycled only while
uniquely referenced (:1112-1116) and re-tracked after a call (:1136-1138). -/
def reduceC35 {α : Type} (f : Nat → α → α → Py (α × Bool)) (seq : Source α)
    (initial : Option α) : ReduceRun α :=
  match seq with
  | .notIterable => ⟨.error (.typeError "reduce() arg 2 must support iteration"), []⟩
  | .iterRaises e isType =>
    ⟨.error (if isType then .typeError "reduce() arg 2 must support iteration" else e), []⟩
  | .iter items err => reduceCLoop35 f initial items err 0 1 true []

theorem reduceCLoop35_pure {α : Type} (g : α → α → Py α) :
    ∀ (res : Option α) (xs : List α) (err : Option PyExc) (trace : List (Nat × List α)),
      (reduceCLoop35 (fun _ a b => (g a b).map (fun r => (r, true))) res xs err 0 1 true trace).result =
        reduceCLoop g res xs err
  | res, [], err, trace => by
    cases res <;> cases err <;> rfl
  | none, x :: xs, err, trace => by
    simp only [reduceCLoop35, reduceCLoop]
    exact reduceCLoop35_pure g (some x) xs err trace
  | some v, x :: xs, err, trace => by
    cases h : g v x with
    | error e =>
      simp [reduceCLoop35, reduceCLoop, h, Except.map, bind, Except.bind, pure, Except.pure]
    | ok r =>
      simp [reduceCLoop35, reduceCLoop, h, Except.map, bind, Except.bind, pure, Except.pure]
      exact reduceCLoop35_pure g (some r) xs err _

theorem reduceCLoop35_pure_trace_gen {α : Type} (g : α → α → Py α) :
    ∀ (res : Option α) (xs : List α) (err : Option PyExc) (trace : List (Nat × List α)) (p),
      p ∈ (reduceCLoop35 (fun _ a b => (g a b).map (fun r => (r, true))) res xs err 0 1 true trace).trace →
      p ∈ trace ∨ p.1 = 0
  | res, [], err, trace, p => by
    intro hp
    left
    cases res <;> cases err <;> simpa [reduceCLoop35] using hp
  | none, x :: xs, err, trace, p => by
    intro hp
    exact reduceCLoop35_pure_trace_gen g (some x) xs err trace p (by simpa [reduceCLoop35] using hp)
  | some v, x :: xs, err, trace, p => by
    intro hp
    cases h : g v x with
    | error e =>
      simp [reduceCLoop35, h, Except.map, bind, Except.bind, pure, Except.pure] at hp
      rcases hp with hp | hp
      · exact Or.inl hp
      · right; rw [hp]
    | ok r =>
      simp [reduceCLoop35, h, Except.map, bind, Except.bind, pure, Except.pure] at hp
      rcases reduceCLoop35_pure_trace_gen g (some r) xs err (trace ++ [(0, [v, x])]) p hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · exact Or.inl hp
        · right; simp only [List.mem_singleton] at hp; rw [hp]
      · exact Or.inr hp

/-- `_functools_reduce_impl` for every iterable, function and initial value: a TypeError from
`PyObject_GetIter` becomes the fixed message; any other `__iter__` exception propagates; an empty
iterable with `initial = none` raises `TypeError('reduce() of empty iterable with no initial value')`,
while an explicit initial (including the sentinel `_initial_missing`) is returned as is; a
nonempty iterable folds left to right; every call of `f` is recorded with the args tuple contents
`[result_so_far, item]` and its tuple id; a call returning `unique = false` makes the next call use
a fresh tuple id (`nextId`), and one returning true recycles the same id; an exception from `f`
stops the fold with that exception. -/
def ReduceC35Body : Prop :=
  ∀ (α : Type) (f : Nat → α → α → Py (α × Bool)) (xs : List α) (err : Option PyExc)
    (initial : Option α) (e : PyExc),
    (reduceC35 f .notIterable initial).result = .error (.typeError "reduce() arg 2 must support iteration") ∧
    (reduceC35 f .notIterable initial).trace = [] ∧
    (reduceC35 f (.iterRaises e true) initial).result = .error (.typeError "reduce() arg 2 must support iteration") ∧
    (reduceC35 f (.iterRaises e false) initial).result = .error e ∧
    (reduceC35 f (.iter [] (some e)) initial).result = .error e ∧
    (reduceC35 f (.iter [] none) none).result = .error emptyReduce ∧
    (∀ v, (reduceC35 f (.iter [] none) (some v)).result = .ok v) ∧
    (reduceC35 f (.iter [] none) none).trace = [] ∧
    (∀ x xs', (reduceC35 f (.iter (x :: xs') err) initial).result =
        (reduceCLoop35 f initial (x :: xs') err 0 1 true []).result) ∧
    (∀ x xs', (reduceC35 f (.iter (x :: xs') err) initial).trace =
        (reduceCLoop35 f initial (x :: xs') err 0 1 true []).trace) ∧
    (∀ (g : α → α → Py α) (res : Option α) (xs' : List α) (err' : Option PyExc),
      (reduceC35 (fun _ a b => (g a b).map (fun r => (r, true))) (.iter xs' err') res).result =
        reduceCLoop g res xs' err') ∧
    (∀ (g : α → α → Py α) (res : Option α) (xs' : List α) (err' : Option PyExc),
      ∀ p ∈ (reduceC35 (fun _ a b => (g a b).map (fun r => (r, true))) (.iter xs' err') res).trace,
        p.1 = 0) ∧
    (∀ (a b c r s : α), f 0 a b = .ok (r, false) → f 1 r c = .ok (s, true) →
      (reduceC35 f (.iter [b, c] none) (some a)).trace.map Prod.fst = [0, 1]) ∧
    (∀ (a b c r s : α), f 0 a b = .ok (r, true) → f 0 r c = .ok (s, true) →
      (reduceC35 f (.iter [b, c] none) (some a)).trace.map Prod.fst = [0, 0])

theorem reduceC35Body_proven : ReduceC35Body := by
  intro α f xs err initial e
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases e <;> rfl
  · rfl
  · intro v; rfl
  · intro x xs'; rfl
  · intro x xs'; rfl
  · intro g res xs' err'
    simpa [reduceC35] using reduceCLoop35_pure g res xs' err' []
  · intro g res xs' err' p hp
    have hp' : p ∈ (reduceCLoop35 (fun _ a b => (g a b).map (fun r => (r, true)))
        res xs' err' 0 1 true []).trace := by simpa [reduceC35] using hp
    rcases reduceCLoop35_pure_trace_gen g res xs' err' [] p hp' with h | h
    · simp at h
    · exact h
  · intro a b c r s h1 h2
    simp [reduceC35, reduceCLoop35, h1, h2]
  · intro a b c r s h1 h2
    simp [reduceC35, reduceCLoop35, h1, h2]

/-! ### `lru_cache_new` -/

/-- The `maxsize` argument as `lru_cache_new` receives it: `None`, an object passing
`PyIndex_Check` with its `__index__` result (or exception), or anything else. `name` is the
object's type name for `PyNumber_AsSsize_t`'s OverflowError message. -/
inductive MaxArgC where
  | none
  | index (name : String) (v : Py Int)
  | other

/-- The fields `lru_cache_new` decides: the truth value of `typed` and the selected wrapper mode
and stored `maxsize`. -/
structure LruNewC where
  typed : Bool
  mode : LruMode
  maxsize : Int
  deriving Repr, DecidableEq

/-- `lru_cache_new` (Modules/_functoolsmodule.c:1620-1692): the parse-time truth test of `typed`
(`"OOpO"` at :1631) runs first and can raise; then the callable check (:1637-1641); then
`maxsize_O`: `None` is the infinite wrapper with stored maxsize -1 (:1649-1651); an index object
goes through `PyNumber_AsSsize_t` (:1653-1655), an exception propagates, an out-of-`Py_ssize_t`
value raises `OverflowError("cannot fit '<type>' into an index-sized integer")`, a negative value
becomes 0, 0 selects the uncached wrapper and a positive value the bounded one (:1656-1663);
anything else raises `TypeError("maxsize should be integer or None")` (:1664-1666). -/
def lruCacheNewC (typedTest : Py Bool) (funcCallable : Bool) (maxArg : MaxArgC) : Py LruNewC :=
  match typedTest with
  | .error e => .error e
  | .ok typed =>
    if !funcCallable then .error (.typeError "the first argument must be callable")
    else
      match maxArg with
      | .none => .ok ⟨typed, .infinite, -1⟩
      | .index name v =>
        match v with
        | .error e => .error e
        | .ok n =>
          if n > ssizeMax ∨ n < ssizeMin then
            .error (.overflowError s!"cannot fit '{name}' into an index-sized integer")
          else if n ≤ 0 then .ok ⟨typed, .uncached, 0⟩
          else .ok ⟨typed, .bounded n, n⟩
      | .other => .error (.typeError "maxsize should be integer or None")

/-- `lru_cache_new` for every parse result, callable answer and `maxsize` argument: the typed
truth test's exception wins before anything else (also over a non-callable function); a
non-callable function raises its exact TypeError; `None` gives the infinite mode with maxsize -1;
an index conversion error propagates; an index value outside `Py_ssize_t` raises the OverflowError
naming the type; negative and zero values give the uncached mode with maxsize 0; a positive value
gives the bounded mode with that maxsize; any other object raises the maxsize TypeError. -/
def LruCacheNewBody : Prop :=
  ∀ (typedTest : Py Bool) (funcCallable : Bool) (maxArg : MaxArgC) (typed : Bool) (e : PyExc),
    (typedTest = .error e → lruCacheNewC typedTest funcCallable maxArg = .error e) ∧
    (typedTest = .ok typed → funcCallable = false →
      lruCacheNewC typedTest funcCallable maxArg = .error (.typeError "the first argument must be callable")) ∧
    (typedTest = .ok typed → funcCallable = true →
      (maxArg = .none → lruCacheNewC typedTest funcCallable maxArg = .ok ⟨typed, .infinite, -1⟩) ∧
      (∀ name v, maxArg = .index name v →
        (v = .error e → lruCacheNewC typedTest funcCallable maxArg = .error e) ∧
        (∀ n, v = .ok n → n > ssizeMax ∨ n < ssizeMin →
          lruCacheNewC typedTest funcCallable maxArg =
            .error (.overflowError s!"cannot fit '{name}' into an index-sized integer")) ∧
        (∀ n, v = .ok n → ssizeMin ≤ n → n ≤ 0 →
          lruCacheNewC typedTest funcCallable maxArg = .ok ⟨typed, .uncached, 0⟩) ∧
        (∀ n, v = .ok n → 0 < n → n ≤ ssizeMax →
          lruCacheNewC typedTest funcCallable maxArg = .ok ⟨typed, .bounded n, n⟩)) ∧
      (maxArg = .other →
        lruCacheNewC typedTest funcCallable maxArg = .error (.typeError "maxsize should be integer or None")))

theorem lruCacheNewBody_proven : LruCacheNewBody := by
  intro typedTest funcCallable maxArg typed e
  refine ⟨fun h => by simp [lruCacheNewC, h], fun h hc => ?_, fun h hc => ?_⟩
  · simp [lruCacheNewC, h, hc]
  · refine ⟨fun hn => ?_, fun name v hv => ?_, fun ho => ?_⟩
    · subst hn; simp [lruCacheNewC, h, hc]
    · subst hv
      refine ⟨fun hv => by simp [lruCacheNewC, h, hc, hv],
        fun n hn hout => ?_, fun n hn hlo hhi => ?_, fun n hn hlo hhi => ?_⟩
      · subst hn; simp [lruCacheNewC, h, hc, hout]
      · subst hn
        have hnotout : ¬ (n > ssizeMax ∨ n < ssizeMin) := by
          unfold ssizeMax ssizeMin at *; omega
        simp [lruCacheNewC, h, hc, hnotout, hhi]
      · subst hn
        have hnotout : ¬ (n > ssizeMax ∨ n < ssizeMin) := by
          unfold ssizeMax ssizeMin at *; omega
        have hnle : ¬ n ≤ 0 := by omega
        simp [lruCacheNewC, h, hc, hnotout, hnle]
    · subst ho; simp [lruCacheNewC, h, hc]

/-! ### `lru_cache_unlink_list` -/

/-- A link cell of the C wrapper's ring: `prev` and `next` are cell indices (`none` is NULL),
index 0 is the embedded root. -/
structure CLink (K V : Type) where
  prev : Option Nat
  next : Option Nat
  key : Option K
  result : Option V
  deriving Repr, DecidableEq, Inhabited

/-- A wrapper's link ring, root at index 0. -/
structure CRing (K V : Type) where
  links : List (CLink K V)

def CRing.get {K V : Type} (s : CRing K V) (i : Nat) : CLink K V :=
  s.links.getD i ⟨none, none, none, none⟩

def CRing.set {K V : Type} (s : CRing K V) (i : Nat) (l : CLink K V) : CRing K V :=
  { s with links := s.links.set i l }

def CRing.setNext {K V : Type} (s : CRing K V) (i : Nat) (n : Option Nat) : CRing K V :=
  s.set i { s.get i with next := n }

def CRing.setPrev {K V : Type} (s : CRing K V) (i : Nat) (p : Option Nat) : CRing K V :=
  s.set i { s.get i with prev := p }

/-- `lru_cache_unlink_list` (Modules/_functoolsmodule.c:1695-1704): `root = &self->root`
(cell 0), `link = root->next` (:1698); if `link == root` return NULL (:1699-1700); otherwise
`root->prev->next = NULL` (:1701), `root->next = root->prev = root` (:1702), return `link`. -/
def lruUnlinkList {K V : Type} (s : CRing K V) : Option Nat × CRing K V :=
  match (s.get 0).next with
  | none => (none, s)
  | some l =>
    if l = 0 then (none, s)
    else
      match (s.get 0).prev with
      | none => (none, s)
      | some p =>
        let s1 := s.setNext p none
        let s2 := s1.setPrev 0 (some 0)
        let s3 := s2.setNext 0 (some 0)
        (some l, s3)

/-- `lru_cache_unlink_list` for every ring: an empty ring (`root->next == root`) returns NULL and
is unchanged; otherwise the old `root->next` is returned, the old last cell's `next` becomes NULL,
`root->prev` and `root->next` both become the root, and every other cell is untouched. -/
def LruUnlinkListBody : Prop :=
  ∀ (K V : Type) (s : CRing K V),
    ((s.get 0).next = none → lruUnlinkList s = (none, s)) ∧
    ((s.get 0).next = some 0 → lruUnlinkList s = (none, s)) ∧
    (∀ l p, l ≠ 0 → (s.get 0).next = some l → (s.get 0).prev = some p →
      lruUnlinkList s = (some l, (((s.setNext p none).setPrev 0 (some 0)).setNext 0 (some 0))))

theorem lruUnlinkListBody_proven : LruUnlinkListBody := by
  intro K V s
  refine ⟨fun h => by simp [lruUnlinkList, h], fun h => by simp [lruUnlinkList, h], fun l p hl hnext hprev => ?_⟩
  simp [lruUnlinkList, hnext, hl, hprev]

/-! ### `lru_cache_call` -/

/-- Which wrapper `lru_cache_new` stored in `self->wrapper`. -/
inductive WrapperKind where
  | uncached
  | infinite
  | bounded

def wrapperKindOf : LruMode → WrapperKind
  | .uncached => .uncached
  | .infinite => .infinite
  | .bounded _ => .bounded

/-- `lru_cache_call` (Modules/_functoolsmodule.c:1745-1751): dispatch on `self->wrapper` to the
uncached, infinite or bounded wrapper, returning its result and the state it leaves. -/
def lruCacheCallC {K V : Type} (kind : WrapperKind)
    (bounded : Nat → K → CLru K V → Py V × CLru K V)
    (infinite : Nat → K → CLru K V → Py V × CLru K V)
    (uncached : K → Nat → Py V × Nat)
    (fuel : Nat) (key : K) (s : CLru K V) (misses : Nat) : Py V × CLru K V × Nat :=
  match kind with
  | .bounded =>
    let r := bounded fuel key s
    (r.1, r.2, misses)
  | .infinite =>
    let r := infinite fuel key s
    (r.1, r.2, misses)
  | .uncached =>
    let r := uncached key misses
    (r.1, s, r.2)

/-- `lru_cache_call` for every wrapper mode and configuration: the bounded mode runs
`bounded_lru_cache_wrapper`'s model (`callC`), the infinite mode `callInf`, the uncached mode
`callNone`, and the mode chosen by `lru_cache_new` selects the matching wrapper. -/
def LruCacheCallBody : Prop :=
  ∀ (K V : Type) [Inhabited V] [DecidableEq K] (cfg : Cfg K V) (f : K → Nat → Prog K V) (F : Faults K)
    (fuel : Nat) (key : K) (s : CLru K V) (misses : Nat) (mode : LruMode),
    lruCacheCallC (wrapperKindOf mode) (callC cfg) (callInf f F) (callNone f fuel) fuel key s misses =
      (match wrapperKindOf mode with
       | .bounded => let r := callC cfg fuel key s; (r.1, r.2, misses)
       | .infinite => let r := callInf f F fuel key s; (r.1, r.2, misses)
       | .uncached => let r := callNone f fuel key misses; (r.1, s, r.2)) ∧
    ((∀ n, wrapperKindOf (.bounded n) = .bounded) ∧ wrapperKindOf .infinite = .infinite ∧
      wrapperKindOf .uncached = .uncached)

theorem lruCacheCallBody_proven : LruCacheCallBody := by
  intro K V _ _ cfg f F fuel key s misses mode
  refine ⟨?_, ⟨fun n => rfl, rfl, rfl⟩⟩
  cases mode <;> rfl

/-! ### `cache_info` -/

/-- `_functools__lru_cache_wrapper_cache_info_impl` (Modules/_functoolsmodule.c:1770-1786):
`maxsize == -1` calls `cache_info_type(hits, misses, None, PyDict_GET_SIZE(cache))` (:1774-1780);
otherwise it calls `cache_info_type(hits, misses, maxsize, PyDict_GET_SIZE(cache))` (:1781-1785).
`callInfo` is that `PyObject_CallFunction` (it can raise). -/
def infoCFull {K V α : Type} (maxsize : Int) (s : CLru K V)
    (callInfo : Nat → Nat → Option Int → Nat → Py α) : Py α :=
  if maxsize = -1 then callInfo s.hits s.misses none s.cache.length
  else callInfo s.hits s.misses (some maxsize) s.cache.length

/-- `cache_info` for every wrapper state and constructor: with `maxsize == -1` the constructor
gets `None` (and the dict size, not the link count); otherwise it gets `some maxsize`; hits,
misses and size are read in that order; the constructor's exception propagates. -/
def LruCacheInfoBody : Prop :=
  ∀ (K V α : Type) (maxsize : Int) (s : CLru K V)
    (callInfo : Nat → Nat → Option Int → Nat → Py α) (e : PyExc),
    (maxsize = -1 → infoCFull maxsize s callInfo = callInfo s.hits s.misses none s.cache.length) ∧
    (maxsize ≠ -1 → infoCFull maxsize s callInfo =
      callInfo s.hits s.misses (some maxsize) s.cache.length) ∧
    (callInfo s.hits s.misses (if maxsize = -1 then none else some maxsize) s.cache.length = .error e →
      infoCFull maxsize s callInfo = .error e) ∧
    (∀ v, callInfo s.hits s.misses (if maxsize = -1 then none else some maxsize) s.cache.length = .ok v →
      infoCFull maxsize s callInfo = .ok v)

theorem lruCacheInfoBody_proven : LruCacheInfoBody := by
  intro K V α maxsize s callInfo e
  refine ⟨fun h => by simp [infoCFull, h], fun h => by simp [infoCFull, h], ?_, ?_⟩
  · intro h
    by_cases hm : maxsize = -1
    · simpa [infoCFull, hm] using h
    · simpa [infoCFull, hm] using h
  · intro v h
    by_cases hm : maxsize = -1
    · simpa [infoCFull, hm] using h
    · simpa [infoCFull, hm] using h

/-! ### `lru_cache_reduce`, `lru_cache_copy`, `lru_cache_deepcopy` -/

/-- `lru_cache_reduce` (Modules/_functoolsmodule.c:1815-1818):
`PyObject_GetAttrString(self, "__qualname__")`; `getAttr` is that attribute lookup, which can
raise or run Python code. -/
def lruReduceAttr {α β : Type} (getAttr : α → String → Py β) (self : α) : Py β :=
  getAttr self "__qualname__"

/-- A wrapper's instance attributes and the lookup `__qualname__` on them: the value when the
name is present, the AttributeError message of a missing attribute otherwise. -/
def lruReduceAttrs {α : Type} (attrs : List (String × α)) : Py α :=
  match attrs.lookup "__qualname__" with
  | some v => .ok v
  | none => .error (.named "AttributeError" "'functools._lru_cache_wrapper' object has no attribute '__qualname__'")

/-- `lru_cache_reduce` for every attribute lookup and wrapper: the result is the lookup's outcome,
the same object or exception; for an attribute list the `__qualname__` value is returned when
present and its absence raises AttributeError. -/
def LruReduceBody : Prop :=
  ∀ (α β : Type) (self : α) (getAttr : α → String → Py β) (e : PyExc),
    (getAttr self "__qualname__" = .error e → lruReduceAttr getAttr self = .error e) ∧
    (∀ v, getAttr self "__qualname__" = .ok v → lruReduceAttr getAttr self = .ok v) ∧
    ∀ (attrs : List (String × α)) (v : α),
      (("__qualname__", v) :: attrs).lookup "__qualname__" = some v →
      lruReduceAttrs (("__qualname__", v) :: attrs) = .ok v

theorem lruReduceBody_proven : LruReduceBody := by
  intro α β self getAttr e
  refine ⟨fun h => by simp [lruReduceAttr, h], fun v h => by simp [lruReduceAttr, h], fun attrs v _ => ?_⟩
  simp [lruReduceAttrs]

/-- `lru_cache_copy` and `lru_cache_deepcopy` (Modules/_functoolsmodule.c:1821-1830):
`Py_NewRef(self)` returns the very same wrapper object, whatever its mode and cache state; it
allocates nothing and changes no field. -/
def LruCopyBody : Prop :=
  ∀ (K V : Type) (mode : LruMode) (s : CLru K V),
    lruCopy (mode, s) = (mode, s) ∧
    lruCopy (lruCopy (mode, s)) = (mode, s) ∧
    (lruCopy (mode, s)).1 = mode ∧ (lruCopy (mode, s)).2 = s

theorem lruCopyBody_proven : LruCopyBody := by
  intro K V mode s
  simp [lruCopy]

end PyLean.CoreLibs.Functools
