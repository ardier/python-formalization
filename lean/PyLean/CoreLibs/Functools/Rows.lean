import PyLean.CoreLibs.Functools.DescrProps
import PyLean.CoreLibs.Functools.LruPtrProps
import PyLean.CoreLibs.Functools.CompareProps
import PyLean.CoreLibs.Functools.PartialProps
import PyLean.TypeObj.Wrappers
import PyLean.TypeObj.Interp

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

/-- `PyObject_ClearWeakRefs` (`Objects/weakrefobject.c:1038-1117`): the weakref list is
cleared first, then each weakref's callback is called in list order (head first) with the
object's fields still held (`obj`); a callback exception is reported unraisable and does not
stop the remaining callbacks (`handle_callback`, :1016-1029). -/
def clearWeakrefs {W β Obj : Type} (call : β → Obj → W → W) (obj : Obj)
    (wrs : List β) (w : W) : W :=
  wrs.foldl (fun w cb => call cb obj w) w

/-- The four reference fields `partial_clear` clears in order (`Modules/_functoolsmodule.c:
325-333`): each is `none` for a NULL field, or its decref effect on the world (finalizers are
the callbacks). -/
structure PartialObj (W : Type) where
  fn : Option (W → W)
  args : Option (W → W)
  kw : Option (W → W)
  dict : Option (W → W)

structure PartialDeallocState (W β : Type) where
  obj : PartialObj W
  wrs : List β
  world : W

/-- `partial_clear` (:325-333): `Py_CLEAR(pto->fn)`, then `args`, then `kw`, then `dict`. -/
def partialClear {W : Type} (o : PartialObj W) (w : W) : W :=
  let w1 := match o.fn with | some f => f w | none => w
  let w2 := match o.args with | some f => f w1 | none => w1
  let w3 := match o.kw with | some f => f w2 | none => w2
  match o.dict with | some f => f w3 | none => w3

/-- `partial_dealloc` (Modules/_functoolsmodule.c:348-357): untrack (no visible effect),
`FT_CLEAR_WEAKREFS` (:353: weakref list cleared, callbacks run with the fields still held),
then `partial_clear` (:354) clears fn, args, kw, dict in that order, then `tp_free` and
`Py_DECREF(tp)` (:355-356, no visible effect). -/
def partialDealloc {W β : Type} (call : β → PartialObj W → W → W)
    (s : PartialDeallocState W β) : PartialDeallocState W β :=
  let w0 := if s.wrs = [] then s.world else clearWeakrefs call s.obj s.wrs s.world
  let w1 := partialClear s.obj w0
  { obj := ⟨none, none, none, none⟩, wrs := [], world := w1 }

/-- `partial_dealloc` for every world, weakref list and field effects: the weakref list is
cleared and the callbacks run in list order with the fields still held before any field is
released; the fields are cleared in the C order fn, args, kw, dict (a NULL field releases
nothing); the final object has no fields and no weakrefs. -/
def PartialDeallocOrder : Prop :=
  ∀ (W β : Type) (call : β → PartialObj W → W → W)
    (obj : PartialObj W) (wrs : List β) (w : W),
    let s : PartialDeallocState W β := { obj := obj, wrs := wrs, world := w }
    let w0 := if wrs = [] then w else clearWeakrefs call obj wrs w
    (partialDealloc call s).wrs = [] ∧
    (partialDealloc call s).obj = ⟨none, none, none, none⟩ ∧
    (partialDealloc call s).world = partialClear obj w0 ∧
    (∀ f a k d, obj = ⟨some f, some a, some k, some d⟩ →
      (partialDealloc call s).world = d (k (a (f w0)))) ∧
    (obj = ⟨none, none, none, none⟩ → (partialDealloc call s).world = w0) ∧
    (∀ c1 c2, wrs = [c1, c2] →
      (partialDealloc call s).world =
        partialClear obj (call c2 obj (call c1 obj w))) ∧
    (∀ c1, wrs = [c1] →
      (partialDealloc call s).world = partialClear obj (call c1 obj w))

theorem partialDeallocOrder_proven : PartialDeallocOrder := by
  intro W β call obj wrs w
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro f a k d h; subst h; rfl
  · intro h; subst h; simp [partialDealloc, partialClear]
  · intro c1 c2 h; subst h; simp [partialDealloc, clearWeakrefs, List.foldl]
  · intro c1 h; subst h; simp [partialDealloc, clearWeakrefs, List.foldl]

/-- The fields `lru_cache_tp_clear` clears (`Modules/_functoolsmodule.c:1716-1727`): the
detached link chain (`ring`) and the six `Py_CLEAR` fields in order. -/
structure LruObj (W : Type) where
  /-- `root->next != root`: the ring has links (`lru_cache_unlink_list`, :1695-1704). -/
  ringLinked : Bool
  /-- The link chain from `root->next` on, each link's decref effect in walk order. -/
  ring : List (W → W)
  cache : Option (W → W)
  func : Option (W → W)
  kwd_mark : Option (W → W)
  lru_list_elem_type : Option (W → W)
  cache_info_type : Option (W → W)
  dict : Option (W → W)

structure LruDeallocState (W β : Type) where
  obj : LruObj W
  wrs : List β
  world : W

/-- `lru_cache_tp_clear` (:1716-1727): `lru_cache_unlink_list(self)` detaches the ring (no
links when `root->next == root`), then `Py_CLEAR(cache)`, `func`, `kwd_mark`,
`lru_list_elem_type`, `cache_info_type`, `dict`, then `lru_cache_clear_list(list)` releases
the detached chain left to right. -/
def lruCacheClear {W : Type} (o : LruObj W) (w : W) : W :=
  let detached := if o.ringLinked then o.ring else []
  let w1 := match o.cache with | some f => f w | none => w
  let w2 := match o.func with | some f => f w1 | none => w1
  let w3 := match o.kwd_mark with | some f => f w2 | none => w2
  let w4 := match o.lru_list_elem_type with | some f => f w3 | none => w3
  let w5 := match o.cache_info_type with | some f => f w4 | none => w4
  let w6 := match o.dict with | some f => f w5 | none => w5
  detached.foldl (fun w rel => rel w) w6

/-- `lru_cache_dealloc` (Modules/_functoolsmodule.c:1731-1742): untrack (no visible
effect), `FT_CLEAR_WEAKREFS` (:1737: weakref list cleared, callbacks run with the fields
still held), `lru_cache_tp_clear` (:1739), `tp_free` and `Py_DECREF(tp)` (:1740-1741, no
visible effect). -/
def lruCacheDealloc {W β : Type} (call : β → LruObj W → W → W)
    (s : LruDeallocState W β) : LruDeallocState W β :=
  let w0 := if s.wrs = [] then s.world else clearWeakrefs call s.obj s.wrs s.world
  let w1 := lruCacheClear s.obj w0
  { obj := ⟨false, [], none, none, none, none, none, none⟩, wrs := [], world := w1 }

/-- `lru_cache_dealloc` for every world, weakref list and field effects: the weakref list
is cleared and the callbacks run in list order with the fields still held before any field
is released; `lru_cache_tp_clear` then unlinks the ring (no links when `ringLinked` is
false), clears cache, func, kwd_mark, lru_list_elem_type, cache_info_type and dict in that
order, and releases the detached link chain left to right; the final object has no fields,
no ring and no weakrefs. -/
def LruCacheDeallocOrder : Prop :=
  ∀ (W β : Type) (call : β → LruObj W → W → W)
    (obj : LruObj W) (wrs : List β) (w : W),
    let s : LruDeallocState W β := { obj := obj, wrs := wrs, world := w }
    let w0 := if wrs = [] then w else clearWeakrefs call obj wrs w
    (lruCacheDealloc call s).wrs = [] ∧
    (lruCacheDealloc call s).obj = ⟨false, [], none, none, none, none, none, none⟩ ∧
    (lruCacheDealloc call s).world = lruCacheClear obj w0 ∧
    (∀ c1 c2, wrs = [c1, c2] →
      (lruCacheDealloc call s).world =
        lruCacheClear obj (call c2 obj (call c1 obj w))) ∧
    (obj.ringLinked = false → (lruCacheDealloc call s).world = lruCacheClear { obj with ring := [] } w0) ∧
    (∀ c f u k l ci d r1 r2,
      obj = ⟨c, [r1, r2], some f, some u, some k, some l, some ci, some d⟩ →
      (lruCacheDealloc call s).world =
        if c then r2 (r1 (d (ci (l (k (u (f w0)))))))
        else d (ci (l (k (u (f w0)))))) ∧
    (∀ c f u k l ci d,
      obj = ⟨c, [], some f, some u, some k, some l, some ci, some d⟩ →
      (lruCacheDealloc call s).world = d (ci (l (k (u (f w0))))))

theorem lruCacheDeallocOrder_proven : LruCacheDeallocOrder := by
  intro W β call obj wrs w
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 h; subst h; simp [lruCacheDealloc, clearWeakrefs, List.foldl]
  · intro h; simp [lruCacheDealloc, lruCacheClear, h]
  · intro c f u k l ci d r1 r2 h; subst h
    simp [lruCacheDealloc, lruCacheClear, List.foldl]
    cases c <;> rfl
  · intro c f u k l ci d h; subst h
    simp [lruCacheDealloc, lruCacheClear, List.foldl]

/-! ### `partial_setvectorcall` -/

/-- The value stored in `pto->vectorcall`: `NULL`, or `partial_vectorcall`. -/
inductive VSlot where
  | none
  | vectorcall
  deriving Repr, DecidableEq

/-- `PyVectorcall_Function(fn)`, `Include/internal/pycore_call.h:91-106`: non-NULL exactly
when `Py_TYPE(fn)` has `Py_TPFLAGS_HAVE_VECTORCALL` and its vectorcall field is non-NULL.
`vcBase id` is that answer for the base callables (a Python function or a type has it; an
instance whose `__call__` is a Python slot does not); a `fails` callable carries its answer in
`vc`; a bound method has `method_vectorcall` (`Objects/classobject.c:81`); a partial subclass
that overrides `__call__` (`pobj (some _)`) does not inherit the flag (`Objects/typeobject.c:
9005-9009`, cleared at `:12129-12133`), so it has no vectorcall function; an exact partial or a
subclass without `__call__` (`pobj none`) has the `pto->vectorcall` its `partial_new` set from its
own `fn` (`Modules/_functoolsmodule.c:575-587, :320`), which is `fnVectorcall` of that `fn`; a
non-callable has none. -/
def fnVectorcall {α : Type} (vcBase : Nat → Bool) : Fn α → Bool
  | .base id => vcBase id
  | .notCallable => false
  | .fails _ vc => vc
  | .bound _ _ => true
  | .pobj (some _) _ _ _ _ _ => false
  | .pobj none _ inner _ _ _ => fnVectorcall vcBase inner

/-- `partial_setvectorcall` (Modules/_functoolsmodule.c:575-587): `PyVectorcall_Function(pto->fn)`
on the wrapped function `func`; NULL stores NULL (:577-579), non-NULL stores `partial_vectorcall`
(:584-586). -/
def partialSetVectorcall {α : Type} (vcBase : Nat → Bool) (func : Fn α) : VSlot :=
  if fnVectorcall vcBase func then .vectorcall else .none

/-- The call through the selected slot: `partial_vectorcall` when the slot holds it, otherwise
`partial_call`. -/
def dispatchVSlot {α : Type} (slot : VSlot) (phv : α) (offset : Bool) (func : Fn α)
    (pargs : List (PArg α)) (pkw : List (String × α)) (ph : Nat) (args : List α)
    (kw : List (String × α)) : Py (Called α) :=
  match slot with
  | .vectorcall => partialVectorcall phv offset func pargs pkw ph args kw
  | .none => partialCallC func pargs pkw ph args kw

/-- `partial_setvectorcall` for every wrapped function: the slot is `partial_vectorcall` exactly
when `PyVectorcall_Function` finds a slot on `pto->fn`, and a call through the slot runs
`partial_vectorcall` on that branch and `partial_call` on the other; on a well-formed partial the
two paths agree (`partialVectorcall_spec`), so the choice only matters for stale `__setstate__`
states. The structural cases pin `fnVectorcall` (not-callable and partial-without-slot: NULL; bound
method: non-NULL; partial: its `fn`'s answer). -/
def PartialSetvectorcallBody : Prop :=
  ∀ (α : Type) (vcBase : Nat → Bool) (phv : α) (offset : Bool) (func : Fn α)
    (pargs : List (PArg α)) (pkw : List (String × α)) (ph : Nat) (args : List α)
    (kw : List (String × α)),
    (fnVectorcall vcBase func = true →
      partialSetVectorcall vcBase func = .vectorcall ∧
      dispatchVSlot (partialSetVectorcall vcBase func) phv offset func pargs pkw ph args kw =
        partialVectorcall phv offset func pargs pkw ph args kw) ∧
    (fnVectorcall vcBase func = false →
      partialSetVectorcall vcBase func = .none ∧
      dispatchVSlot (partialSetVectorcall vcBase func) phv offset func pargs pkw ph args kw =
        partialCallC func pargs pkw ph args kw) ∧
    (PWf pargs ph → KwOk kw →
      dispatchVSlot (partialSetVectorcall vcBase func) phv offset func pargs pkw ph args kw =
        partialVectorcall phv offset func pargs pkw ph args kw ∧
      dispatchVSlot (partialSetVectorcall vcBase func) phv offset func pargs pkw ph args kw =
        partialCallC func pargs pkw ph args kw) ∧
    partialSetVectorcall (α := α) vcBase (.notCallable : Fn α) = .none ∧
    partialSetVectorcall (α := α) (fun _ => true) (.base 0 : Fn α) = .vectorcall ∧
    partialSetVectorcall (α := α) (fun _ => false) (.base 0 : Fn α) = .none ∧
    (∀ f s, partialSetVectorcall (α := α) vcBase (.bound f s : Fn α) = .vectorcall) ∧
    (∀ e vc, partialSetVectorcall (α := α) vcBase (.fails e vc : Fn α) =
      if vc then .vectorcall else .none) ∧
    (∀ o d g a k p, partialSetVectorcall (α := α) vcBase (.pobj (some o) d g a k p : Fn α) = .none) ∧
    (∀ d g a k p, partialSetVectorcall (α := α) vcBase (.pobj none d g a k p : Fn α) =
      partialSetVectorcall (α := α) vcBase g)

theorem partialSetVectorcallBody_proven : PartialSetvectorcallBody := by
  unfold PartialSetvectorcallBody
  intro α vcBase phv offset func pargs pkw ph args kw
  refine ⟨fun h => ?_, fun h => ?_, fun hw hk => ?_, rfl, rfl, rfl, fun f s => rfl,
    fun e vc => ?_, fun o d g a k p => rfl, fun d g a k p => rfl⟩
  · refine ⟨by simp [partialSetVectorcall, h], ?_⟩
    have hs : partialSetVectorcall vcBase func = .vectorcall := by simp [partialSetVectorcall, h]
    rw [hs]
    rfl
  · refine ⟨by simp [partialSetVectorcall, h], ?_⟩
    have hs : partialSetVectorcall vcBase func = .none := by simp [partialSetVectorcall, h]
    rw [hs]
    rfl
  · have hc := partialVectorcall_spec phv offset func pargs pkw kw ph args hw hk
    constructor
    · by_cases h : fnVectorcall vcBase func = true
      · have hs : partialSetVectorcall vcBase func = .vectorcall := by simp [partialSetVectorcall, h]
        rw [hs]
        rfl
      · have hf : fnVectorcall vcBase func = false := by
          cases hb : fnVectorcall vcBase func <;> simp_all
        have hs : partialSetVectorcall vcBase func = .none := by simp [partialSetVectorcall, hf]
        rw [hs]
        change partialCallC func pargs pkw ph args kw =
          partialVectorcall phv offset func pargs pkw ph args kw
        rw [← hc]
    · by_cases h : fnVectorcall vcBase func = true
      · have hs : partialSetVectorcall vcBase func = .vectorcall := by simp [partialSetVectorcall, h]
        rw [hs]
        change partialVectorcall phv offset func pargs pkw ph args kw =
          partialCallC func pargs pkw ph args kw
        rw [hc]
      · have hf : fnVectorcall vcBase func = false := by
          cases hb : fnVectorcall vcBase func <;> simp_all
        have hs : partialSetVectorcall vcBase func = .none := by simp [partialSetVectorcall, hf]
        rw [hs]
        rfl
  · cases vc <;> simp [partialSetVectorcall, fnVectorcall]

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
states of `__setstate__` can drive it negative), the type allocated by `type->tp_alloc(type, 0)`
(:226, `override`), the stored `placeholder` (:231) and the `vectorcall` slot set at :320. -/
structure PObjC (α : Type) where
  fn : Fn α
  args : List (PArg α)
  kw : List (String × α)
  phcount : Int
  override : Option Nat := none
  placeholder : PArg α := .ph
  vectorcall : VSlot := .none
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

/-- `PyDict_Copy(pto_kw)` then `PyDict_Merge(..., kw, 1)` (:295-313): with no stored keywords the
call's keywords are the result; with no call keywords the stored dict is copied; otherwise the
fallible merge hook runs and its exception propagates. -/
def mergeKwC {α : Type} (merge : List (String × α) → List (String × α) → Py (List (String × α)))
    (pkw kw' : List (String × α)) : Py (List (String × α)) :=
  if pkw.isEmpty then .ok kw'
  else if kw'.isEmpty then .ok pkw
  else merge pkw kw'

/-- `partial_new` (Modules/_functoolsmodule.c:161-322): `new_nargs = PyTuple_GET_SIZE(args) - 1 < 0`
is the at-least-one-argument TypeError (:168-172); validation (:174-204); flattening when `func` is
a `partial` whose `__dict__` was never created (:212-223, :247-279), the keyword merge (:295-313),
the `tp_alloc` result type `outer` (:226), the placeholder store (:231) and the vectorcall store
(:320). -/
def partialNewC35 {α : Type} (vcBase : Nat → Bool)
    (merge : List (String × α) → List (String × α) → Py (List (String × α)))
    (outer : Option Nat) (func : Option (Fn α)) (args : List (PArg α))
    (kw : List (String × PArg α)) : Py (PObjC α) := do
  let some func := func | .error (.typeError "type 'partial' takes at least one argument")
  let kw' ← validateNew func args kw
  let newPh := phCount args.dropLast
  let mk (f : Fn α) (a : List (PArg α)) (k : List (String × α)) (ph : Int) : PObjC α :=
    { fn := f, args := a, kw := k, phcount := ph, override := outer,
      placeholder := .ph, vectorcall := partialSetVectorcall vcBase f }
  match func with
  | .pobj _ none inner pargs pkw pph =>
    if pph > 0 ∧ !args.isEmpty then
      let newN := args.length
      let tot := pargs.length + (if newN > pph then newN - pph else 0)
      match cFlattenLoop pargs args tot 0 0 (pph : Int) [] with
      | none => .error oobNewArgs
      | some (totArgs, pph') =>
        let kwRes ← mergeKwC merge pkw kw'
        pure (mk inner totArgs kwRes (pph' + (newPh : Int)))
    else
      let kwRes ← mergeKwC merge pkw kw'
      pure (mk inner (pargs ++ args) kwRes ((pph : Int) + (newPh : Int)))
  | _ => pure (mk func args kw' (newPh : Int))

/-- `partial_new` for every merge hook, function, argument list and keyword list: an empty args
tuple (`func = none`) raises `TypeError("type 'partial' takes at least one argument")` before
anything else (:168-172); the three validation errors come in the C order (:174-204); a non-partial
or a partial with an instance `__dict__` keeps `func` and stores `new_args` with
`phcount = phcount(new_args)` (:280-283); a partial without `__dict__` with
`pto_phcount > 0` and nonempty new args runs the index loop (:247-279), giving its exact result and
`phcount = pto_phcount_after_loop + phcount`; a read past `new_args` is `oobNewArgs`; otherwise the
stored args are concatenated and `phcount` is the sum (:284-293); the keyword merge failure
propagates (:309-312), and its success is `mergeKwC`; every successful result has `override =
outer`, `placeholder = .ph` (:231) and `vectorcall = partialSetVectorcall vcBase fn` (:320). -/
def PartialNewC35Body : Prop :=
  ∀ (α : Type) (vcBase : Nat → Bool)
    (merge : List (String × α) → List (String × α) → Py (List (String × α)))
    (outer : Option Nat) (func : Option (Fn α)) (args : List (PArg α)) (kw : List (String × PArg α)),
    (func = none →
      partialNewC35 vcBase merge outer func args kw =
        .error (.typeError "type 'partial' takes at least one argument")) ∧
    (∀ f, func = some f → f.isCallable = false →
      partialNewC35 vcBase merge outer func args kw =
        .error (.typeError "the first argument must be callable")) ∧
    (∀ f, func = some f → f.isCallable = true → trailingPh args = true →
      partialNewC35 vcBase merge outer func args kw = .error (.typeError trailingMsg)) ∧
    (∀ f, func = some f → f.isCallable = true → trailingPh args = false → kwVals kw = none →
      partialNewC35 vcBase merge outer func args kw = .error (.typeError kwPhMsg)) ∧
    (∀ f kw', func = some f → f.isCallable = true → trailingPh args = false → kwVals kw = some kw' →
      let newPh := phCount args.dropLast
      let mk (g : Fn α) (a : List (PArg α)) (k : List (String × α)) (ph : Int) : PObjC α :=
        { fn := g, args := a, kw := k, phcount := ph, override := outer,
          placeholder := .ph, vectorcall := partialSetVectorcall vcBase g }
      -- non-partial, or a partial with an instance __dict__
      ((∀ o g pargs pkw pph, f ≠ .pobj o none g pargs pkw pph) →
        partialNewC35 vcBase merge outer func args kw = .ok (mk f args kw' (newPh : Int))) ∧
      -- a partial without __dict__, with pto_phcount > 0 and nonempty new args
      (∀ o g pargs pkw pph, f = .pobj o none g pargs pkw pph →
        pph > 0 → args ≠ [] →
        let tot := pargs.length + (if pph < args.length then args.length - pph else 0)
        (cFlattenLoop pargs args tot 0 0 (pph : Int) [] = none →
          partialNewC35 vcBase merge outer func args kw = .error oobNewArgs) ∧
        (∀ totArgs pph', cFlattenLoop pargs args tot 0 0 (pph : Int) [] = some (totArgs, pph') →
          (∀ k, mergeKwC merge pkw kw' = .ok k →
            partialNewC35 vcBase merge outer func args kw =
              .ok (mk g totArgs k (pph' + (newPh : Int)))) ∧
          (∀ e, mergeKwC merge pkw kw' = .error e →
            partialNewC35 vcBase merge outer func args kw = .error e))) ∧
      -- a partial without __dict__ in the other branch: concat and sum the counts
      (∀ o g pargs pkw pph, f = .pobj o none g pargs pkw pph →
        ¬ (pph > 0 ∧ args ≠ []) →
        (∀ k, mergeKwC merge pkw kw' = .ok k →
          partialNewC35 vcBase merge outer func args kw =
            .ok (mk g (pargs ++ args) k ((pph : Int) + (newPh : Int)))) ∧
        (∀ e, mergeKwC merge pkw kw' = .error e →
          partialNewC35 vcBase merge outer func args kw = .error e)))

theorem partialNewC35Body_proven : PartialNewC35Body := by
  intro α vcBase merge outer func args kw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hnone
    simp [partialNewC35, hnone]
  · intro f hf hc
    subst hf
    simp [partialNewC35, hc, validateNew, bind, Except.bind]
  · intro f hf hc ht
    subst hf
    simp [partialNewC35, validateNew, hc, ht, bind, Except.bind]
  · intro f hf hc ht hk
    subst hf
    simp [partialNewC35, validateNew, hc, ht, hk, bind, Except.bind]
  · intro f kw' hf hc ht hk
    subst hf
    refine ⟨?_, ?_, ?_⟩
    · intro hne
      cases f with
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

theorem cCallFirst_eq_cMergeLoop {α : Type} (args : List α) :
    ∀ (pargs : List (PArg α)) (j : Nat),
      cCallFirst pargs j args = cMergeLoop args pargs j
  | [], j => rfl
  | .ph :: rest, j => by
    cases h : args[j]? with
    | none => simp [cCallFirst, cMergeLoop, h]
    | some a =>
      simp only [cCallFirst, cMergeLoop, h, cCallFirst_eq_cMergeLoop args rest (j + 1)]
      cases cMergeLoop args rest (j + 1) <;> rfl
  | .val v :: rest, j => by
    simp only [cCallFirst, cMergeLoop, cCallFirst_eq_cMergeLoop args rest j]
    cases cMergeLoop args rest j <;> rfl

/-- The C loop of `partial_call` and the shared merge loop of `partialCallC`/`partial_vectorcall`
are the same loop (`Modules/_functoolsmodule.c:645-660`). -/
theorem cCallMerge_eq_cMerge {α : Type} (pargs : List (PArg α)) (ph : Nat) (args : List α)
    (hph : ph ≤ args.length) :
    cCallMerge pargs (ph : Int) args = cMerge pargs ph args := by
  unfold cCallMerge cMerge
  rw [cCallFirst_eq_cMergeLoop args pargs 0]
  cases h : cMergeLoop args pargs 0 with
  | none => rfl
  | some p =>
    obtain ⟨h0, j⟩ := p
    have hextra : ¬ ((args.length : Int) - (ph : Int) < 0) := by omega
    have hnat : (((args.length : Int) - (ph : Int)).toNat) = args.length - ph := by omega
    simp [h, hextra, hnat]

/-- On a well-formed partial (`ph = phcount`) with enough call arguments, C's positional merge
fills the placeholders left to right and yields `fillCall` (`Modules/_functoolsmodule.c:633-661`). -/
theorem cCallMerge_fillCall {α : Type} (pargs : List (PArg α)) (args : List α)
    (h : phCount pargs ≤ args.length) :
    cCallMerge pargs (phCount pargs : Int) args = some (fillCall pargs args) := by
  rw [cCallMerge_eq_cMerge pargs (phCount pargs) args h]
  exact cMerge_ok pargs args h

/-- `partial_call` (Modules/_functoolsmodule.c:592-675): `pto_phcount` is read at :600 and
`nargs < pto_phcount` raises before any keyword work (:601-605); with stored keywords empty the
call keywords pass through (:610-612); otherwise `PyDict_Copy(pto->kw)` then `PyDict_Merge(...,
kwargs, 1)` (:618-629) copies the stored keywords and overlays the call keywords, i.e. `mergeKw`
(later keys override stored ones; keys stay strings, so no user code runs); the positional merge
(:633-661) fills stored placeholders from the call arguments left to right, reading past the end
of the call arguments as `oobRead`; the call uses the stored function (:671). `phv` is the
`Placeholder` object passed through when `phcount == 0` (:664). -/
def partialCallC35 {α : Type} (phv : α) (obj : PCallObj α)
    (args : List α) (kw : List (String × α)) : Py (Called α) :=
  if (args.length : Int) < obj.phcount then
    .error (.typeError (missingMsgInt obj.phcount args.length))
  else
    let totKw := if obj.kw = [] then kw else mergeKw obj.kw kw
    if obj.phcount = 0 then
      callFn obj.fn (obj.args.map (rawArg phv) ++ args) totKw
    else
      match cCallMerge obj.args obj.phcount args with
      | none => .error oobRead
      | some tot => callFn obj.fn tot totKw

/-- `partial_call` for every object, call and keyword list: the `nargs < pto_phcount` check at
:601-605 gives its exact TypeError before any keyword merge; with stored keywords empty the call
keywords pass through and otherwise `mergeKw` overlays them on the stored ones (later call keywords
win); the positional merge uses the pre-merge `phcount` and the C loops, with an unchecked read past
the call arguments as `oobRead`; the call is `callFn` with the merged tuple and keywords. On a
well-formed partial (`phcount = phCount args`, no trailing Placeholder) the result is the documented
one: placeholders filled left to right from the call arguments (`fillCall`), call keywords
overriding stored ones, and equal to `partialCallC` with the same arguments. -/
def PartialCallC35Body : Prop :=
  ∀ (α : Type) (phv : α) (obj : PCallObj α) (args : List α) (kw : List (String × α)),
    let totKw := if obj.kw = [] then kw else mergeKw obj.kw kw
    ((args.length : Int) < obj.phcount →
      partialCallC35 phv obj args kw = .error (.typeError (missingMsgInt obj.phcount args.length))) ∧
    (¬ ((args.length : Int) < obj.phcount) →
      (obj.phcount = 0 →
        partialCallC35 phv obj args kw = callFn obj.fn (obj.args.map (rawArg phv) ++ args) totKw) ∧
      (obj.phcount ≠ 0 →
        (∀ tot, cCallMerge obj.args obj.phcount args = some tot →
          partialCallC35 phv obj args kw = callFn obj.fn tot totKw) ∧
        (cCallMerge obj.args obj.phcount args = none →
          partialCallC35 phv obj args kw = .error oobRead)) ∧
      (obj.phcount = (phCount obj.args : Int) → trailingPh obj.args = false →
        partialCallC35 phv obj args kw =
          callFn obj.fn (fillCall obj.args args) totKw ∧
        partialCallC35 phv obj args kw =
          partialCallC obj.fn obj.args obj.kw (phCount obj.args) args kw))

theorem partialCallC35Body_proven : PartialCallC35Body := by
  intro α phv obj args kw
  refine ⟨fun hl => ?_, fun hge => ?_⟩
  · simp [partialCallC35, hl]
  · have hnot : ¬ ((args.length : Int) < obj.phcount) := hge
    refine ⟨fun hp0 => ?_, fun hpne => ?_, fun hph htr => ?_⟩
    · have hnot0 : ¬ ((args.length : Int) < 0) := by omega
      simp [partialCallC35, hnot0, hp0]
    · simp only [partialCallC35, hnot, ite_false, hpne, ite_false]
      constructor
      · intro tot ht; simp [ht]
      · intro hn; simp [hn]
    · have hle : phCount obj.args ≤ args.length := by omega
      have htot : (if obj.kw = [] then kw else mergeKw obj.kw kw) =
          (if obj.kw.isEmpty = true then kw else mergeKw obj.kw kw) := by
        cases obj.kw <;> rfl
      constructor
      · -- result is fillCall
        simp only [partialCallC35, hnot, ite_false]
        by_cases hp0 : obj.phcount = 0
        · have hpz : phCount obj.args = 0 := by omega
          simp only [hp0, ite_true]
          rw [rawArgs_no_ph phv obj.args hpz, fillCall_no_ph obj.args args hpz]
        · have hpne : phCount obj.args ≠ 0 := by omega
          have hpneI : ((phCount obj.args : Int)) ≠ 0 := by omega
          have hfill := cCallMerge_fillCall obj.args args hle
          rw [hph, if_neg hpneI]
          rw [hfill]
      · -- equals partialCallC
        unfold partialCallC
        have hlen : ¬ (args.length < phCount obj.args) := by omega
        simp only [hlen, ite_false]
        rw [← htot]
        by_cases hp0 : obj.phcount = 0
        · have hpz : phCount obj.args = 0 := by omega
          have hnot0 : ¬ ((args.length : Int) < 0) := by omega
          simp only [hpz, ne_eq, not_true_eq_false, ite_false]
          simp [partialCallC35, hnot0, hp0]
          rw [rawArgs_no_ph phv obj.args hpz]
        · have hpne : phCount obj.args ≠ 0 := by omega
          have hpneI : ((phCount obj.args : Int)) ≠ 0 := by omega
          have hfill := cCallMerge_fillCall obj.args args hle
          have hcm := cMerge_ok obj.args args hle
          unfold partialCallC35
          rw [if_neg hnot, hph, if_neg hpneI]
          rw [hfill, if_pos hpne, hcm]

/-! ### `_functools_reduce_impl` -/

/-- The hash cache and GC-tracked state of the reused args tuple (`Include/internal/pycore_tuple.h:51-57`):
`_PyTuple_Recycle` resets the hash cache and tracks the tuple again. -/
structure TupleMeta where
  hashCached : Bool
  tracked : Bool
  deriving Repr, DecidableEq

/-- `_PyTuple_Recycle(op)` (`Include/internal/pycore_tuple.h:51-57`): `_PyTuple_RESET_HASH_CACHE`
and `_PyObject_GC_TRACK` when untracked. -/
def tupleRecycle (m : TupleMeta) : TupleMeta :=
  { hashCached := false, tracked := true }

/-- An exception raised by `__iter__` or `next` together with the names of its class's MRO
(most derived first), so `PyErr_ExceptionMatches` is the real subclass test
(`Python/errors.c:332`, `PyErr_GivenExceptionMatches`) and not a name convention: a class
`Done(StopIteration)` has `"StopIteration"` in its MRO, a class `MyStopIteration(Exception)`
does not, and `BadIter(TypeError)` has `"TypeError"` in its MRO. -/
structure ExcM where
  exc : PyExc
  mro : List String
  deriving Repr, DecidableEq

/-- `_PyErr_ExceptionMatches(cls)` (`Python/errors.c:332`, `PyErr_GivenExceptionMatches`): true
exactly when `cls` occurs in the raised exception's MRO. -/
def excMatches (e : ExcM) (cls : String) : Bool := e.mro.contains cls

/-- `PyObject_GetIter(seq)` (Modules/_functoolsmodule.c:1097): the iterator state, or the
exception it raised (a `TypeError` or subclass is replaced at :1099-1101). -/
inductive IterInit (σ : Type) where
  | ok (s : σ)
  | error (e : ExcM)

/-- One `next(it)` call (`PyIter_Next`, :1118): an item, exhaustion, or an exception the
iterator raised with its class MRO. -/
inductive RawNext (σ α : Type) where
  | item (x : α) (s : σ)
  | stop (s : σ)
  | raise (e : ExcM) (s : σ)

/-- What `PyIter_Next` returns: `StopIteration` (or a subclass, `Objects/abstract.c:2886`)
is cleared and becomes exhaustion, any other exception propagates. -/
inductive PullRes (σ α : Type) where
  | item (x : α) (s : σ)
  | end (s : σ)
  | error (e : PyExc) (s : σ)

def pyIterNext {σ α : Type} : RawNext σ α → PullRes σ α
  | .item x s => .item x s
  | .stop s => .end s
  | .raise e s => if excMatches e "StopIteration" then .end s else .error e.exc s

/-- A run of `_functools_reduce_impl`: the result, the trace of args-tuple calls (tuple id,
contents), and the recycled tuple state after each successful call. -/
structure ReduceRun (α : Type) where
  result : Py α
  trace : List (Nat × List α)
  recycled : List (Nat × TupleMeta)

/-- One iteration of the loop of `_functools_reduce_impl` (:1109-1148), interleaving the
fallible `PyIter_Next` pull with the callback: `argsId` is the current args tuple's identity,
`nextId` the next fresh one, `unique` whether the current tuple is uniquely referenced (:1112);
`tm` is its hash-cache/GC state. `pull` is `next(it)` on the iterator state; `f` is
`PyObject_Call(func, args, NULL)` with the tuple id, `(result, item)`, the iterator state after
the pull, and the args tuple metadata; it returns the call outcome, whether the tuple is still
uniquely referenced, the iterator state after the call (which the next pull sees), and the tuple
metadata after the call (which `_PyTuple_Recycle` then resets). -/
def reduceCLoopPull {σ α : Type}
    (f : Nat → α → α → σ → TupleMeta → Py (α × Bool) × σ × TupleMeta)
    (pull : σ → RawNext σ α) :
    Nat → Option α → σ → TupleMeta → Nat → Nat → Bool → List (Nat × List α) →
    List (Nat × TupleMeta) → ReduceRun α
  | 0, _, _, _, _, _, _, trace, recycled => ⟨.error .modelFuel, trace, recycled⟩
  | fuel + 1, res, s, tm, argsId, nextId, unique, trace, recycled =>
    let (argsId', nextId', tm1) :=
      if unique then (argsId, nextId, tm) else (nextId, nextId + 1, ⟨false, true⟩)
    match pyIterNext (pull s) with
    | .item x s' =>
      match res with
      | none => reduceCLoopPull f pull fuel (some x) s' tm1 argsId' nextId' true trace recycled
      | some v =>
        let trace := trace ++ [(argsId', [v, x])]
        match f argsId' v x s' tm1 with
        | (.error e, s'', _) => ⟨.error e, trace, recycled⟩
        | (.ok (r, u), s'', tmAfter) =>
          let tm2 := tupleRecycle tmAfter
          reduceCLoopPull f pull fuel (some r) s'' tm2 argsId' nextId' u trace
            (recycled ++ [(argsId', tm2)])
    | .end s' =>
      ⟨match res with | none => .error emptyReduce | some v => .ok v, trace, recycled⟩
    | .error e s' => ⟨.error e, trace, recycled⟩

/-- `_functools_reduce_impl` (Modules/_functoolsmodule.c:1088-1155): `PyObject_GetIter` (:1097)
maps a TypeError to "reduce() arg 2 must support iteration" (:1099-1103) and passes other
exceptions through; `result` starts as the initial value when given (:1094-1095); each pass pulls
`PyIter_Next(it)` (:1118) and, with a result already, calls `PyObject_Call(func, args, NULL)`
(:1132) with the args tuple recycled only while uniquely referenced (:1112-1116) and reset/tracked
again by `_PyTuple_Recycle(args)` (:1137). `fuel` bounds the iterations (the model error on
exhaustion is not a Python outcome). -/
def reduceC35 {σ α : Type}
    (f : Nat → α → α → σ → TupleMeta → Py (α × Bool) × σ × TupleMeta)
    (getIter : IterInit σ) (pull : σ → RawNext σ α) (fuel : Nat) (initial : Option α) :
    ReduceRun α :=
  match getIter with
  | .error e =>
    ⟨.error (if excMatches e "TypeError" then .typeError "reduce() arg 2 must support iteration" else e.exc), [], []⟩
  | .ok s0 => reduceCLoopPull f pull fuel initial s0 ⟨false, true⟩ 0 1 true [] []

/-- A pure callable `g` for the general-fold statement: it ignores the tuple and state and
always reports the args tuple still unique. -/
def pureF {σ α : Type} (g : α → α → α) :
    Nat → α → α → σ → TupleMeta → Py (α × Bool) × σ × TupleMeta :=
  fun _ a b s tm => (.ok (g a b, true), s, tm)

/-- `next(it)` over a plain list. -/
def purePull {α : Type} : List α → RawNext (List α) α
  | [] => .stop []
  | x :: rest => .item x rest

/-- `g` as a `Py`-returning reduce callback. -/
def pureG {α : Type} (g : α → α → α) : α → α → Py α := fun a b => .ok (g a b)

/-- The calls of the left fold of `g` over `xs` starting from `initial`: each pair passed to
`g`, in order (none for a one-item iterable without initial). -/
def pureTrace {α : Type} (g : α → α → α) : Option α → List α → List (List α)
  | none, [] => []
  | none, [x] => []
  | none, x :: y :: rest => [x, y] :: pureTrace g (some (g x y)) rest
  | some v, [] => []
  | some v, x :: rest => [v, x] :: pureTrace g (some (g v x)) rest

theorem reduceCLoopPull_pure_step {α : Type} (g : α → α → α) (x : α) (xs : List α)
    (res : Option α) (trace : List (Nat × List α)) (recycled : List (Nat × TupleMeta)) :
    reduceCLoopPull (pureF (σ := List α) g) purePull (xs.length + 2) res (x :: xs)
      (⟨false, true⟩ : TupleMeta) 0 1 true trace recycled =
    match res with
    | none =>
      reduceCLoopPull (pureF (σ := List α) g) purePull (xs.length + 1) (some x) xs
        (⟨false, true⟩ : TupleMeta) 0 1 true trace recycled
    | some v =>
      reduceCLoopPull (pureF (σ := List α) g) purePull (xs.length + 1) (some (g v x)) xs
        (⟨false, true⟩ : TupleMeta) 0 1 true (trace ++ [(0, [v, x])])
        (recycled ++ [(0, (⟨false, true⟩ : TupleMeta))]) := by
  cases res <;> simp [reduceCLoopPull, pyIterNext, purePull, pureF, tupleRecycle]

theorem reduceCLoopPull_pure {α : Type} (g : α → α → α) :
    ∀ (xs : List α) (res : Option α) (trace : List (Nat × List α))
      (recycled : List (Nat × TupleMeta)),
      reduceCLoopPull (pureF (σ := List α) g) purePull (xs.length + 1) res xs
        (⟨false, true⟩ : TupleMeta) 0 1 true trace recycled =
      ⟨reduceCLoop (pureG g) res xs none, trace ++ (pureTrace g res xs).map (fun a => (0, a)),
        recycled ++ (pureTrace g res xs).map (fun _ => (0, (⟨false, true⟩ : TupleMeta)))⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro res trace recycled
    cases res <;> simp [reduceCLoopPull, pyIterNext, purePull, reduceCLoop, pureTrace]
  | cons x xs ih =>
    intro res trace recycled
    cases res with
    | none =>
      cases xs with
      | nil =>
        simp [reduceCLoopPull, pyIterNext, purePull, pureF, reduceCLoop, pureTrace, pureG]
      | cons y rest =>
        rw [show (x :: y :: rest).length + 1 = (y :: rest).length + 2 by simp]
        rw [reduceCLoopPull_pure_step g x (y :: rest) none trace recycled]
        rw [ih (some x) trace recycled]
        simp [reduceCLoop, pureTrace, pureG, List.append_assoc]
    | some v =>
      rw [show (x :: xs).length + 1 = xs.length + 2 by simp]
      rw [reduceCLoopPull_pure_step g x xs (some v) trace recycled]
      dsimp only
      rw [ih (some (g v x)) (trace ++ [(0, [v, x])])
        (recycled ++ [(0, (⟨false, true⟩ : TupleMeta))])]
      simp [reduceCLoop, pureTrace, pureG, bind, Except.bind, pure, Except.pure]

theorem reducePureRun {α : Type} (g : α → α → α) (initial : Option α) (xs : List α) :
    let run := reduceC35 (pureF (σ := List α) g) (.ok xs) purePull (xs.length + 1) initial
    run.result = reduceCLoop (pureG g) initial xs none ∧
    run.trace = (pureTrace g initial xs).map (fun args => (0, args)) ∧
    run.recycled = (pureTrace g initial xs).map (fun _ => (0, (⟨false, true⟩ : TupleMeta))) := by
  have h := reduceCLoopPull_pure g xs initial [] []
  have h2 : reduceC35 (pureF (σ := List α) g) (.ok xs) purePull (xs.length + 1) initial =
      reduceCLoopPull (pureF (σ := List α) g) purePull (xs.length + 1) initial xs
        (⟨false, true⟩ : TupleMeta) 0 1 true [] [] := rfl
  rw [h2, h]
  simp [pureG]

/-- `_functools_reduce_impl` for every iterator, callback and initial value: a TypeError from
`PyObject_GetIter` becomes the fixed message, another `__iter__` exception propagates; a
`StopIteration` raised by `next` is cleared by `PyIter_Next` and ends the iteration (so the result
is the initial value or `TypeError('reduce() of empty iterable with no initial value')`), another
`next` exception propagates; an empty iterator returns the initial value or that TypeError; the
first item with no initial becomes the result without a call, otherwise each item is passed to
`f` with the state after its pull (a callback that mutates the iterator is seen by the next pull)
and the args tuple contents `[result_so_far, item]`; a callback exception stops the fold with that
exception and no recycle; after a successful call `_PyTuple_Recycle` resets the hash cache and
tracks the tuple again; a call returning `unique = false` makes the next call use a fresh tuple id
and fresh metadata. -/
def ReduceC35Body : Prop :=
  (∀ (σ α : Type)
    (f : Nat → α → α → σ → TupleMeta → Py (α × Bool) × σ × TupleMeta)
    (e : ExcM) (pull : σ → RawNext σ α) (fuel : Nat) (initial : Option α),
    (reduceC35 f (.error e) pull fuel initial).result =
      .error (if excMatches e "TypeError" then .typeError "reduce() arg 2 must support iteration" else e.exc) ∧
    (reduceC35 f (.error e) pull fuel initial).trace = [] ∧
    (reduceC35 f (.error e) pull fuel initial).recycled = []) ∧
  -- A `TypeError` subclass from `PyObject_GetIter` is rewritten; `FakeTypeError(Exception)` is
  -- not (the test is `_PyErr_ExceptionMatches`, `Modules/_functoolsmodule.c:1099-1101`).
  (∀ (σ α : Type)
    (f : Nat → α → α → σ → TupleMeta → Py (α × Bool) × σ × TupleMeta)
    (pull : σ → RawNext σ α) (fuel : Nat) (initial : Option α),
    (reduceC35 f (.error ⟨.named "BadIter" "mine",
        ["BadIter", "TypeError", "Exception", "BaseException", "object"]⟩) pull fuel initial).result =
      .error (.typeError "reduce() arg 2 must support iteration") ∧
    (reduceC35 f (.error ⟨.named "FakeTypeError" "mine",
        ["FakeTypeError", "Exception", "BaseException", "object"]⟩) pull fuel initial).result =
      .error (.named "FakeTypeError" "mine")) ∧
  (∀ (σ α : Type)
    (f : Nat → α → α → σ → TupleMeta → Py (α × Bool) × σ × TupleMeta)
    (s0 : σ) (pull : σ → RawNext σ α) (fuel : Nat) (initial : Option α),
    let run := reduceC35 f (.ok s0) pull (fuel + 3) initial
    (∀ s1, pull s0 = .stop s1 →
      run.result = (match initial with | none => .error emptyReduce | some v => .ok v) ∧
      run.trace = [] ∧ run.recycled = []) ∧
    (∀ e s1, excMatches e "StopIteration" = true → pull s0 = .raise e s1 →
      run.result = (match initial with | none => .error emptyReduce | some v => .ok v) ∧
      run.trace = [] ∧ run.recycled = []) ∧
    (∀ e s1, excMatches e "StopIteration" = false → pull s0 = .raise e s1 →
      run.result = .error e.exc ∧ run.trace = [] ∧ run.recycled = []) ∧
    -- The subclass test is the MRO, not the class name: `Done(StopIteration)` is cleared
    -- (`Objects/abstract.c:2886`), `MyStopIteration(Exception)` propagates, `BadIter(TypeError)`
    -- is rewritten only at `PyObject_GetIter` (`Modules/_functoolsmodule.c:1099-1101`) and
    -- propagates unchanged from `PyIter_Next`, and `FakeTypeError(Exception)` is never rewritten.
    (∀ s1 : σ,
      pull s0 = .raise ⟨.named "Done" "mine", ["Done", "StopIteration", "Exception", "BaseException", "object"]⟩ s1 →
      run.result = (match initial with | none => .error emptyReduce | some v => .ok v) ∧
      run.trace = [] ∧ run.recycled = []) ∧
    (∀ s1 : σ,
      pull s0 = .raise ⟨.named "MyStopIteration" "mine",
        ["MyStopIteration", "Exception", "BaseException", "object"]⟩ s1 →
      run.result = .error (.named "MyStopIteration" "mine") ∧
      run.trace = [] ∧ run.recycled = []) ∧
    (∀ s1 : σ,
      pull s0 = .raise ⟨.named "BadIter" "mine",
        ["BadIter", "TypeError", "Exception", "BaseException", "object"]⟩ s1 →
      run.result = .error (.named "BadIter" "mine") ∧
      run.trace = [] ∧ run.recycled = []) ∧
    (∀ s1 : σ,
      pull s0 = .raise ⟨.named "FakeTypeError" "mine",
        ["FakeTypeError", "Exception", "BaseException", "object"]⟩ s1 →
      run.result = .error (.named "FakeTypeError" "mine") ∧
      run.trace = [] ∧ run.recycled = []) ∧
    (∀ s1 x s2 y r u s3 tm s3', initial = none → pull s0 = .item x s1 → pull s1 = .item y s2 →
      f 0 x y s2 ⟨false, true⟩ = (.ok (r, u), s3, tm) → pull s3 = .stop s3' →
      run.result = .ok r ∧ run.trace = [(0, [x, y])] ∧ run.recycled = [(0, tupleRecycle tm)] ∧
      (tupleRecycle tm).hashCached = false ∧ (tupleRecycle tm).tracked = true) ∧
    (∀ v s1 x r u s2 tm s2', initial = some v → pull s0 = .item x s1 →
      f 0 v x s1 ⟨false, true⟩ = (.ok (r, u), s2, tm) → pull s2 = .stop s2' →
      run.result = .ok r ∧ run.trace = [(0, [v, x])] ∧ run.recycled = [(0, tupleRecycle tm)] ∧
      (tupleRecycle tm).hashCached = false ∧ (tupleRecycle tm).tracked = true) ∧
    (∀ v s1 x err s2 tm, initial = some v → pull s0 = .item x s1 →
      f 0 v x s1 ⟨false, true⟩ = (.error err, s2, tm) →
      run.result = .error err ∧ run.trace = [(0, [v, x])] ∧ run.recycled = []) ∧
    (∀ v s1 x r s2 tm s3 y r2 u2 s4 tm2 s4',
      initial = some v → pull s0 = .item x s1 →
      f 0 v x s1 ⟨false, true⟩ = (.ok (r, false), s2, tm) →
      pull s2 = .item y s3 →
      f 1 r y s3 ⟨false, true⟩ = (.ok (r2, u2), s4, tm2) → pull s4 = .stop s4' →
      run.trace.map Prod.fst = [0, 1] ∧ run.recycled.map Prod.fst = [0, 1]) ∧
    (∀ v s1 x r s2 tm s3 y r2 u2 s4 tm2 s4',
      initial = some v → pull s0 = .item x s1 →
      f 0 v x s1 ⟨false, true⟩ = (.ok (r, true), s2, tm) →
      pull s2 = .item y s3 →
      f 0 r y s3 ⟨false, true⟩ = (.ok (r2, u2), s4, tm2) → pull s4 = .stop s4' →
      run.trace.map Prod.fst = [0, 0] ∧ run.recycled.map Prod.fst = [0, 0])) ∧
  (∀ (α : Type) (g : α → α → α) (initial : Option α) (xs : List α),
    let run := reduceC35 (pureF (σ := List α) g) (.ok xs) purePull (xs.length + 1) initial
    run.result = reduceCLoop (pureG g) initial xs none ∧
    run.trace = (pureTrace g initial xs).map (fun args => (0, args)) ∧
    run.recycled = (pureTrace g initial xs).map (fun _ => (0, (⟨false, true⟩ : TupleMeta)))) ∧
  (∀ (α : Type) (g : α → α → α) (x : α),
    let run := reduceC35 (pureF (σ := List α) g) (.ok [x]) purePull 2 none
    run.result = .ok x ∧ run.trace = [] ∧ run.recycled = [])

theorem reduceC35Body_proven : ReduceC35Body := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ α f e pull fuel initial
    unfold reduceC35
    cases h : excMatches e "TypeError" <;> simp [h]
  · intro σ α f pull fuel initial
    constructor <;> simp [reduceC35, excMatches]
  · intro σ α f s0 pull fuel initial
    unfold reduceC35
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s1 h; simp [reduceCLoopPull, pyIterNext, h]
    · intro e s1 hs h
      have hpy : pyIterNext (pull s0) = .end s1 := by simp [pyIterNext, h, hs]
      simp [reduceCLoopPull, hpy]
    · intro e s1 hs h
      have hpy : pyIterNext (pull s0) = .error e.exc s1 := by simp [pyIterNext, h, hs]
      simp [reduceCLoopPull, hpy]
    · intro s1 h
      have hpy : pyIterNext (pull s0) = .end s1 := by simp [pyIterNext, h, excMatches]
      cases initial <;> simp [reduceCLoopPull, hpy]
    · intro s1 h
      have hpy : pyIterNext (pull s0) = .error (.named "MyStopIteration" "mine") s1 := by
        simp [pyIterNext, h, excMatches]
      simp [reduceCLoopPull, hpy]
    · intro s1 h
      have hpy : pyIterNext (pull s0) = .error (.named "BadIter" "mine") s1 := by
        simp [pyIterNext, h, excMatches]
      simp [reduceCLoopPull, hpy]
    · intro s1 h
      have hpy : pyIterNext (pull s0) = .error (.named "FakeTypeError" "mine") s1 := by
        simp [pyIterNext, h, excMatches]
      simp [reduceCLoopPull, hpy]
    · intro s1 x s2 y r u s3 tm s3' hinit h1 h2 hf h3
      subst hinit
      have hpy1 : pyIterNext (pull s0) = .item x s1 := by simp [pyIterNext, h1]
      have hpy2 : pyIterNext (pull s1) = .item y s2 := by simp [pyIterNext, h2]
      have hpy3 : pyIterNext (pull s3) = .end s3' := by simp [pyIterNext, h3]
      simp [reduceCLoopPull, hpy1, hpy2, hf, hpy3, tupleRecycle]
    · intro v s1 x r u s2 tm s2' hv h1 hf h3
      subst hv
      have hpy1 : pyIterNext (pull s0) = .item x s1 := by simp [pyIterNext, h1]
      have hpy3 : pyIterNext (pull s2) = .end s2' := by simp [pyIterNext, h3]
      simp [reduceCLoopPull, hpy1, hf, hpy3, tupleRecycle]
    · intro v s1 x err s2 tm hv h1 hf
      subst hv
      have hpy1 : pyIterNext (pull s0) = .item x s1 := by simp [pyIterNext, h1]
      simp [reduceCLoopPull, hpy1, hf]
    · intro v s1 x r s2 tm s3 y r2 u2 s4 tm2 s4' hv h1 hf h2 hf2 h4
      subst hv
      have hpy1 : pyIterNext (pull s0) = .item x s1 := by simp [pyIterNext, h1]
      have hpy2 : pyIterNext (pull s2) = .item y s3 := by simp [pyIterNext, h2]
      have hpy4 : pyIterNext (pull s4) = .end s4' := by simp [pyIterNext, h4]
      simp [reduceCLoopPull, hpy1, hpy2, hf, hf2, hpy4, tupleRecycle]
    · intro v s1 x r s2 tm s3 y r2 u2 s4 tm2 s4' hv h1 hf h2 hf2 h4
      subst hv
      have hpy1 : pyIterNext (pull s0) = .item x s1 := by simp [pyIterNext, h1]
      have hpy2 : pyIterNext (pull s2) = .item y s3 := by simp [pyIterNext, h2]
      have hpy4 : pyIterNext (pull s4) = .end s4' := by simp [pyIterNext, h4]
      simp [reduceCLoopPull, hpy1, hpy2, hf, hf2, hpy4, tupleRecycle]
  · intro α g initial xs
    exact reducePureRun g initial xs
  · intro α g x
    have h := reducePureRun g none [x]
    simp only [List.length_cons, List.length_nil, Nat.add_zero, Nat.reduceAdd] at h
    simpa [reduceCLoop, pureTrace, pureG] using h

/-! ### `lru_cache_new` -/

/-- The `maxsize` argument as `lru_cache_new` receives it: `None`, an object passing
`PyIndex_Check` with its `__index__` result (or exception), or anything else. `name` is the
object's type name for `PyNumber_AsSsize_t`'s OverflowError message. -/
inductive MaxArgC where
  | none
  | index (name : String) (v : Py Int)
  | other

/-- Which wrapper `lru_cache_new` stored in `self->wrapper`. -/
inductive WrapperKind where
  | uncached
  | infinite
  | bounded

def wrapperKindOf : LruMode → WrapperKind
  | .uncached => .uncached
  | .infinite => .infinite
  | .bounded _ => .bounded

/-- The fields `lru_cache_new` decides: the truth value of `typed` and the selected wrapper mode
and stored `maxsize`. -/
structure LruNewC where
  typed : Bool
  mode : LruMode
  maxsize : Int
  deriving Repr, DecidableEq

/-- The wrapper object `lru_cache_call` receives: the `wrapper` pointer `lru_cache_new` stored
(:1680), the bounded configuration, the wrapped function and its faults. -/
structure LruSelfC (K V : Type) where
  wrapper : WrapperKind
  cfg : Cfg K V
  f : K → Nat → Prog K V
  F : Faults K

/-- The wrapper `lru_cache_new` builds for the function `f`, faults `F` and `None` value `dflt`:
the `wrapper` it selects for `new.mode`, the bounded configuration whose `maxsize` is the stored
`new.maxsize` (the same `n` as the mode for bounded, 0 for uncached), and that one function and
fault set in both the configuration and the wrapper's fields (:1680-1685 store `wrapper`, `func`,
`maxsize` once each). -/
def lruSelfOf {K V : Type} (new : LruNewC) (f : K → Nat → Prog K V) (F : Faults K)
    (dflt : V) : LruSelfC K V :=
  { wrapper := wrapperKindOf new.mode,
    cfg := { maxsize := if new.maxsize > 0 then new.maxsize.toNat else 0, f := f, F := F, none := dflt },
    f := f, F := F }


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

/-- The fields of the wrapper `lru_cache_new` builds (`Modules/_functoolsmodule.c:1678-1690`):
the selected wrapper pointer and typed/maxsize/cache_info_type, the fresh empty cache dict
(`emptyC`: self-linked root, hits = misses = 0, empty cache), the wrapped function, the
shared `kwd_mark` and `lru_list_elem_type`, `dict = NULL` and `weakreflist = NULL`. -/
structure LruNewObj (K V : Type) where
  typed : Bool
  mode : LruMode
  maxsize : Int
  wrapper : WrapperKind
  f : K → Nat → Prog K V
  F : Faults K
  dflt : V
  cacheInfoType : Nat
  kwdMark : Nat
  lruListElemType : Nat
  cache : CLru K V
  dict : Option (List (String × V))
  weakreflist : List Nat

/-- `lru_cache_new`'s success path (:1669-1690): after the selection of `lruCacheNewC`, it
creates a fresh empty cache dict, allocates the wrapper and initialises root self-links,
wrapper, typed, cache, func, misses = hits = 0, maxsize, kwd_mark, lru_list_elem_type,
cache_info_type, dict = NULL and weakreflist = NULL. Allocation failures (`PyDict_New`,
`tp_alloc`) are out of scope. -/
def lruCacheNewObj {K V : Type} (typedTest : Py Bool) (funcCallable : Bool) (maxArg : MaxArgC)
    (f : K → Nat → Prog K V) (F : Faults K) (dflt : V)
    (cacheInfoType kwdMark lruListElemType : Nat) : Py (LruNewObj K V) :=
  match lruCacheNewC typedTest funcCallable maxArg with
  | .error e => .error e
  | .ok new =>
    .ok { typed := new.typed, mode := new.mode, maxsize := new.maxsize,
          wrapper := wrapperKindOf new.mode, f := f, F := F, dflt := dflt,
          cacheInfoType := cacheInfoType, kwdMark := kwdMark,
          lruListElemType := lruListElemType, cache := emptyC,
          dict := none, weakreflist := [] }

/-- `_functools__lru_cache_wrapper_cache_info_impl` (Modules/_functoolsmodule.c:1770-1786):
`maxsize == -1` calls `cache_info_type(hits, misses, None, PyDict_GET_SIZE(cache))` (:1774-1780);
otherwise it calls `cache_info_type(hits, misses, maxsize, PyDict_GET_SIZE(cache))` (:1781-1785).
`callInfo` is that `PyObject_CallFunction` (it can raise). -/
def infoCFull {K V α : Type} (maxsize : Int) (s : CLru K V)
    (callInfo : Nat → Nat → Option Int → Nat → Py α) : Py α :=
  if maxsize = -1 then callInfo s.hits s.misses none s.cache.length
  else callInfo s.hits s.misses (some maxsize) s.cache.length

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
        lruCacheNewC typedTest funcCallable maxArg = .error (.typeError "maxsize should be integer or None"))) ∧
    -- the success path constructs the wrapper with every field initialised (:1678-1690)
    (∀ (K V : Type) (f : K → Nat → Prog K V) (F : Faults K) (dflt : V)
       (cacheInfoType kwdMark lruListElemType : Nat) (new : LruNewC) (obj : LruNewObj K V),
      lruCacheNewC typedTest funcCallable maxArg = .ok new →
      lruCacheNewObj typedTest funcCallable maxArg f F dflt cacheInfoType kwdMark lruListElemType =
        .ok obj →
      obj.typed = new.typed ∧ obj.mode = new.mode ∧ obj.maxsize = new.maxsize ∧
      obj.wrapper = wrapperKindOf new.mode ∧ obj.f = f ∧ obj.F = F ∧ obj.dflt = dflt ∧
      obj.cacheInfoType = cacheInfoType ∧ obj.kwdMark = kwdMark ∧
      obj.lruListElemType = lruListElemType ∧
      obj.cache = emptyC ∧ obj.cache.links = [] ∧ obj.cache.cache = [] ∧
      obj.cache.hits = 0 ∧ obj.cache.misses = 0 ∧ obj.dict = none ∧ obj.weakreflist = [] ∧
      lruSelfOf new f F dflt =
        { wrapper := obj.wrapper,
          cfg := { maxsize := if new.maxsize > 0 then new.maxsize.toNat else 0,
                   f := f, F := F, none := dflt },
          f := obj.f, F := obj.F } ∧
      (∀ callInfo : Nat → Nat → Option Int → Nat → Py Nat,
        infoCFull obj.maxsize obj.cache callInfo =
          callInfo 0 0 (if obj.maxsize = -1 then none else some obj.maxsize) 0))

theorem lruCacheNewBody_proven : LruCacheNewBody := by
  intro typedTest funcCallable maxArg typed e
  refine ⟨fun h => by simp [lruCacheNewC, h], fun h hc => ?_, fun h hc => ?_, ?_⟩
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
  · intro K V f F dflt cacheInfoType kwdMark lruListElemType new obj hnew hobj
    unfold lruCacheNewObj at hobj
    rw [hnew] at hobj
    cases hobj
    simp [lruSelfOf, infoCFull, emptyC]
    intro callInfo
    by_cases hm : new.maxsize = -1 <;> simp [infoCFull, hm]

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

/-- `lru_cache_call` (Modules/_functoolsmodule.c:1745-1751): `result = self->wrapper(self, args,
kwds)`, dispatching on the object's `wrapper` field to the uncached, infinite or bounded wrapper
called with `self`'s configuration, function and faults, returning its result and the state it
leaves. -/
def lruCacheCallC {K V : Type} [DecidableEq K] (self : LruSelfC K V)
    (fuel : Nat) (key : K) (s : CLru K V) (misses : Nat) : Py V × CLru K V × Nat :=
  match self.wrapper with
  | .bounded =>
    let r := callC self.cfg fuel key s
    (r.1, r.2, misses)
  | .infinite =>
    let r := callInf self.f self.F fuel key s
    (r.1, r.2, misses)
  | .uncached =>
    let r := callNone self.f fuel key misses
    (r.1, s, r.2)

theorem lruCacheNewC_mode_maxsize {typedTest : Py Bool} {funcCallable : Bool} {maxArg : MaxArgC}
    {new : LruNewC} (h : lruCacheNewC typedTest funcCallable maxArg = .ok new) :
    (new.mode = .uncached → new.maxsize = 0) ∧
    (new.mode = .infinite → new.maxsize = -1) ∧
    (∀ n, new.mode = .bounded n → 0 < n ∧ new.maxsize = n) := by
  cases typedTest with
  | error e => simp [lruCacheNewC] at h
  | ok typed =>
    cases funcCallable with
    | false => simp [lruCacheNewC] at h
    | true =>
      cases maxArg with
      | none =>
        simp [lruCacheNewC] at h
        cases h
        exact ⟨(fun hm => by cases hm), (fun _ => rfl), (fun n hm => by cases hm)⟩
      | other => simp [lruCacheNewC] at h
      | index name v =>
        cases v with
        | error e => simp [lruCacheNewC] at h
        | ok n =>
          by_cases hout : n > ssizeMax ∨ n < ssizeMin
          · simp [lruCacheNewC, hout] at h
          · by_cases hle : n ≤ 0
            · simp [lruCacheNewC, hout, hle] at h
              cases h
              exact ⟨(fun _ => rfl), (fun hm => by cases hm), (fun m hm => by cases hm)⟩
            · simp [lruCacheNewC, hout, hle] at h
              cases h
              exact ⟨(fun hm => by cases hm), (fun hm => by cases hm),
                (fun m hm => by
                  cases hm
                  have hn : 0 < n := by omega
                  exact ⟨hn, rfl⟩)⟩

/-- `lru_cache_call` for every wrapper built by `lru_cache_new`: the wrapper field stored by
`lru_cache_new` is the one `wrapperKindOf` names for its mode (`None` -> infinite, index 0 ->
uncached, positive -> bounded), and the call runs exactly that wrapper on the object: the uncached
wrapper runs the function with the miss count and leaves the cache and hits untouched, the
infinite wrapper runs `callInf` and leaves misses untouched, the bounded wrapper runs `callC` and
leaves misses untouched; the result and state are the chosen wrapper's. -/
def LruCacheCallBody : Prop :=
  ∀ (K V : Type) [Inhabited V] [DecidableEq K] (typedTest : Py Bool) (funcCallable : Bool)
    (maxArg : MaxArgC) (new : LruNewC) (f : K → Nat → Prog K V) (F : Faults K) (dflt : V)
    (fuel : Nat) (key : K) (s : CLru K V) (misses : Nat),
    lruCacheNewC typedTest funcCallable maxArg = .ok new →
    let self := lruSelfOf new f F dflt
    (new.mode = .uncached → new.maxsize = 0) ∧
    (new.mode = .infinite → new.maxsize = -1) ∧
    (∀ n, new.mode = .bounded n → 0 < n ∧ new.maxsize = n) ∧
    self.wrapper = wrapperKindOf new.mode ∧
    (new.mode = .uncached →
      lruCacheCallC self fuel key s misses =
        ((callNone f fuel key misses).1, s, (callNone f fuel key misses).2)) ∧
    (new.mode = .infinite →
      lruCacheCallC self fuel key s misses =
        ((callInf f F fuel key s).1, (callInf f F fuel key s).2, misses)) ∧
    (∀ n, new.mode = .bounded n →
      self.cfg.maxsize = n.toNat ∧ self.cfg.f = f ∧ self.cfg.F = F ∧
      lruCacheCallC self fuel key s misses =
        ((callC self.cfg fuel key s).1, (callC self.cfg fuel key s).2, misses)) ∧
    (∀ n, new.mode = .bounded n → 0 < n →
      let self2 := lruSelfOf new (fun _ _ => .ret dflt) (noFaults K) dflt
      let (r1, s1, _) := lruCacheCallC self2 2 key emptyC 0
      let (r2, s2, _) := lruCacheCallC self2 2 key s1 0
      r1 = .ok dflt ∧ r2 = .ok dflt ∧ s1.hits = 0 ∧ s1.misses = 1 ∧ s1.cache.length = 1 ∧
      s2.hits = 1 ∧ s2.misses = 1 ∧ s2.cache.length = 1) ∧
    (new.mode = .infinite →
      let self2 := lruSelfOf new (fun _ _ => .ret dflt) (noFaults K) dflt
      let (r1, s1, _) := lruCacheCallC self2 2 key emptyC 0
      let (r2, s2, _) := lruCacheCallC self2 2 key s1 0
      r1 = .ok dflt ∧ r2 = .ok dflt ∧ s1.hits = 0 ∧ s1.misses = 1 ∧ s1.cache.length = 1 ∧
      s2.hits = 1 ∧ s2.misses = 1 ∧ s2.cache.length = 1) ∧
    (new.mode = .uncached →
      let self2 := lruSelfOf new (fun _ _ => .ret dflt) (noFaults K) dflt
      let (r1, _, m1) := lruCacheCallC self2 2 key emptyC 0
      let (r2, _, m2) := lruCacheCallC self2 2 key emptyC m1
      r1 = .ok dflt ∧ r2 = .ok dflt ∧ m1 = 1 ∧ m2 = 2) ∧
    (wrapperKindOf .uncached = .uncached ∧ wrapperKindOf .infinite = .infinite ∧
      ∀ n, wrapperKindOf (.bounded n) = .bounded)

theorem lruCacheCallBody_proven : LruCacheCallBody := by
  intro K V _ _ typedTest funcCallable maxArg new f F dflt fuel key s misses hnew
  have hcons := lruCacheNewC_mode_maxsize hnew
  dsimp only
  refine ⟨hcons.1, hcons.2.1, hcons.2.2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, fun n => rfl⟩
  · intro hm
    simp [lruCacheCallC, lruSelfOf, hm, wrapperKindOf]
  · intro hm
    simp [lruCacheCallC, lruSelfOf, hm, wrapperKindOf]
  · intro n hm
    have hn := (hcons.2.2 n hm).1
    have hmax := (hcons.2.2 n hm).2
    have hpos : new.maxsize > 0 := by omega
    simp [lruCacheCallC, lruSelfOf, hm, wrapperKindOf, hpos, hmax]
    intro hle
    omega
  · intro n hm _
    have hn := (hcons.2.2 n hm).1
    have hmax := (hcons.2.2 n hm).2
    have hpos : new.maxsize > 0 := by omega
    simp [lruCacheCallC, lruSelfOf, hm, wrapperKindOf, hpos, hmax, callC, runC, noFaults,
      emptyC, dropLastP]
  · intro hm
    simp [lruCacheCallC, lruSelfOf, hm, wrapperKindOf, callInf, runInf, noFaults, emptyC,
      setKey, dropLastP]
  · intro hm
    simp [lruCacheCallC, lruSelfOf, hm, wrapperKindOf, callNone, runNone]

/-! ### `cache_info` -/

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

/-- The world of an exact `functools._lru_cache_wrapper` instance with the given instance
attributes: type cell 0 (generic `tp_getattro`, `tp_dictoffset != 0`), instance cell 1 and its
`__dict__` cell 2. -/
def lruWrapperType : TypeObj.TypeData :=
  { name := "functools._lru_cache_wrapper", qualname := "functools._lru_cache_wrapper",
    mro := some [0],
    slots := [(TypeObj.Slot.tp_getattro, TypeObj.SlotFn.c TypeObj.CFn.object)],
    dictoffset := 1, heap := true }

def lruWrapperWorld (attrs : List (String × TypeObj.Val)) : TypeObj.World :=
  { heap := #[
      .ty 0 lruWrapperType,
      .val { cls := 0, dict := some 2, body := .plain },
      .val { body := .dict (attrs.map fun p => (TypeObj.Val.str p.1, p.2)) } ] }

theorem lruWrapperWorld_get0 (attrs) :
    (lruWrapperWorld attrs).get 0 = .ty 0 lruWrapperType := rfl

theorem lruWrapperWorld_get1 (attrs) :
    (lruWrapperWorld attrs).get 1 = .val { cls := 0, dict := some 2, body := .plain } := rfl

theorem lruWrapperWorld_get2 (attrs) :
    (lruWrapperWorld attrs).get 2 =
      .val { body := .dict (attrs.map fun p => (TypeObj.Val.str p.1, p.2)) } := rfl

theorem lruWrapper_typeOf1 (attrs) :
    TypeObj.typeOf (lruWrapperWorld attrs) (.obj 1) = 0 := by
  simp [TypeObj.typeOf, lruWrapperWorld_get1]

theorem lruWrapper_tdata0 (attrs) :
    TypeObj.tdata (lruWrapperWorld attrs) 0 = lruWrapperType := by
  simp [TypeObj.tdata, lruWrapperWorld_get0]

theorem lruWrapper_slot (attrs) :
    TypeObj.slotOf (lruWrapperWorld attrs) 0 .tp_getattro = some (.c .object) := rfl

theorem lruWrapper_findInMro (attrs) :
    TypeObj.findInMro (lruWrapperWorld attrs) 0 "__qualname__" = none := by
  simp [TypeObj.findInMro, TypeObj.findInMroList, lruWrapper_tdata0, lruWrapperType,
    TypeObj.NameDict.get?]

theorem lruWrapper_instDictAddr (attrs) :
    TypeObj.instDictAddr (lruWrapperWorld attrs) (.obj 1) = some 2 := by
  simp [TypeObj.instDictAddr, lruWrapperWorld_get1]

theorem lruWrapper_hasDictPtr (attrs) :
    TypeObj.hasDictPtr (lruWrapperWorld attrs) (.obj 1) = true := by
  simp [TypeObj.hasDictPtr, lruWrapper_typeOf1, lruWrapper_tdata0, lruWrapperType]

theorem lruWrapper_heapSize (attrs) : (lruWrapperWorld attrs).heap.size = 3 := rfl

theorem lruWrapper_tdataAttr (attrs) :
    TypeObj.tdata (lruWrapperWorld attrs) TypeObj.B.AttributeError = default := by
  unfold TypeObj.tdata
  have hget : (lruWrapperWorld attrs).get TypeObj.B.AttributeError = default := by
    simp [TypeObj.World.get, lruWrapperWorld, TypeObj.B.AttributeError]
  rw [hget]
  rfl

theorem lruWrapper_isSubtypeAttr (attrs) :
    TypeObj.isSubtype (lruWrapperWorld attrs) TypeObj.B.AttributeError TypeObj.B.AttributeError = true := by
  unfold TypeObj.isSubtype
  rw [lruWrapper_tdataAttr]
  rw [show (default : TypeObj.TypeData).mro = none from rfl]
  unfold TypeObj.baseChain
  simp [lruWrapper_heapSize]

theorem lruWrapper_dictOf (attrs) :
    TypeObj.dictOf (lruWrapperWorld attrs) (.obj 2) =
      some (attrs.map fun p => (TypeObj.Val.str p.1, p.2)) := by
  simp [TypeObj.dictOf, TypeObj.payloadOf, lruWrapperWorld_get2]

/-- `lru_cache_reduce` (Modules/_functoolsmodule.c:1815-1818):
`PyObject_GetAttrString(self, "__qualname__")`, mirrored by the library entry point
`pyGetAttrString` (TypeObj/Wrappers.lean:16) over `pyGetAttr` (TypeObj/Attr.lean:786). -/
def lruReduceAttr (rt : TypeObj.Rt) (self : TypeObj.Val) : TypeObj.M TypeObj.Val :=
  TypeObj.pyGetAttrString rt self "__qualname__"

/-- The class and message of an error result. -/
def lruErrInfo {α : Type} : TypeObj.R α → Option (TypeObj.Addr × String)
  | .err (.exc c m _) _ => some (c, m)
  | _ => none

theorem dictLookup_qualname (attrs : List (String × TypeObj.Val)) :
    TypeObj.dictLookup (attrs.map fun p => (TypeObj.Val.str p.1, p.2))
      (TypeObj.Val.str "__qualname__") = attrs.lookup "__qualname__" := by
  induction attrs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, TypeObj.dictLookup, List.lookup_cons]
    by_cases hk : k = "__qualname__"
    · subst hk; simp [TypeObj.Val.is]
    · have hne : (TypeObj.Val.str k).is (TypeObj.Val.str "__qualname__") = false := by
        simp [TypeObj.Val.is, hk]
      have hk' : ("__qualname__" == k) = false := by
        have hk2 : "__qualname__" ≠ k := fun h => hk h.symm
        simp [hk2]
      simp [hne, hk', hk, ih]

theorem lru_alloc_app (w : TypeObj.World) (t : TypeObj.Addr) (b : TypeObj.Payload) :
    TypeObj.alloc t b w = .ok (.obj w.heap.size)
      { w with heap := w.heap.push (.val { cls := t, body := b }) } := rfl

theorem attachContext_ok (x v : TypeObj.Val) (n : TypeObj.Name) (w : TypeObj.World) :
    ∃ w', TypeObj.attachContext x v n w = .ok () w' := by
  unfold TypeObj.attachContext
  simp only [TypeObj.M.bind_app, TypeObj.getW_app]
  split
  · exact ⟨w, by simp [TypeObj.M.pure_app]⟩
  · cases x with
    | obj a => exact ⟨_, rfl⟩
    | _ => exact ⟨w, by simp [TypeObj.M.pure_app]⟩

theorem setAttributeErrorContext_none_err {α : Type} (v : TypeObj.Val) (n : TypeObj.Name)
    (c : TypeObj.Addr) (m : String) (w : TypeObj.World)
    (h : TypeObj.excMatches w (.exc c m none) TypeObj.B.AttributeError = true) :
    ∃ x w', TypeObj.setAttributeErrorContext (α := α) v n (.exc c m none) w =
      .err (.exc c m (some x)) w' := by
  unfold TypeObj.setAttributeErrorContext
  simp only [TypeObj.M.bind_app, TypeObj.getW_app, h, ite_true]
  simp only [TypeObj.excObject, lru_alloc_app, TypeObj.M.bind_app, TypeObj.M.pure_app]
  obtain ⟨w', hw'⟩ := attachContext_ok (.obj w.heap.size) v n
    { w with heap := w.heap.push (.val { cls := c, body := .exc { args := [TypeObj.Val.str m] } }) }
  exact ⟨.obj w.heap.size, w', by simp only [hw', TypeObj.M.bind_app, TypeObj.raise_app]⟩

theorem setAttributeErrorContext_some_err {α : Type} (v : TypeObj.Val) (n : TypeObj.Name)
    (c : TypeObj.Addr) (m : String) (x : TypeObj.Val) (w : TypeObj.World) :
    ∃ x' w', TypeObj.setAttributeErrorContext (α := α) v n (.exc c m (some x)) w =
      .err (.exc c m (some x')) w' := by
  unfold TypeObj.setAttributeErrorContext
  simp only [TypeObj.M.bind_app, TypeObj.getW_app]
  by_cases h : TypeObj.excMatches w (.exc c m (some x)) TypeObj.B.AttributeError
  · simp only [h, ite_true]
    simp only [TypeObj.excObject, TypeObj.M.pure_app, TypeObj.M.bind_app]
    obtain ⟨w', hw'⟩ := attachContext_ok x v n w
    exact ⟨x, w', by simp only [hw', TypeObj.M.bind_app, TypeObj.raise_app]⟩
  · exact ⟨x, w, by simp [h, TypeObj.raise]⟩

theorem lruWrapper_instDictGet (attrs) :
    TypeObj.instDictGet (lruWrapperWorld attrs) (.obj 1) "__qualname__" =
      attrs.lookup "__qualname__" := by
  unfold TypeObj.instDictGet
  simp only [lruWrapper_hasDictPtr, lruWrapper_instDictAddr, lruWrapper_dictOf,
    dictLookup_qualname, eq_self_iff_true, ite_true]

/-- `lru_cache_reduce` for every instance attribute list of an exact
`functools._lru_cache_wrapper` (the world `lruWrapperWorld`): the library attribute lookup
returns the stored `__qualname__` value unchanged when present, and when absent raises
`AttributeError("'functools._lru_cache_wrapper' object has no attribute '__qualname__'")` through
`PyObject_GetAttrString` / `pyGetAttr`'s `tp_getattro = PyObject_GenericGetAttr` path. -/
def LruReduceBody : Prop :=
  let rt := TypeObj.rtOf (fun _ _ _ _ => TypeObj.raise .fuel) 1
  ∀ (attrs : List (String × TypeObj.Val)),
    (∀ v, attrs.lookup "__qualname__" = some v →
      lruReduceAttr rt (.obj 1) (lruWrapperWorld attrs) =
        .ok v (lruWrapperWorld attrs)) ∧
    (attrs.lookup "__qualname__" = none →
      lruErrInfo (lruReduceAttr rt (.obj 1) (lruWrapperWorld attrs)) =
        some (TypeObj.B.AttributeError,
          "'functools._lru_cache_wrapper' object has no attribute '__qualname__'"))

theorem lruAttrMsg_eq :
    (toString "'" ++ toString (String.ofList (TypeObj.cutUtf8 100 "functools._lru_cache_wrapper".toList)) ++
      toString "' object has no attribute '" ++ toString "__qualname__" ++ toString "'") =
    "'functools._lru_cache_wrapper' object has no attribute '__qualname__'" := by
  decide

theorem lruReduceBody_proven : LruReduceBody := by
  intro attrs
  have hlook := dictLookup_qualname attrs
  constructor
  · intro v h
    simp [lruReduceAttr, TypeObj.pyGetAttrString, TypeObj.rtOf, TypeObj.pyGetAttr,
      TypeObj.callGetattro, TypeObj.genericGetAttr, TypeObj.genericGetAttrSup,
      TypeObj.genericGetAttrTail, TypeObj.instDictGet, lruWrapper_hasDictPtr,
      lruWrapper_instDictAddr, lruWrapper_dictOf, lruWrapper_findInMro,
      lruWrapper_slot, lruWrapper_typeOf1, lruWrapper_tdata0, lruWrapperType,
      TypeObj.slotOf, hlook, h]
  · intro hnone
    let msg := "'functools._lru_cache_wrapper' object has no attribute '__qualname__'"
    let rtb := TypeObj.rtOf (fun _ _ _ _ => TypeObj.raise .fuel) 0
    have hattr : TypeObj.excMatches (lruWrapperWorld attrs)
        (.exc TypeObj.B.AttributeError msg none) TypeObj.B.AttributeError = true := by
      simp only [TypeObj.excMatches]
      exact lruWrapper_isSubtypeAttr attrs
    obtain ⟨x1, w1, h1⟩ := setAttributeErrorContext_none_err (α := Option TypeObj.Val)
      (.obj 1) "__qualname__"
      TypeObj.B.AttributeError msg (lruWrapperWorld attrs) hattr
    have htail : TypeObj.genericGetAttrTail rtb (.obj 1) "__qualname__" none none false
        (lruWrapperWorld attrs) =
        .err (.exc TypeObj.B.AttributeError msg (some x1)) w1 := by
      unfold TypeObj.genericGetAttrTail
      dsimp only
      simp only [rtb, TypeObj.getW_app, TypeObj.M.bind_app, lruWrapper_instDictGet,
        lruWrapper_findInMro, lruWrapper_typeOf1, lruWrapper_tdata0, lruWrapperType,
        TypeObj.tpName, TypeObj.trunc, hlook, hnone, lruAttrMsg_eq, ite_true, ite_false,
        Bool.false_eq_true, TypeObj.tryM_app, TypeObj.raiseC, TypeObj.raise_app,
        TypeObj.M.pure_app]
      exact h1
    have hsup : TypeObj.genericGetAttrSup rtb (.obj 1) "__qualname__" false
        (lruWrapperWorld attrs) =
        .err (.exc TypeObj.B.AttributeError msg (some x1)) w1 := by
      unfold TypeObj.genericGetAttrSup
      simp only [rtb, TypeObj.getW_app, TypeObj.M.bind_app, lruWrapper_findInMro,
        lruWrapper_typeOf1, lruWrapper_tdata0, lruWrapperType, htail]
    have hgen : TypeObj.genericGetAttr rtb (.obj 1) "__qualname__"
        (lruWrapperWorld attrs) =
        .err (.exc TypeObj.B.AttributeError msg (some x1)) w1 := by
      unfold TypeObj.genericGetAttr
      simp only [rtb, TypeObj.getW_app, TypeObj.M.bind_app, hsup]
    obtain ⟨x2, w2, h2⟩ := setAttributeErrorContext_some_err (α := TypeObj.Val)
      (.obj 1) "__qualname__"
      TypeObj.B.AttributeError msg x1 w1
    have hpy : TypeObj.pyGetAttr rtb (.obj 1) "__qualname__"
        (lruWrapperWorld attrs) =
        .err (.exc TypeObj.B.AttributeError msg (some x2)) w2 := by
      unfold TypeObj.pyGetAttr
      dsimp only
      simp only [rtb, TypeObj.getW_app, TypeObj.M.bind_app, lruWrapper_slot,
        lruWrapper_typeOf1, lruWrapper_tdata0, lruWrapperType, TypeObj.callGetattro, hgen,
        TypeObj.tryM_app, h2]
    have hred : lruReduceAttr (TypeObj.rtOf (fun _ _ _ _ => TypeObj.raise .fuel) 1)
        (.obj 1) (lruWrapperWorld attrs) =
        .err (.exc TypeObj.B.AttributeError msg (some x2)) w2 := by
      have hrt : lruReduceAttr (TypeObj.rtOf (fun _ _ _ _ => TypeObj.raise .fuel) 1)
          (.obj 1) (lruWrapperWorld attrs) =
          TypeObj.pyGetAttr rtb (.obj 1) "__qualname__" (lruWrapperWorld attrs) := rfl
      rw [hrt]
      exact hpy
    rw [hred]
    simp only [lruErrInfo]
    change some (TypeObj.B.AttributeError, msg) =
      some (TypeObj.B.AttributeError, "'functools._lru_cache_wrapper' object has no attribute '__qualname__'")
    rw [show msg = "'functools._lru_cache_wrapper' object has no attribute '__qualname__'" from lruAttrMsg_eq]

/-- `lru_cache_copy` and `lru_cache_deepcopy` (`Modules/_functoolsmodule.c:1821-1830`):
`Py_NewRef(self)` returns the very same wrapper object, whatever its mode and cache state:
the result has the same identity, mode and state as `self`, the allocation counter `nextId` is
unchanged (no fresh wrapper is allocated), and a fresh equal wrapper would have identity
`self.id + 1`, different from the result's. Both functions have the same body and ignore their
argument (`args` tuple / `memo`). -/
def LruCopyBody : Prop :=
  ∀ (K V : Type) (nextId : Nat) (self : LruRef K V),
    self.id < nextId →
    let (out, nextId') := lruCopy nextId self
    let (deep, nextId'') := lruDeepcopy nextId self
    out = self ∧ deep = self ∧
    out.id = self.id ∧ out.mode = self.mode ∧ out.state = self.state ∧
    nextId' = nextId ∧ nextId'' = nextId ∧
    out.id < nextId' ∧
    (⟨self.id + 1, self.mode, self.state⟩ : LruRef K V).id ≠ out.id

theorem lruCopyBody_proven : LruCopyBody := by
  intro K V nextId self h
  simp [lruCopy, lruDeepcopy, h]

end PyLean.CoreLibs.Functools
