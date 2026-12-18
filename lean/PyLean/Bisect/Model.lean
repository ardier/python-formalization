import PyLean.TypeObj.Wrappers

/-!
`Modules/_bisectmodule.c`, CPython 3.15.2, over the object model of `TypeObj`.

* `get_sq_item` (:32-50): the `tp_as_sequence->sq_item` lookup once per search, or the
  `TypeError` naming `tp_name` (`%.200s`, cut at 200 UTF-8 bytes) and saying "is not a
  sequence" when the type also has `mp_subscript`.
* `internal_bisect_right` (:52-145) and `internal_bisect_left` (:232-325): `hi == -1`
  means `PySequence_Size(list)`, then `get_sq_item`, then `Py_EnterRecursiveCall`, then
  the binary-search loop. Every element access (`sq_item`), key call
  (`PyObject_CallOneArg(key, litem)`), direct `tp_richcompare` fast-path call, generic
  `PyObject_RichCompareBool`, and `PyObject_IsTrue` of a non-bool result is Python code
  over the world and may raise or change it. `compare` is the item type's
  `tp_richcompare` read once before the loop and cleared to NULL when a fast-path call
  returns `NotImplemented` (:116-119, :296-299).
* `_bisect_bisect_right_impl` (:169-175), `_bisect_bisect_left_impl` (:350-356): the
  clinic bodies, each calling its internal search. `bisectRightPublic` /
  `bisectLeftPublic` add the Argument Clinic conversions (`Modules/clinic/_bisectmodule.c.h`:
  `lo: Py_ssize_t(allow_negative=False)` through `_PyNumber_Index` + `PyLong_AsSsize_t`
  and the `"lo cannot be negative"` check, then `hi` through
  `_Py_convert_optional_to_ssize_t`, `Python/modsupport.c:15-35`) so properties can be
  stated of the Python-level functions. `_PyArg_UnpackKeywords` itself is not modelled:
  the public models start from unpacked values (callers pass valid argument lists).
* `_bisect_insort_right_impl` (:197-230), `_bisect_insort_left_impl` (:379-411): with
  `key != None`, `key(x)` runs first and the search item becomes `key(x)` while the key
  is still applied to every probed element (:207-213, :389-395). Then
  `PyList_CheckExact(a)` uses `PyList_Insert` (`ins1`, `Objects/listobject.c:503-543`:
  clip `where` into `[0, n]` and insert), otherwise
  `_PyObject_CallMethod(a, "insert", "nO", index, x)` (`Objects/call.c:679-699`:
  `PyObject_GetAttr`, `PyCallable_Check`, call with `(PyLong_FromSsize_t(index), x)`).

The recursion guard `Py_EnterRecursiveCall` is modelled as a fallible hook `enterRec`:
its failure (a `RecursionError` from the C stack check) propagates; `Py_LeaveRecursiveCall`
is a no-op in 3.15 (`Include/internal/pycore_ceval.h:256-258`). The exact stack accounting
and message are not modelled. Reference decrements (`Py_DECREF`, `Py_SETREF`) are not
modelled (no finalization model); `list_resize` failure (`MemoryError`) is out of scope.
The binary-search loop uses fuel `bisectFuel = 64`; for `0 ≤ lo ≤ hi ≤ sys.maxsize` each
iteration halves the interval, so 64 iterations suffice (proved in `Props.lean`), while
out-of-contract negative `lo` can cycle in C through the unsigned midpoint cast.
-/

namespace PyLean.Bisect

open PyLean TypeObj

/-- `Py_ssize_t` cast to `size_t` on a 64-bit build, then back to a non-negative `Nat`
(`(size_t)lo` at `Modules/_bisectmodule.c:78` / `:258`). -/
def sizeT (i : Int) : Nat := (i % (2 ^ 64 : Int)).toNat

/-- `mid = ((size_t)lo + hi) / 2`, `Modules/_bisectmodule.c:78` / `:258`: the addition
and division are unsigned 64-bit operations (issue 13496). The result is at most
`2^63 - 1`, so `assert(mid >= 0)` always holds. -/
def bisectMid (lo hi : Int) : Int :=
  (((sizeT lo + sizeT hi) % 2 ^ 64) / 2 : Nat)

/-- Fuel for the search loop: enough for every `Py_ssize_t` interval with `0 ≤ lo`. -/
def bisectFuel : Nat := 64

/-- `get_sq_item(s)`, `Modules/_bisectmodule.c:32-50`: return `Py_TYPE(s)->tp_as_sequence->sq_item`
if present; otherwise `TypeError` `"%.200s is not a sequence"` when the type has
`tp_as_mapping->mp_subscript`, else `TypeError` `"'%.200s' object does not support indexing"`.
The world is not changed. -/
def getSqItem (s : Val) : M SlotFn := do
  let w ← getW
  match slotIn w s .sq_item with
  | some f => pure f
  | none =>
    if (slotIn w s .mp_subscript).isSome then
      typeErr s!"{trunc 200 (typeName w s)} is not a sequence"
    else
      typeErr s!"'{trunc 200 (typeName w s)}' object does not support indexing"

/-- The comparison step of `internal_bisect_right`, `Modules/_bisectmodule.c:98-137`,
for `item < litem`; returns whether to move `lo` to `mid + 1` (`goRight`) and the updated
`compare` pointer (`none` after `NotImplemented`). The fast path calls
`compare(item, litem, Py_LT)` directly when `litem` has the item's exact type; `Py_True`
goes left, `Py_False` goes right, `NotImplemented` clears `compare` and falls back to
`PyObject_RichCompareBool`, any other object is tested with `PyObject_IsTrue`. The generic
path is `PyObject_RichCompareBool(item, litem, Py_LT)`. -/
def compareRight (rt : Rt) (compare : Option SlotFn) (tp : Addr) (item litem : Val) :
    M (Bool × Option SlotFn) := do
  let w ← getW
  match compare with
  | some f =>
    if typeOf w litem == tp then
      let resObj ← callRichcompare rt f item litem .lt
      match resObj with
      | .bool true => pure (false, compare)
      | .bool false => pure (true, compare)
      | .notImpl =>
        let lt ← richCompareBool rt item litem .lt
        pure (!lt, none)
      | _ =>
        let t ← rt.isTrue resObj
        pure (!t, compare)
    else
      let lt ← richCompareBool rt item litem .lt
      pure (!lt, compare)
  | none =>
    let lt ← richCompareBool rt item litem .lt
    pure (!lt, compare)

/-- The comparison step of `internal_bisect_left`, `Modules/_bisectmodule.c:278-317`,
for `litem < item`; the same fast path, `NotImplemented` fallback and generic path in
C's order. -/
def compareLeft (rt : Rt) (compare : Option SlotFn) (tp : Addr) (item litem : Val) :
    M (Bool × Option SlotFn) := do
  let w ← getW
  match compare with
  | some f =>
    if typeOf w litem == tp then
      let resObj ← callRichcompare rt f litem item .lt
      match resObj with
      | .bool true => pure (true, compare)
      | .bool false => pure (false, compare)
      | .notImpl =>
        let lt ← richCompareBool rt litem item .lt
        pure (lt, none)
      | _ =>
        let t ← rt.isTrue resObj
        pure (t, compare)
    else
      let lt ← richCompareBool rt litem item .lt
      pure (lt, compare)
  | none =>
    let lt ← richCompareBool rt litem item .lt
    pure (lt, compare)

/-- The `while (lo < hi)` loop of `internal_bisect_right`, `Modules/_bisectmodule.c:74-140`.
`sqItem` is the function pointer from `get_sq_item`, `tp` and `compare` are those read at
`:72-73`. The world is threaded through every Python call. Fuel exhaustion while `lo < hi`
is the model's `.fuel`, never a Python outcome. -/
def bisectRightLoop (rt : Rt) (sqItem : SlotFn) (tp : Addr) (list item key : Val) :
    Nat → Int → Int → Option SlotFn → M Int
  | 0, lo, hi, _ =>
    if lo < hi then raise .fuel else pure lo
  | fuel + 1, lo, hi, compare =>
    if lo < hi then do
      let mid := bisectMid lo hi
      let litem ← callSqItem rt sqItem list mid
      let litem ←
        if key.is .none then pure litem
        else pyCallOneArg rt key litem
      let (goRight, compare') ← compareRight rt compare tp item litem
      if goRight then
        bisectRightLoop rt sqItem tp list item key fuel (mid + 1) hi compare'
      else
        bisectRightLoop rt sqItem tp list item key fuel lo mid compare'
    else pure lo

/-- The `while (lo < hi)` loop of `internal_bisect_left`, `Modules/_bisectmodule.c:254-320`. -/
def bisectLeftLoop (rt : Rt) (sqItem : SlotFn) (tp : Addr) (list item key : Val) :
    Nat → Int → Int → Option SlotFn → M Int
  | 0, lo, hi, _ =>
    if lo < hi then raise .fuel else pure lo
  | fuel + 1, lo, hi, compare =>
    if lo < hi then do
      let mid := bisectMid lo hi
      let litem ← callSqItem rt sqItem list mid
      let litem ←
        if key.is .none then pure litem
        else pyCallOneArg rt key litem
      let (goRight, compare') ← compareLeft rt compare tp item litem
      if goRight then
        bisectLeftLoop rt sqItem tp list item key fuel (mid + 1) hi compare'
      else
        bisectLeftLoop rt sqItem tp list item key fuel lo mid compare'
    else pure lo

/-- `internal_bisect_right`, `Modules/_bisectmodule.c:52-145`. `hi == -1` means
`PySequence_Size(list)` (:60-64); then `get_sq_item(list)` (:65-68); then
`Py_EnterRecursiveCall(" in _bisect.bisect_right")` (:69-71); then `tp = Py_TYPE(item)`
and `compare = tp->tp_richcompare` (:72-73) and the loop. `-1` returns are the `M` error
path. -/
def internalBisectRight (rt : Rt) (enterRec : String → M Unit)
    (list item : Val) (lo hi : Int) (key : Val) : M Int := do
  let hi ← if hi == -1 then pySequenceSize rt list else pure hi
  let sqItem ← getSqItem list
  enterRec " in _bisect.bisect_right"
  let w ← getW
  let tp := typeOf w item
  let compare := slotOf w tp .tp_richcompare
  bisectRightLoop rt sqItem tp list item key bisectFuel lo hi compare

/-- `internal_bisect_left`, `Modules/_bisectmodule.c:232-325`. -/
def internalBisectLeft (rt : Rt) (enterRec : String → M Unit)
    (list item : Val) (lo hi : Int) (key : Val) : M Int := do
  let hi ← if hi == -1 then pySequenceSize rt list else pure hi
  let sqItem ← getSqItem list
  enterRec " in _bisect.bisect_left"
  let w ← getW
  let tp := typeOf w item
  let compare := slotOf w tp .tp_richcompare
  bisectLeftLoop rt sqItem tp list item key bisectFuel lo hi compare

/-- `_bisect_bisect_right_impl`, `Modules/_bisectmodule.c:169-175`. -/
def bisectRightImpl (rt : Rt) (enterRec : String → M Unit)
    (a x : Val) (lo hi : Int) (key : Val) : M Int :=
  internalBisectRight rt enterRec a x lo hi key

/-- `_bisect_bisect_left_impl`, `Modules/_bisectmodule.c:350-356`. -/
def bisectLeftImpl (rt : Rt) (enterRec : String → M Unit)
    (a x : Val) (lo hi : Int) (key : Val) : M Int :=
  internalBisectLeft rt enterRec a x lo hi key

/-- Argument Clinic's `lo: Py_ssize_t(allow_negative=False)` conversion,
`Modules/clinic/_bisectmodule.c.h:84-101`: `_PyNumber_Index` (its exception propagates),
then `PyLong_AsSsize_t` (`OverflowError("Python int too large to convert to C ssize_t")`
outside `Py_ssize_t`, `Objects/longobject.c:707-751`), then `lo < 0` raises
`ValueError("lo cannot be negative")`. -/
def convLo (rt : Rt) (v : Val) : M Int := do
  let iobj ← numberIndex rt v
  let w ← getW
  match intOf w iobj with
  | some i =>
    if i < ssizeMin ∨ i > ssizeMax then
      overflowErr "Python int too large to convert to C ssize_t"
    else if i < 0 then
      valueErr "lo cannot be negative"
    else pure i
  | none => gapAt "convLo: _PyNumber_Index returned a non-int"

/-- `hi: Py_ssize_t(c_default='-1', accept={int, NoneType}) = None`:
`_Py_convert_optional_to_ssize_t`, `Python/modsupport.c:15-35`: `None` leaves `-1`;
otherwise `_PyIndex_Check` is required (else `TypeError("argument should be integer or
None, not '%.200s'")`) and `PyNumber_AsSsize_t(obj, PyExc_OverflowError)` is used
(`Objects/abstract.c:1467-1515`; out of range gives `OverflowError("cannot fit '%.200s'
into an index-sized integer")` naming the original object's type). -/
def convHi (rt : Rt) (v : Val) : M Int := do
  if v.is .none then pure (-1)
  else
    let w ← getW
    if indexCheck w v then
      numberAsSsize rt v (some B.OverflowError)
    else
      typeErr s!"argument should be integer or None, not '{trunc 200 (typeName w v)}'"

/-- `_bisect.bisect_right`'s clinic wrapper then `_bisect_bisect_right_impl`:
`lo` is converted first, then `hi`, then the keyword-only `key` defaults to `None`
(`Modules/clinic/_bisectmodule.c.h:74-120`). The public model starts after
`_PyArg_UnpackKeywords`; `none` means the argument was omitted. -/
def bisectRightPublic (rt : Rt) (enterRec : String → M Unit)
    (a x : Val) (loVal hiVal keyVal : Option Val) : M Int := do
  let lo ← match loVal with | none => pure 0 | some v => convLo rt v
  let hi ← match hiVal with | none => pure (-1) | some v => convHi rt v
  bisectRightImpl rt enterRec a x lo hi (keyVal.getD .none)

/-- `_bisect.bisect_left`'s clinic wrapper then `_bisect_bisect_left_impl`
(`Modules/clinic/_bisectmodule.c.h:293-349`). -/
def bisectLeftPublic (rt : Rt) (enterRec : String → M Unit)
    (a x : Val) (loVal hiVal keyVal : Option Val) : M Int := do
  let lo ← match loVal with | none => pure 0 | some v => convLo rt v
  let hi ← match hiVal with | none => pure (-1) | some v => convHi rt v
  bisectLeftImpl rt enterRec a x lo hi (keyVal.getD .none)

/-- `PyList_Insert(a, index, x)` on an exact list (`Objects/listobject.c:503-543`, `ins1`):
negative `index` adds `len`, then the index is clipped into `[0, len]` and `x` inserted.
`list_resize` failure (`MemoryError`) is out of scope. -/
def listInsertExact (a x : Val) (index : Int) : M Unit := do
  let w ← getW
  match a with
  | .obj addr =>
    match w.get addr with
    | .val o =>
      match o.body with
      | .list xs =>
        let n : Int := xs.length
        let pos := if index < 0 then (if index + n < 0 then 0 else index + n) else index
        let pos := if pos > n then n else pos
        modObj addr fun o => { o with body := .list (xs.insertIdx pos.toNat x) }
      | _ => gapAt "listInsertExact: not a list"
    | .ty _ _ => gapAt "listInsertExact: type cell"
  | _ => gapAt "listInsertExact: not a heap object"

/-- `_PyObject_CallMethod(a, state->str_insert, "nO", index, x)`,
`Objects/call.c:679-699`: `PyObject_GetAttr(a, "insert")`; if it is not callable,
`TypeError("attribute of type '%.200s' is not callable")`; else call it with the index
as a `Py_ssize_t`-derived int and `x`. The returned object is discarded by the caller
(`Py_DECREF(result)`) and `None` is returned. -/
def callMethodInsert (rt : Rt) (a : Val) (index : Int) (x : Val) : M Unit := do
  let callable ← rt.getAttr a "insert"
  let w ← getW
  if !pyCallableCheck w callable then
    typeErr s!"attribute of type '{trunc 200 (typeName w callable)}' is not callable"
  else
    let _ ← rt.call callable [.int index, x] []
    pure ()

/-- `_bisect_insort_right_impl`, `Modules/_bisectmodule.c:197-230`: with `key == None`
search for `x`; otherwise `key_x = key(x)` (its exception propagates) and search for
`key_x` with `key` still applied to each probed element. Then exact lists use
`PyList_Insert` (:217-219), other objects `_PyObject_CallMethod(..., "insert", "nO", ...)`
(:221-227); both return `None`. -/
def insortRightImpl (rt : Rt) (enterRec : String → M Unit)
    (a x : Val) (lo hi : Int) (key : Val) : M Val := do
  let index ←
    if key.is .none then
      internalBisectRight rt enterRec a x lo hi key
    else do
      let keyX ← pyCallOneArg rt key x
      internalBisectRight rt enterRec a keyX lo hi key
  let w ← getW
  if typeOf w a == B.list then
    listInsertExact a x index
  else
    callMethodInsert rt a index x
  pure .none

/-- `_bisect_insort_left_impl`, `Modules/_bisectmodule.c:379-411`. -/
def insortLeftImpl (rt : Rt) (enterRec : String → M Unit)
    (a x : Val) (lo hi : Int) (key : Val) : M Val := do
  let index ←
    if key.is .none then
      internalBisectLeft rt enterRec a x lo hi key
    else do
      let keyX ← pyCallOneArg rt key x
      internalBisectLeft rt enterRec a keyX lo hi key
  let w ← getW
  if typeOf w a == B.list then
    listInsertExact a x index
  else
    callMethodInsert rt a index x
  pure .none

/-- `_bisect.insort_right`'s clinic wrapper then `_bisect_insort_right_impl`
(`Modules/clinic/_bisectmodule.c.h:189-235`). -/
def insortRightPublic (rt : Rt) (enterRec : String → M Unit)
    (a x : Val) (loVal hiVal keyVal : Option Val) : M Val := do
  let lo ← match loVal with | none => pure 0 | some v => convLo rt v
  let hi ← match hiVal with | none => pure (-1) | some v => convHi rt v
  insortRightImpl rt enterRec a x lo hi (keyVal.getD .none)

/-- `_bisect.insort_left`'s clinic wrapper then `_bisect_insort_left_impl`
(`Modules/clinic/_bisectmodule.c.h:408-464`). -/
def insortLeftPublic (rt : Rt) (enterRec : String → M Unit)
    (a x : Val) (loVal hiVal keyVal : Option Val) : M Val := do
  let lo ← match loVal with | none => pure 0 | some v => convLo rt v
  let hi ← match hiVal with | none => pure (-1) | some v => convHi rt v
  insortLeftImpl rt enterRec a x lo hi (keyVal.getD .none)

end PyLean.Bisect
