import PyLean.Registry
import PyLean.Bisect.Model
import PyLean.Bisect.Props
import PyLean.Bisect.Diff

/-!
`Modules/_bisectmodule.c`, CPython 3.15.2: `_bisect.bisect_left`, `bisect_right`,
`insort_left`, `insort_right`, their helpers `get_sq_item` and
`internal_bisect_left`/`internal_bisect_right`, over `TypeObj` (fallible, world-changing
keys and comparisons).

The model mirrors the C bodies line by line: `get_sq_item` (:32-50), the unsigned
midpoint `((size_t)lo + hi) / 2` (:78, :258), the `tp_richcompare` fast path with its
`NotImplemented` fallback (:98-137, :278-317), `Py_EnterRecursiveCall` (:69, :249),
`hi == -1` meaning `PySequence_Size` (:60-64, :240-244), the Argument Clinic `lo`/`hi`
conversions (`Modules/clinic/_bisectmodule.c.h`), and `insort`'s `key(x)` first call and
`PyList_CheckExact` / `_PyObject_CallMethod("insert", "nO")` branches (:197-230,
:379-411).
-/

namespace PyLean.Bisect

open PyLean.Registry

def entries : List Entry := [
  { id := "bisect-get-sq-item", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["get_sq_item"]
    statement := "get_sq_item returns Py_TYPE(s)->tp_as_sequence->sq_item when it is present; otherwise it raises TypeError '%.200s is not a sequence' when the type also has tp_as_mapping->mp_subscript, and TypeError \"'%.200s' object does not support indexing\" otherwise (tp_name cut at 200 UTF-8 bytes), leaving the world unchanged."
    source := "Modules/_bisectmodule.c:32-50"
    status := .proven, prop := ``GetSqItemExact, thm := some ``getSqItemExact_proven },
  { id := "bisect-comparison-nonvacuous", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_right", "_bisect_bisect_right_impl", "internal_bisect_left", "_bisect_bisect_left_impl"]
    statement := "The comparison assumption HonestLtOn/StrictWeakOn is non-vacuous in the standard world (a world with the real int and float tp_richcompare slots): on ints 0, 1, 2 and on floats 0.0, 1.0, 2.0 (no NaN) long_richcompare/float_richcompare computes a strict weak order without raising and leaves the world unchanged; its fast-path condition allows a direct tp_richcompare returning a bool, NotImplemented (clearing the slot and falling back to PyObject_RichCompareBool), or another object whose PyObject_IsTrue equals the order."
    source := "Objects/object.c:1122; Modules/_bisectmodule.c:98-137 and :278-317"
    status := .proven, prop := ``HonestLtAtNonvacuous, thm := some ``honestLtAt_nonvacuous
    notes := "Proves the comparison hypothesis of bisect-right-partition and bisect-left-partition can hold (the earlier HonestLt asked every tp_richcompare call to return a bool, which object_richcompare never does for <)." },
  { id := "bisect-key-nonvacuous", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_right", "_bisect_bisect_right_impl", "internal_bisect_left", "_bisect_bisect_left_impl",
      "_bisect_insort_right_impl", "_bisect_insort_left_impl"]
    statement := "The key hypothesis KeyIsOn is non-vacuous in the standard world: with key = abs (the builtin_function_or_method abs in stdCmpWorld) on the standard ints -1, 0, 1 (list elements and x), calling the key computes abs (abs(-1)=1, abs(0)=0, abs(1)=1) without changing the world, so the keyed branch of the searches and insort is reachable; the key is called at the search world only, on the list elements (and x for insort), not on every value or world."
    source := "Modules/_bisectmodule.c:86-93, :207-214, :266-273, :389-396; Objects/abstract.c:1374"
    status := .proven, prop := ``KeyedNonvacuous, thm := some ``keyed_nonvacuous },
  { id := "bisect-right-partition", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_right", "_bisect_bisect_right_impl"]
    statement := "For any sequence, 0 <= lo <= hiEff <= n with hi = -1 or None meaning PySequence_Size(list) = n, any comparison assumption HonestLtOn w rt (ProbeSet item k get n) lt and StrictWeakOn (ProbeSet item k get n) lt restricted to the values actually compared (the search item and the keys key(a[m]) of the probed elements 0 <= m < n; not all values, so NaNs or incomparable pairs outside the list are irrelevant), where PyObject_RichCompareBool computes lt without changing the world and the direct tp_richcompare fast path returns the bool lt, NotImplemented with the PyObject_RichCompareBool fallback, or another object whose PyObject_IsTrue is lt, all without changing the world (non-vacuous by bisect-comparison-nonvacuous on standard ints and floats without NaN), and any key computing k on the list elements at the search world (KeyIsOn; non-vacuous by bisect-key-nonvacuous), internal_bisect_right (and _bisect_bisect_right_impl, which calls it) returns ip in [lo, hiEff] with not (lt item (key(a[m]))) for lo <= m < ip and lt item (key(a[m])) for ip <= m < hiEff, leaving the world unchanged."
    source := "docstring Modules/_bisectmodule.c:157-166; body :52-145 and :169-175; Objects/object.c:1122"
    status := .proven, prop := ``BisectRightPartition, thm := some ``bisectRightPartition_proven
    notes := "The comparison step mirrors the tp_richcompare fast path (compare may be cleared to NULL on NotImplemented and the loop carries the cleared slot), the NotImplemented fallback and PyObject_IsTrue; non-vacuity is honestLtAt_nonvacuous (bisect-comparison-nonvacuous). The loop uses bisectFuel = 64, enough for every Py_ssize_t interval with 0 <= lo (proved)." },
  { id := "bisect-left-partition", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_left", "_bisect_bisect_left_impl"]
    statement := "For any sequence, 0 <= lo <= hiEff <= n with hi = -1 or None meaning PySequence_Size(list) = n, any comparison assumption HonestLtOn w rt (ProbeSet item k get n) lt and StrictWeakOn (ProbeSet item k get n) lt restricted to the values actually compared (the search item and the keys key(a[m]) of the probed elements 0 <= m < n; not all values), where PyObject_RichCompareBool computes lt without changing the world and the direct tp_richcompare fast path returns the bool lt, NotImplemented with the PyObject_RichCompareBool fallback, or another object whose PyObject_IsTrue is lt, all without changing the world (non-vacuous by bisect-comparison-nonvacuous on standard ints and floats without NaN), and any key computing k on the list elements at the search world (KeyIsOn; non-vacuous by bisect-key-nonvacuous), internal_bisect_left (and _bisect_bisect_left_impl, which calls it) returns ip in [lo, hiEff] with lt (key(a[m])) item for lo <= m < ip and not (lt (key(a[m])) item) for ip <= m < hiEff, leaving the world unchanged."
    source := "docstring Modules/_bisectmodule.c:338-347; body :232-325 and :350-356; Objects/object.c:1122"
    status := .proven, prop := ``BisectLeftPartition, thm := some ``bisectLeftPartition_proven
    notes := "Same comparison fast/generic paths as the right search (the cleared-slot state is carried through the loop); non-vacuity is honestLtAt_nonvacuous (bisect-comparison-nonvacuous). The loop uses bisectFuel = 64, enough for every Py_ssize_t interval with 0 <= lo." },
  { id := "bisect-bounds", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_bisect_right_impl", "_bisect_bisect_left_impl",
      "_bisect_insort_right_impl", "_bisect_insort_left_impl"]
    statement := "For bisect_left/right and insort_left/right: a negative int lo raises ValueError('lo cannot be negative') before hi is converted; an int lo outside Py_ssize_t raises OverflowError('Python int too large to convert to C ssize_t'); an int hi inside Py_ssize_t passes through (hi = -1 reaches the search, which treats it as len(a)); an int hi outside Py_ssize_t raises OverflowError(\"cannot fit '<type>' into an index-sized integer\"); a non-index hi raises TypeError(\"argument should be integer or None, not '<type>'\"); hi = None or explicit None passes -1; all four leave the world unchanged on these errors."
    source := "Modules/clinic/_bisectmodule.c.h:84-113, :199-228, :313-342, :428-457; Python/modsupport.c:15-35; Objects/longobject.c:707-751; Objects/abstract.c:1467-1515"
    status := .proven, prop := ``BisectBounds, thm := some ``bisectBounds_proven
    notes := "The public wrappers start after _PyArg_UnpackKeywords (argument-list/keyword-name errors are not modelled); the clinic lo and hi conversions and their order are mirrored." },
  { id := "bisect-hi-minus-one", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_right", "_bisect_bisect_right_impl",
      "internal_bisect_left", "_bisect_bisect_left_impl"]
    statement := "For hi = -1 (Argument Clinic's encoding of hi = None and of an explicit -1), internal_bisect_right and internal_bisect_left (and their _impl callers) call PySequence_Size(list): its exception propagates unchanged, and on success with n = len(list) the search is the loop with hi = n."
    source := "Modules/_bisectmodule.c:60-64 and :240-244"
    status := .proven, prop := ``BisectHiMinusOne, thm := some ``bisectHiMinusOne_proven },
  { id := "bisect-failure", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_right", "_bisect_bisect_right_impl",
      "internal_bisect_left", "_bisect_bisect_left_impl",
      "_bisect_insort_right_impl", "_bisect_insort_left_impl"]
    statement := "A get_sq_item TypeError, a Py_EnterRecursiveCall failure (both messages), and a key(x) failure in insort propagate unchanged with the world the callback left, before any insertion; a failed search inside the insort bodies (internal_bisect_right/left returning the error, C index < 0 at :215-216 and :397-398) propagates unchanged with the world the search left, with key None or after key(x), before any insertion; a PySequence_Size failure with hi = -1 is covered by bisect-hi-minus-one."
    source := "Modules/_bisectmodule.c:60-71, :207-216, :240-251, :389-398"
    status := .proven, prop := ``BisectFailure, thm := some ``bisectFailure_proven },
  { id := "bisect-insort-right-sorted", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_right_impl"]
    statement := "For an exact list sorted by a key computing k on the list elements and x at the search world (KeyIsOn; non-vacuous by bisect-key-nonvacuous) under HonestLtOn w rt (ProbeSet (k x) k get len(xs)) lt and StrictWeakOn (ProbeSet (k x) k get len(xs)) lt on the values actually compared (k x and the keys of the list elements; non-vacuous by bisect-comparison-nonvacuous on standard ints and floats without NaN), insort_right (default lo = 0, hi = None) returns None and inserts exactly one element at the search's rightmost position: every element before ip has not (lt (k x) (k elem)) and every element from ip on has lt (k x) (k elem), so elements equal to x lie before ip; the list stays sorted by the key and the result is a permutation of x :: xs."
    source := "docstring Modules/_bisectmodule.c:187-194; body :197-230; Objects/listobject.c:503-543"
    status := .proven, prop := ``InsortRightList, thm := some ``insortRightList_proven
    notes := "Exact list, default bounds; the rightmost partition is stated explicitly and distinguishes this from insort_left. Non-exact targets are in bisect-insort-non-exact; explicit lo/hi are in bisect-insort-right-bounds. key(x) runs first and the search item becomes key(x) while key is still applied to probed elements." },
  { id := "bisect-insort-left-sorted", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_left_impl"]
    statement := "For an exact list sorted by a key computing k on the list elements and x at the search world (KeyIsOn; non-vacuous by bisect-key-nonvacuous) under HonestLtOn w rt (ProbeSet (k x) k get len(xs)) lt and StrictWeakOn (ProbeSet (k x) k get len(xs)) lt on the values actually compared (k x and the keys of the list elements; non-vacuous by bisect-comparison-nonvacuous on standard ints and floats without NaN), insort_left (default lo = 0, hi = None) returns None and inserts exactly one element at the search's leftmost position: every element before ip has lt (k elem) (k x) and every element from ip on has not (lt (k elem) (k x)), so elements equal to x lie from ip on; the list stays sorted by the key and the result is a permutation of x :: xs."
    source := "docstring Modules/_bisectmodule.c:369-376; body :379-411; Objects/listobject.c:503-543"
    status := .proven, prop := ``InsortLeftList, thm := some ``insortLeftList_proven
    notes := "Exact list, default bounds; the leftmost partition is stated explicitly and distinguishes this from insort_right. Non-exact targets are in bisect-insort-non-exact; explicit lo/hi are in bisect-insort-left-bounds." },
  { id := "bisect-insort-right-bounds", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_right_impl"]
    statement := "For an exact list sorted by a key computing k on the list elements and x at the search world (KeyIsOn; non-vacuous by bisect-key-nonvacuous) under HonestLtOn w rt (ProbeSet (k x) k get len(xs)) lt and StrictWeakOn (ProbeSet (k x) k get len(xs)) lt, and any 0 <= lo <= hi <= len(xs), insort_right(lo, hi) returns None and inserts at ip in [lo, hi] with the bisect_right partition on [lo, hi] (not (lt (k x) (k elem)) before ip, lt (k x) (k elem) from ip on) and the result is a permutation of x :: xs; no global sortedness is claimed outside the full range."
    source := "docstring Modules/_bisectmodule.c:187-194; body :197-230; Modules/_bisectmodule.c:52-145"
    status := .proven, prop := ``InsortRightBounds, thm := some ``insortRightBounds_proven },
  { id := "bisect-insort-left-bounds", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_left_impl"]
    statement := "For an exact list sorted by a key computing k on the list elements and x at the search world (KeyIsOn; non-vacuous by bisect-key-nonvacuous) under HonestLtOn w rt (ProbeSet (k x) k get len(xs)) lt and StrictWeakOn (ProbeSet (k x) k get len(xs)) lt, and any 0 <= lo <= hi <= len(xs), insort_left(lo, hi) returns None and inserts at ip in [lo, hi] with the bisect_left partition on [lo, hi] (lt (k elem) (k x) before ip, not (lt (k elem) (k x)) from ip on) and the result is a permutation of x :: xs; no global sortedness is claimed outside the full range."
    source := "docstring Modules/_bisectmodule.c:369-376; body :379-411; Modules/_bisectmodule.c:232-325"
    status := .proven, prop := ``InsortLeftBounds, thm := some ``insortLeftBounds_proven },
  { id := "bisect-insort-non-exact", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_right_impl", "_bisect_insort_left_impl"]
    statement := "When the PyList_CheckExact(a) check after the search finds a non-list type (typeOf w a != list), both insort_right and insort_left call a.insert(ip, x) with the search's ip and x: on success they return None with the world the call left, a raising call propagates its exception, and a raising key(x) propagates before the search."
    source := "Modules/_bisectmodule.c:221-227 and :402-408; Objects/call.c:679-699"
    status := .proven, prop := ``InsortNonExact, thm := some ``insortNonExact_proven }
]

end PyLean.Bisect
