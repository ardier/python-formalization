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
  { id := "bisect-right-partition", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_right", "_bisect_bisect_right_impl"]
    statement := "For any sequence, 0 <= lo <= hiEff <= n with hi = -1 or None meaning PySequence_Size(list) = n, any element type whose < is a strict weak order without side effects and any key function without side effects, internal_bisect_right (and _bisect_bisect_right_impl, which calls it) returns ip in [lo, hiEff] with not (item < key(a[m])) for lo <= m < ip and item < key(a[m]) for ip <= m < hiEff, leaving the world unchanged."
    source := "docstring Modules/_bisectmodule.c:157-166; body :52-145 and :169-175"
    status := .proven, prop := ``BisectRightPartition, thm := some ``bisectRightPartition_proven
    notes := "The comparison step mirrors the tp_richcompare fast path, the NotImplemented fallback and PyObject_IsTrue; the loop uses bisectFuel = 64, enough for every Py_ssize_t interval with 0 <= lo (proved)." },
  { id := "bisect-left-partition", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_left", "_bisect_bisect_left_impl"]
    statement := "For any sequence, 0 <= lo <= hiEff <= n with hi = -1 or None meaning PySequence_Size(list) = n, any element type whose < is a strict weak order without side effects and any key function without side effects, internal_bisect_left (and _bisect_bisect_left_impl, which calls it) returns ip in [lo, hiEff] with key(a[m]) < item for lo <= m < ip and not (key(a[m]) < item) for ip <= m < hiEff, leaving the world unchanged."
    source := "docstring Modules/_bisectmodule.c:338-347; body :232-325 and :350-356"
    status := .proven, prop := ``BisectLeftPartition, thm := some ``bisectLeftPartition_proven
    notes := "Same comparison fast/generic paths as the right search; the loop uses bisectFuel = 64, enough for every Py_ssize_t interval with 0 <= lo." },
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
    statement := "A get_sq_item TypeError, a Py_EnterRecursiveCall failure (both messages), and a key(x) failure in insort propagate unchanged with the world the callback left, before any insertion; a PySequence_Size failure with hi = -1 is covered by bisect-hi-minus-one."
    source := "Modules/_bisectmodule.c:60-71, :207-213, :240-251, :389-395"
    status := .proven, prop := ``BisectFailure, thm := some ``bisectFailure_proven },
  { id := "bisect-insort-right-sorted", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_right_impl"]
    statement := "For an exact list sorted by a pure key under a strict weak order <, insort_right (default lo = 0, hi = None) returns None and inserts exactly one element at the search's rightmost position, leaving the list sorted by the key and a permutation of x :: xs."
    source := "docstring Modules/_bisectmodule.c:187-194; body :197-230; Objects/listobject.c:503-543"
    status := .proven, prop := ``InsortRightList, thm := some ``insortRightList_proven
    notes := "Exact list only: the non-exact branch calls a.user insert(index, x) and is not constrained to keep the list sorted; key(x) runs first and the search item becomes key(x) while key is still applied to probed elements." },
  { id := "bisect-insort-left-sorted", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_left_impl"]
    statement := "For an exact list sorted by a pure key under a strict weak order <, insort_left (default lo = 0, hi = None) returns None and inserts exactly one element at the search's leftmost position, leaving the list sorted by the key and a permutation of x :: xs."
    source := "docstring Modules/_bisectmodule.c:369-376; body :379-411; Objects/listobject.c:503-543"
    status := .proven, prop := ``InsortLeftList, thm := some ``insortLeftList_proven
    notes := "Exact list only; the non-exact branch calls a.user insert(index, x)." }
]

end PyLean.Bisect
