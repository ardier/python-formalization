import PyLean.BytesObj.Seq.IterProps
import PyLean.LongObj.Conv
import PyLean.ListSort.Props
import PyLean.UnicodeObj.ObjectJoinProps

/-! Exact builtin slots, CPython 3.15.2 on LP64, no overrides or concurrent mutation.
Resource failures outside the component models remain outside this composition. -/
namespace PyLean.BuiltinSeq
open PyLean LongObj BytesObj.Seq UnicodeObj

/-- Only ready objects with the exact built-in sequence slots. -/
inductive Input where
  | bytes (b : List Nat)
  | str (s : Str)
  | list (xs : List Int)

/-- PyObject_Size, Objects/abstract.c:57-72. These three sq_length slots are
nonnegative, so neither the error exit nor mapping fallback can be taken.
Objects/bytesobject.c:1528-1531, unicodeobject.c:12275-12278, listobject.c:671-674. -/
def objectSize : Input → Int
  | .bytes b => b.length
  | .str s => s.length
  | .list xs => listLength xs

/-- builtin_len, Python/bltinmodule.c:1998-2009. PyLong_FromSsize_t uses
PYLONG_FROM_INT, Objects/longobject.c:370-401. -/
def builtinLen (v : Input) : Int := (fromCInt (objectSize v)).toInt

/-- PyNumber_Absolute dispatches through nb_absolute on exact int,
Objects/abstract.c:1370-1394 and Objects/longobject.c:5289-5296. -/
def numberAbsolute (x : Long) : Long := longAbs x

/-- builtin_abs, Python/bltinmodule.c:368-372. -/
def builtinAbs (n : Int) : Int := (numberAbsolute (Long.ofInt n)).toInt

/-- PySequence_List on an exact list, Objects/abstract.c:2081-2101.
The fast extension of the new empty list can fail during preallocation. -/
def sequenceList (xs : List Int) := listExtendFast LObj.empty xs

/-- builtin_sorted, Python/bltinmodule.c:2745-2773, one argument and no keyword.
The new list has the stock sort slot and comparing exact ints cannot call Python.
list_sort_impl, Objects/listobject.c:2965-3229, no key and reverse false. -/
def builtinSorted (xs : List Int) : Py (List Int) := do
  let fresh ← sequenceList xs
  return ListSort.listSort (fun a b : Int => decide (a < b)) fresh.items

/-- Consume until exhaustion. Preserve any iterator exception. The extra call
in collectReverse observes StopIteration on the unmodified list. -/
def collect {α : Type} : List (Py (Option α)) → Py (List α)
  | [] => .error .modelFuel
  | .error e :: _ => .error e
  | .ok none :: _ => .ok []
  | .ok (some a) :: t => do return a :: (← collect t)

/-- reversed_new_impl selects __reversed__, Objects/enumobject.c:366-404.
The list slot and next are Objects/listobject.c:4204-4265. The value projection
of list() on a fresh iterator excludes allocation failure and mutation. -/
def collectReverse {α : Type} (xs : List α) : Py (List α) :=
  collect (listIterTake listRevIterNext xs (xs.length + 1) (listReversed xs))

/-- unicode_join, Objects/unicodeobject.c:12268-12272, dispatches to PyUnicode_Join
at 10020-10042. Its singleton fast path returns the first object by reference. -/
def builtinJoin (sep : Str) (parts : List Str) : Py Str :=
  match pyUnicodeJoin (.str sep) (.array (parts.map JItem.exact)) with
  | .error e => .error e
  | .ok .itself => .ok (parts.headD [])
  | .ok (.fresh s _ _) => .ok s
end PyLean.BuiltinSeq
