import PyLean.TypedSort.Text
import PyLean.BytesObj.Seq.ContentProps
import PyLean.Itertools.CountRepeat

namespace PyLean.TypedSort
open BytesObj.Seq UnicodeObj Itertools
variable {α : Type}

/-- Fresh finite iterator with no callbacks or mutation. Observe length hint
before next, then all values through StopIteration. -/
abbrev Stream (α : Type) := Int × List α

/-- listreviter_len and listreviter_next, Objects/listobject.c:4204-4276. -/
def reverseStream (xs : List α) : Py (Stream α) := do
  let hint := listRevIterLen (listReversed xs) xs
  return (hint, ← BuiltinSeq.collectReverse xs)

/-- Finite repeat_next through the final exhaustion call, Modules/itertoolsmodule.c:3780-3792. -/
def collectRepeat : Nat → RepeatState α → Py (List α)
  | 0, _ => .error .modelFuel
  | fuel + 1, s => do
    match cRepeatNext s with
    | (none, _) => return []
    | (some x, t) => return x :: (← collectRepeat fuel t)

/-- repeat_new with an explicit integer count, then repeat_len, :3734-3757 and :3808-3816.
No operation on the repeated object itself. -/
def repeatStream (x : α) (n : Int) : Py (Stream α) := do
  let s ← cRepeatNew x (some n)
  match cRepeatHint s with
  | .val hint => return (hint, ← collectRepeat (s.cnt.toNat + 1) s)
  | .exc e => .error e
  | _ => .error .modelFuel

/-- list_vectorcall or PySequence_List on these iterators, Objects/listobject.c:3544-3589,
:1478-1543 and :1300-1373, Objects/abstract.c:2081-2101. A failure discards the new list. -/
def materialize (s : Stream α) : Py (List α) :=
  match listExtendIter LObj.empty {hint := .ok s.1, items := s.2} with
  | (o, none) => .ok o.items
  | (_, some e) => .error e

/-- builtin_sorted, Python/bltinmodule.c:2745-2773, no key, reverse false.
Exact list/tuple uses list_extend_fast (Objects/listobject.c:1263-1299).
The iterator path above runs the hint and drain before list_sort_impl (:2965-3229). -/
def sortedText (xs : List Str) : Py (List Str) := do
  let fresh ← listExtendFast LObj.empty xs
  return textSort fresh.items

def sortedStream (sort : List α → List α) (s : Stream α) : Py (List α) := do
  return sort (← materialize s)

def intSort (xs : List Int) := ListSort.listSort (fun a b : Int => decide (a < b)) xs
end PyLean.TypedSort
