import PyLean.LongObj.Compare
import PyLean.CoreLibs.CollAbc.Builtins
import PyLean.StrSearch.Find

/-! CPython 3.15.2. Exact builtin slots, no callbacks or concurrent list
edits. Values only. No failure of temporary storage allocation. -/
namespace PyLean.BuiltinCmp
open LongObj CoreLibs.CollAbc StrSearch

/-- PyObject_RichCompareBool (Objects/object.c:1122-1148) on two exact ints.
long_richcompare (Objects/longobject.c:3626-3635) cannot decline. Use distinct
tags even on ties, since longCompareExact gives zero for equal values. -/
def better (high : Bool) (x best : Int) : Bool :=
  match longRichcompare (.int 0 (.ofInt x)) (.int 1 (.ofInt best)) (if high then .gt else .lt) with
  | .bool b => b
  | .notImplemented => false

/-- min_max, Python/bltinmodule.c:2085-2137. After taking the first item,
the remaining positional arguments or fixed list iterator supply the same
stream. No key. Keep the earlier item on ties. -/
def scan (high : Bool) (best : Int) : List Int → Int
  | [] => best
  | x :: xs => scan high (if better high x best then x else best) xs

/-- builtin_max, Python/bltinmodule.c:2182-2185, positional arguments. -/
def maximum (x y : Int) (rest : List Int) := scan true x (y :: rest)

/-- builtin_min and builtin_max, Python/bltinmodule.c:2165-2168,2182-2185.
One exact list argument, no default (min_max:2074-2079,2138-2150). -/
def extreme (high : Bool) : List Int → Py Int
  | [] => .error (.valueError ((if high then "max" else "min") ++ "() iterable argument is empty"))
  | x :: xs => .ok (scan high x xs)

/-- list_contains, Objects/listobject.c:677-693. EqOps.same models the identity
shortcut before equality (Objects/object.c:1122-1148). On exact ints and exact
strings this gives the same answer for all consistent identity assignments
(longobject.c:3626-3635, unicodeobject.c:11263-11295). -/
def member {α : Type} [DecidableEq α] (xs : List α) (x : α) : Py Bool :=
  listContains ⟨fun _ _ => false, fun a b => .ok (decide (a = b))⟩ x xs

/-- PyUnicode_Contains, Objects/unicodeobject.c:11298-11354. Both operands
are ready exact strings. Widening a narrower needle preserves its code
points. All three stringlib instantiations search the same logical units. -/
def contains (s sub : Seq) : Bool :=
  if kindOf s < kindOf sub then false
  else if s.length < sub.length then false
  else if sub.length = 1 then findChar s sub.head! true != -1
  else stringlibFind s sub 0 != -1
end PyLean.BuiltinCmp
