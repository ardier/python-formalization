import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.Bltin.Scenario

/-!
`builtin_next`, Python/bltinmodule.c:1761-1793, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body is the argument-count check `_PyArg_CheckPositional("next", nargs, 1, 2)` (:1765),
then `it = args[0]` (:1768) and `PyIter_Check(it)` (:1769, the library's `pyIterCheck`,
Objects/abstract.c:2856), whose failure is the `PyErr_Format` "'%.200s' object is not an
iterator" of :1770-1772 (`%.200s` of `Py_TYPE(it)->tp_name` is `trunc 200 (typeName w it)`).
Then `res = (*Py_TYPE(it)->tp_iternext)(it)` (:1776, the library's `callIterNext`, which
distinguishes the three outcomes the C body tests: a value, `NULL` with no exception set,
`NULL` with an exception set) and the four-way branch of :1777-1792: the value is returned
(:1777-1778); with a default, a pending `StopIteration` (or subclass, `PyErr_ExceptionMatches`,
the library's `excMatches`) is cleared and the default returned, any other exception
propagates (:1779-1786); without a default a pending exception propagates (:1787-1788) and
`NULL` with no exception becomes a fresh `PyErr_SetNone(PyExc_StopIteration)` (:1790-1791).

`builtin_next` is registered `METH_FASTCALL` (its signature :1761 takes no `kwnames`), so the
call machinery rejects any keyword with "next() takes no keyword arguments" before the body;
`nextCall` is that calling convention followed by the body.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.Bltin.Next

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- :1776-1792: the branch on the result of `res = (*Py_TYPE(it)->tp_iternext)(it)`, over the
three outcomes the C body tests -- a value (`res != NULL`, :1777), `NULL` with no exception set
(`PyErr_Occurred()` false), `NULL` with exception `e` set (`PyErr_Occurred()` true). `rest` is
`args` after `it`, so `rest = []` is one argument and `rest = [d]` two. -/
def nextStep (rt : Rt) (f : SlotFn) (it : Val) (rest : List Val) : M Val := fun w =>
  match callIterNext rt f it w with
  | .ok (some res) w₁ => .ok res w₁                                  -- :1777-1778  if (res != NULL) return res;
  | .ok none w₁ =>                                                    -- res == NULL, PyErr_Occurred() false
    match rest with
    | [d] => .ok d w₁                                                 -- :1786  return Py_NewRef(def);  (nargs > 1)
    | _ => .err (.exc B.StopIteration "" none) w₁                     -- :1790-1791  PyErr_SetNone(StopIteration); return NULL;
  | .err e w₁ =>                                                      -- res == NULL, PyErr_Occurred() true
    match rest with
    | [d] =>                                                          -- :1779-1786  (nargs > 1)
      if excMatches w₁ e B.StopIteration then .ok d w₁                -- :1782-1784  matches: PyErr_Clear(), then :1786
      else .err e w₁                                                   -- :1782-1783  no match: return NULL;
    | _ => .err e w₁                                                   -- :1787-1788  (nargs == 1): return NULL;

/-- `builtin_next`, Python/bltinmodule.c:1761-1793, the body for an argument list the calling
convention has already checked: `_PyArg_CheckPositional("next", nargs, 1, 2)` (:1765), then
`it = args[0]` (:1768), `PyIter_Check(it)` (:1769) else the `PyErr_Format` of :1770-1772, and
the `tp_iternext` branch of :1776-1792 (`nextStep`). -/
def builtinNext (rt : Rt) (args : List Val) : M Val := do
  -- :1765-1766  if (!_PyArg_CheckPositional("next", nargs, 1, 2)) return NULL;
  match args with
  | [] => typeErr "next expected at least 1 argument, got 0"
  | it :: rest => do
    if rest.length > 1 then
      typeErr s!"next expected at most 2 arguments, got {args.length}"
    -- :1768-1774  it = args[0]; if (!PyIter_Check(it)) { PyErr_Format(...); return NULL; }
    let w ← getW
    if !pyIterCheck w it then
      typeErr s!"'{trunc 200 (typeName w it)}' object is not an iterator"
    -- :1776  res = (*Py_TYPE(it)->tp_iternext)(it);
    match slotOf w (typeOf w it) .tp_iternext with
    | some f => nextStep rt f it rest
    | none => gap%   -- unreachable: pyIterCheck passed, so tp_iternext is set

/-- `builtin_next`'s calling convention followed by its body: it is `METH_FASTCALL` (the
signature :1761 takes no `kwnames`), so any keyword raises `TypeError` "next() takes no keyword
arguments" (Objects/methodobject.c) before the body runs. -/
def nextCall (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  unless kw.isEmpty do typeErr "next() takes no keyword arguments"
  builtinNext rt args

/-! ## The property -/

/-- What `builtin_next`'s docstring promises -- "Return the next item from the iterator. If
default is given and the iterator is exhausted, it is returned instead of raising
StopIteration." -- over every runtime and every world.

* `next(it)` is exactly the item `tp_iternext(it)` yields; when `tp_iternext` returns `NULL`
  with no exception (the iterator is exhausted), `next(it)` raises `StopIteration`; when it
  raises, the exception propagates unchanged, a `StopIteration` subclass included.
* `next(it, default)` is the item when there is one; on exhaustion (`NULL` with no exception,
  or a `StopIteration` or subclass) it is `default`; any other exception propagates.
* `next(it)` for a non-iterator `it` is the `TypeError` "'T' object is not an iterator" (`T`
  the type's `tp_name` cut to 200 bytes); any keyword is the `TypeError` "next() takes no
  keyword arguments"; `next()` and three or more arguments are the argument-count
  `TypeError`s of `_PyArg_CheckPositional`.

A model that always raised, or that always returned its first argument, or that treated only
the exact `StopIteration` (not a subclass) as exhaustion, would not satisfy this. -/
def NextValue : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ (args : List Val) (kw : Kw), kw ≠ [] →
      nextCall rt args kw w = (typeErr "next() takes no keyword arguments" : M Val) w) ∧
    (nextCall rt [] [] w = (typeErr "next expected at least 1 argument, got 0" : M Val) w) ∧
    (∀ (a b c : Val) (rest : List Val),
      nextCall rt (a :: b :: c :: rest) [] w =
        (typeErr s!"next expected at most 2 arguments, got {(a :: b :: c :: rest).length}"
          : M Val) w) ∧
    (∀ (it : Val) (rest : List Val), rest.length ≤ 1 → pyIterCheck w it = false →
      nextCall rt (it :: rest) [] w =
        (typeErr s!"'{trunc 200 (typeName w it)}' object is not an iterator" : M Val) w) ∧
    (∀ (it : Val), pyIterCheck w it = true →
      ∀ (f : SlotFn), slotOf w (typeOf w it) .tp_iternext = some f →
        (nextCall rt [it] [] w =
          (match callIterNext rt f it w with
           | .ok (some v) w₁ => .ok v w₁
           | .ok none w₁ => .err (.exc B.StopIteration "" none) w₁
           | .err e w₁ => .err e w₁)) ∧
        (∀ (d : Val),
          nextCall rt [it, d] [] w =
            (match callIterNext rt f it w with
             | .ok (some v) w₁ => .ok v w₁
             | .ok none w₁ => .ok d w₁
             | .err e w₁ => if excMatches w₁ e B.StopIteration then .ok d w₁ else .err e w₁)))

theorem nextValue_proven : NextValue := by
  intro rt w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- a keyword is refused before the body
    intro args kw hkw
    have hk : kw.isEmpty = false := by
      cases kw with
      | nil => exact (hkw rfl).elim
      | cons _ _ => rfl
    simp [nextCall, hk, typeErr, raiseC]
  · -- next() with no argument
    simp [nextCall, builtinNext, typeErr, raiseC]
  · -- three or more arguments
    intro a b c rest
    simp [nextCall, builtinNext, typeErr, raiseC]
  · -- a non-iterator, with one or two arguments
    intro it rest hlen hpi
    have hrest : rest = [] ∨ ∃ d, rest = [d] := by
      have : rest.length ≤ 1 := hlen
      match rest with
      | [] => exact Or.inl rfl
      | [_] => exact Or.inr ⟨_, rfl⟩
      | _ :: _ :: _ => simp at this
    cases hrest with
    | inl h => subst h; simp [nextCall, builtinNext, hpi, typeErr, raiseC]
    | inr h =>
      obtain ⟨d, hd⟩ := h
      subst hd
      simp [nextCall, builtinNext, hpi, typeErr, raiseC]
  · -- an iterator: the tp_iternext branch
    intro it hp f hs
    constructor
    · -- next(it)
      have h1 : nextCall rt [it] [] w = nextStep rt f it [] w := by
        simp [nextCall, builtinNext, hp, hs]
      rw [h1]
      simp [nextStep]
    · -- next(it, default)
      intro d
      have h1 : nextCall rt [it, d] [] w = nextStep rt f it [d] w := by
        simp [nextCall, builtinNext, hp, hs]
      rw [h1]
      simp [nextStep]

/-! ## Registry -/

def entries : List Entry := [
  { id := "bltin-next-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_next"]
    statement := "next(it) is exactly the item tp_iternext(it) yields; when tp_iternext returns NULL with no exception (exhausted) next(it) raises StopIteration, and when it raises the exception propagates unchanged (a StopIteration subclass included); next(it, default) is the item when there is one and default on exhaustion (NULL with no exception, or StopIteration or subclass), propagating any other exception; a non-iterator raises TypeError \"'T' object is not an iterator\" (T the tp_name cut to 200 bytes); any keyword raises TypeError \"next() takes no keyword arguments\"; next() and three or more arguments are the _PyArg_CheckPositional TypeErrors."
    source := "Doc/library/functions.rst (next); docstring 'Return the next item from the iterator. If default is given and the iterator is exhausted, it is returned instead of raising StopIteration.'"
    status := .proven, prop := ``NextValue, thm := some ``nextValue_proven }
]

/-! ## Difftest -/

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_next", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `next(...)` run `nextCall`; the classes,
instances and every other statement run as `TypeObj.runScenario` runs them. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_next" => some (Scenario.runJson (fun n =>
      if n == "next" then some nextCall else none) j)
  | _ => none

end PyLean.Bltin.Next
