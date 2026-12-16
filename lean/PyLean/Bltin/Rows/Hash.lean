import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.Protocol
import PyLean.Bltin.Scenario

/-!
`builtin_hash`, Python/bltinmodule.c:1864-1873, CPython 3.15.2, over the object model of
`TypeObj`. The whole body is one call into `PyObject_Hash` (`Objects/object.c:1159`, modelled by
`pyHash`: the `tp_hash` slot of the argument, `hashNotImplemented` when there is none, the
`slot_tp_hash` dispatcher for a class with `__hash__`), and the result as a new `int`.
-/

namespace PyLean.Bltin.Hash

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_hash`, Python/bltinmodule.c:1864-1873. The clinic directive
`hash as builtin_hash / obj: object /` (:1849-1861) makes it a `METH_O` builtin, whose wrapper
(`Objects/methodobject.c`, `cfunction_call`) refuses keywords and any argument count but one
before the body runs. -/
def builtinHash (rt : Rt) (args : List Val) (kw : Kw) : M Val :=
  -- `METH_O`: "%.200s() takes no keyword arguments", then "takes exactly one argument".
  if !kw.isEmpty then typeErr "hash() takes no keyword arguments"
  else match args with
    | [obj] => do
      let x ← pyHash rt obj                             -- :1869  x = PyObject_Hash(obj);
      -- :1870-1871  `if (x == -1) return NULL;` is the failure `PyObject_Hash` already
      -- raised, which `M` carries as `.err`: no hash is -1 (each producer maps it to -2).
      pure (.int x)                                     -- :1872  PyLong_FromSsize_t(x):
                                                        -- fails only for lack of memory (not
                                                        -- modelled); `.int x` is the new int.
    | _ => typeErr s!"hash() takes exactly one argument ({args.length} given)"

/-- The docstring's promise (:1855-1860) over every world, `rt` and argument: a hash is an
`int`, equal to the integer `PyObject_Hash` returned, and `PyObject_Hash`'s failure (an
unhashable type, an exception from `__hash__`, a `__hash__` that returned a non-`int`) comes out
unchanged; a type with no hash slot or `__hash__ = None` raises `TypeError` naming the type; an
`int` or `bool` gives `long_hash`'s value; and the wrapper's keyword and argument-count errors
are the ones CPython raises. -/
def HashValue : Prop :=
  ∀ (rt : Rt) (w : World),
    (∀ (args : List Val) (kw : Kw), kw.isEmpty = false →
      builtinHash rt args kw w =
        (typeErr "hash() takes no keyword arguments" : M Val) w) ∧
    (∀ (args : List Val), args.length ≠ 1 →
      builtinHash rt args [] w =
        (typeErr s!"hash() takes exactly one argument ({args.length} given)" : M Val) w) ∧
    (∀ (o : Val),
      builtinHash rt [o] [] w =
        (match pyHash rt o w with
         | .ok x w' => .ok (.int x) w'
         | .err e w' => .err e w')) ∧
    (∀ (o : Val), slotOf w (typeOf w o) .tp_hash = none →
      builtinHash rt [o] [] w =
        (typeErr s!"unhashable type: '{trunc 200 (typeName w o)}'" : M Val) w) ∧
    (∀ (o : Val), slotOf w (typeOf w o) .tp_hash = some .hashNotImpl →
      builtinHash rt [o] [] w =
        (typeErr s!"unhashable type: '{trunc 200 (typeName w o)}'" : M Val) w) ∧
    (∀ (o : Val) (i : Int), slotOf w (typeOf w o) .tp_hash = some (.c .int) →
      intOf w o = some i → builtinHash rt [o] [] w = .ok (.int (longHash i)) w) ∧
    (∀ (o : Val) (i : Int), slotOf w (typeOf w o) .tp_hash = some (.c .bool) →
      intOf w o = some i → builtinHash rt [o] [] w = .ok (.int (longHash i)) w)

theorem hashValue_proven : HashValue := by
  intro rt w
  have core : ∀ o : Val,
      builtinHash rt [o] [] w =
        (match pyHash rt o w with
         | .ok x w' => .ok (.int x) w'
         | .err e w' => .err e w') := by
    intro o
    simp [builtinHash, M.bind_app]
    cases h : pyHash rt o w <;> rfl
  refine ⟨?_, ?_, core, ?_, ?_, ?_, ?_⟩
  · intro args kw hkw
    simp [builtinHash, hkw, typeErr, raiseC]
  · intro args hlen
    cases args with
    | nil => simp [builtinHash, typeErr, raiseC]
    | cons a t =>
      cases t with
      | nil => exact absurd rfl hlen
      | cons b t => simp [builtinHash, typeErr, raiseC]
  · intro o hs
    rw [core o]
    simp [pyHash, hs, hashNotImplemented, typeErr, raiseC]
  · intro o hs
    rw [core o]
    simp [pyHash, hs, callHash, hashNotImplemented, typeErr, raiseC]
  · intro o i hs hi
    rw [core o]
    simp [pyHash, hs, callHash, hi]
  · intro o i hs hi
    rw [core o]
    simp [pyHash, hs, callHash, hi]

def entries : List Entry := [
  { id := "bltin-hash-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_hash"]
    statement := "hash(obj) is exactly the integer PyObject_Hash returns for obj, or the same exception PyObject_Hash raised (an unhashable type, __hash__ raising, or __hash__ returning a non-int); a type with no hash or __hash__ = None raises TypeError naming the type; an int or bool gives long_hash's value; and the METH_O wrapper's keyword and argument-count errors match."
    source := "docstring, Python/bltinmodule.c:1855-1860"
    status := .proven, prop := ``HashValue, thm := some ``hashValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_hash", ...}`: a `typeobj` scenario whose
top-level probes of `hash(...)` run `builtinHash`; everything else runs as `TypeObj` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_hash" => some (Scenario.runJson (fun n =>
      if n == "hash" then some builtinHash else none) j)
  | _ => none

end PyLean.Bltin.Hash
