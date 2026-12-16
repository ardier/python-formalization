import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.Bltin.Scenario

/-!
`builtin_format_impl`, Python/bltinmodule.c:773-777, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body is the single call `return PyObject_Format(value, format_spec);` (:776), and
`PyObject_Format` (Objects/abstract.c:853-916) is modelled by `pyFormat` (TypeObj/Call.lean):
an empty spec of an exact `str` is the object itself, of an exact `int` its `str`; otherwise
`type(value).__format__` is looked up as the special method and called with the spec, so a
user `__format__` runs through `rt` and may raise, return anything, or change the world; a
missing `__format__` is a `TypeError`, and a result that is not a `str` is a `TypeError`.
Every one of those outcomes is part of the body and propagates as C propagates it.

The clinic input of :755-770 (`value: object`, `format_spec: unicode(c_default="NULL") = ''`,
both marked positional-only by `/`) generates the wrapper that runs before the body: it takes
no keyword arguments and 1 or 2 positional arguments, and its second argument must pass
`PyUnicode_Check`. `formatModel` is that wrapper followed by the body.
-/

namespace PyLean.Bltin.FormatImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-- `builtin_format_impl`, Python/bltinmodule.c:773-777: `return PyObject_Format(value,
format_spec);` (:776). `format_spec` is C's `NULL` exactly when `formatSpec` is `none`
(`c_default="NULL"`, :759). `PyObject_Format` (Objects/abstract.c:853-916) is `pyFormat`
(TypeObj/Call.lean), which the interpreter uses for the same builtin. -/
def builtinFormat (rt : Rt) (value : Val) (formatSpec : Option Val) : M Val :=
  pyFormat rt value formatSpec                     -- Python/bltinmodule.c:776

/-- `builtin_format`, the clinic wrapper of Python/bltinmodule.c:755-770, then the body. The
input marks both parameters positional-only (`/`, :760), so the generated
`builtin_format(module, args, nargs, kwnames)` is METH_FASTCALL: `_PyArg_NoKwnames` rejects
any keyword with `TypeError` "format() takes no keyword arguments"
(Objects/methodobject.c). `_PyArg_CheckPositional("format", nargs, 1, 2)`
(Python/getargs.c) gives "format expected at least 1 argument, got 0" for none and
"format expected at most 2 arguments, got N" above two. `args[1]` is then checked with
`PyUnicode_Check`; a non-str is `_PyArg_BadArgument("format", "argument 2", "str", args[1])`,
`TypeError` "format() argument 2 must be str, not T" with `tp_name` cut at 50 bytes
(`excArgName`, Python/getargs.c). The first argument is `value`, the optional second is
`format_spec` (`NULL` when absent), and the body runs at :776. -/
def formatModel (rt : Rt) (args : List Val) (kw : Kw) : M Val :=
  if kw.isEmpty then
    match args with
    | [] => typeErr "format expected at least 1 argument, got 0"
    | [o] => builtinFormat rt o none                                        -- :776, spec NULL
    | [o, s] => do
      -- `PyUnicode_Check(args[1])`, `_PyArg_BadArgument("format", "argument 2", "str", ..)`
      -- of the wrapper generated from the clinic input at :755-760.
      let w ← getW
      if (strOf w s).isNone then
        typeErr s!"format() argument 2 must be str, not {excArgName w s}"
      builtinFormat rt o (some s)                                           -- :776
    | l => typeErr s!"format expected at most 2 arguments, got {l.length}"
  else
    typeErr "format() takes no keyword arguments"

/-- What the docstring (:762-769) promises, over every runtime, every argument list, every
keyword list and every world: `format(value, format_spec)` is
`type(value).__format__(value, format_spec)` (the body's single `PyObject_Format`, whose model
is `pyFormat`), including the empty-spec shortcuts for an exact `str` and an exact `int`, the
propagation of an exception from a user `__format__`, and the `TypeError` for a result that is
not a `str`; and the clinic wrapper accepts exactly one or two positional-only arguments whose
spec is a `str`, with CPython's `TypeError` messages otherwise. Since `formatModel` is
determined for every input by these equalities, the statement pins the behaviour: it is not
satisfied by a constant error, nor by an arbitrary result. -/
def FormatValue : Prop :=
  ∀ (rt : Rt) (args : List Val) (kw : Kw) (w : World),
    (kw.isEmpty = false →
      formatModel rt args kw w =
        (typeErr "format() takes no keyword arguments" : M Val) w) ∧
    (kw.isEmpty = true →
      (formatModel rt [] kw w =
        (typeErr "format expected at least 1 argument, got 0" : M Val) w) ∧
      (∀ o, formatModel rt [o] kw w = pyFormat rt o none w) ∧
      (∀ o s str, strOf w s = some str →
        formatModel rt [o, s] kw w = pyFormat rt o (some s) w) ∧
      (∀ o s, strOf w s = none →
        formatModel rt [o, s] kw w =
          (typeErr s!"format() argument 2 must be str, not {excArgName w s}" : M Val) w) ∧
      (∀ (o s x : Val) (xs : List Val),
        formatModel rt (o :: s :: x :: xs) kw w =
          (typeErr s!"format expected at most 2 arguments, got {(o :: s :: x :: xs).length}"
            : M Val) w))

theorem formatValue_proven : FormatValue := by
  intro rt args kw w
  refine ⟨?_, ?_⟩
  · intro hkw
    simp [formatModel, hkw, typeErr, raiseC]
  · intro hkw
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [formatModel, hkw, typeErr, raiseC]
    · intro o
      simp [formatModel, hkw, builtinFormat]
    · intro o s str hs
      simp [formatModel, hkw, builtinFormat, hs]
    · intro o s hs
      simp [formatModel, hkw, hs, typeErr, raiseC]
    · intro o s x xs
      simp [formatModel, hkw, typeErr, raiseC]

def entries : List Entry := [
  { id := "bltin-format-impl-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_format_impl"]
    statement := "format(value, format_spec) is type(value).__format__(value, format_spec) for 1 or 2 positional-only arguments and no keyword: the empty-spec uses of an exact str (the object) and an exact int (its str), a user __format__ call whose exception propagates and whose non-str result raises TypeError, and the TypeError of a type without __format__ all come from PyObject_Format; zero, three-plus or keyword arguments and a non-str format_spec raise TypeError with CPython's messages."
    source := "docstring, Python/bltinmodule.c:762-769"
    status := .proven, prop := ``FormatValue, thm := some ``formatValue_proven }
]

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_format_impl", "codes": .., "main": ..}`: a
`typeobj` scenario whose top-level probes of `format(...)` run `formatModel`; the rest runs as
`TypeObj.runScenario` runs it. -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_format_impl" => some (Scenario.runJson (fun n =>
      if n == "format" then some formatModel else none) j)
  | _ => none

end PyLean.Bltin.FormatImpl
