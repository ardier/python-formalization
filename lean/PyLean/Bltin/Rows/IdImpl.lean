import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.Bltin.Scenario

/-!
`builtin_id_impl`, Python/bltinmodule.c:1424-1435, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body allocates the id int with `PyLong_FromVoidPtr(v)` (:1427), then, unless it is NULL,
runs `PySys_Audit("builtins.id", "O", id)` (:1429), whose failure returns NULL after
`Py_DECREF(id)` (:1430-1431); otherwise it returns that same `id` (:1434).
`PySys_Audit` is the library's `pySysAudit` (`TypeObj/TypeNew.lean:773-783`): it calls every
installed hook in order with `("builtins.id", (id,))`, and the first exception aborts.

`PyLong_FromVoidPtr` (Objects/longobject.c) is not modelled (`callees.md`): its outcome is
the model's `addr` parameter, the address of `v` as an unsigned machine word, and `id` is the
new `int` holding it. The value of `addr` is not observable in Python at all beyond this
function (and the audit event), so the difftest canonicalises it: it is the actual address in
the CPython run and the model's own address in the Lean run. Allocation failure (a NULL
`PyLong_FromVoidPtr`, i.e. `MemoryError`) is not modelled, as `callees.md` allows.
-/

namespace PyLean.Bltin.IdImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- `PyLong_FromVoidPtr(v)`, Objects/longobject.c: a new `int` holding the address of `v`, or
NULL with `MemoryError`. It is not modelled (`callees.md`): `addr` is its *outcome*, the
address of `v` as an unsigned machine word, and the result is the new `int` that holds it.
Nothing in Python can observe the address except through this result and the audit event, so
the difftest supplies its own `addr` and canonicalises it. -/
def pyLongFromVoidPtr (_v : Val) (addr : Int) : Val := .int addr

/-- `builtin_id_impl`, Python/bltinmodule.c:1424-1435. `addr` is the outcome of
`PyLong_FromVoidPtr(v)`: the address of `v` as an unsigned machine word, and `id` is the new
`int` that holds it (`PyLong_FromVoidPtr` is not modelled; see the module comment). Thus the
returned object is an `int` equal to the address of any object `v`, and two objects at
different addresses get different ids, as the docstring promises (:1417-1420). Since the value
is the address, an exception can only come from the audit call. -/
def builtinId (rt : Rt) (v : Val) (addr : Int) : M Val := do
  -- :1427  `PyObject *id = PyLong_FromVoidPtr(v);`
  -- `PyLong_FromVoidPtr` is not modelled: `addr` is its outcome and `.int addr` is the new
  -- `int` (a NULL, i.e. MemoryError, outcome is not modelled; see the module comment).
  let id := pyLongFromVoidPtr v addr
  -- :1429  `if (id && PySys_Audit("builtins.id", "O", id) < 0) {`
  -- Every audit hook runs, in order, with `("builtins.id", (id,))`; an exception from one is
  -- the `.err` of `pySysAudit` and aborts the call.
  pySysAudit rt "builtins.id" [id]
  -- :1430-1431  `Py_DECREF(id); return NULL;` -- the exception propagates as `.err`.
  -- :1434  `return id;`
  pure id

/-- **What the docstring promises (:1417-1420), over every runtime, argument, address and
world.** `id(v)` returns the `int` holding the address `addr` of `v` -- the value of
`PyLong_FromVoidPtr(v)` (:1427) -- and returns *that same* `int`: it is never the address of
anything else, and it is the value the audit event carries. Before returning it,
`PySys_Audit("builtins.id", "O", id)` (:1429) is called with `id` as the only argument of the
event: every installed hook runs, in order; if one raises, the exception propagates unchanged
(`:1429-1432`, `.err`) and `id` returns nothing; otherwise the world the hooks leave is the
world of the result (:1434). `v` itself is never touched: `id` runs no user code and reads no
attribute, so the result is the same for every `v` with the same address. Two objects at
different addresses get different ints, and CPython's allocator gives simultaneously existing
objects distinct addresses, so their ids differ -- the docstring's uniqueness. -/
def IdValue : Prop :=
  (∀ (rt : Rt) (v : Val) (addr : Int) (w : World),
    builtinId rt v addr w =
      (match pySysAudit rt "builtins.id" [.int addr] w with
       | .ok _ w₁ => .ok (.int addr) w₁
       | .err e w₁ => .err e w₁)) ∧
  -- The uniqueness: different addresses, both returning, give different ids.
  (∀ (rt : Rt) (v : Val) (addr : Int) (v' : Val) (addr' : Int) (w w₁ w₂ : World),
    addr ≠ addr' →
    pySysAudit rt "builtins.id" [.int addr] w = .ok () w₁ →
    pySysAudit rt "builtins.id" [.int addr'] w = .ok () w₂ →
    builtinId rt v addr w = .ok (.int addr) w₁ ∧
    builtinId rt v' addr' w = .ok (.int addr') w₂)

theorem idValue_proven : IdValue := by
  have key : ∀ (rt : Rt) (v : Val) (addr : Int) (w : World),
      builtinId rt v addr w =
        (match pySysAudit rt "builtins.id" [.int addr] w with
         | .ok _ w₁ => .ok (.int addr) w₁
         | .err e w₁ => .err e w₁) := by
    intro rt v addr w
    have h : builtinId rt v addr =
        (pySysAudit rt "builtins.id" [.int addr] >>= fun _ => pure (.int addr)) := rfl
    rw [h]
    cases ha : pySysAudit rt "builtins.id" [.int addr] w with
    | ok a w₁ => simp [M.bind_app, ha]
    | err e w₁ => simp [M.bind_app, ha]
  refine ⟨key, ?_⟩
  intro rt v addr v' addr' w w₁ w₂ _ ha hb
  exact ⟨by rw [key, ha], by rw [key, hb]⟩

/-! ## Difftest

Two case shapes, both `{"mod": "bltin", "fn": "builtin_id_impl"}`:

* A `typeobj` scenario (`"codes"`, `"main"`, as `TypeObj.Diff` parses it): every top-level
  probe of `id(...)` runs `idModel` below, i.e. the clinic argument check and the body; the
  rest of the scenario runs as `TypeObj.runScenario` runs it. The model needs an address for
  its argument, which no `Val` carries for the immediates: the scenario supplies
  `scenarioAddr`. Both sides canonicalise the address of an `id` probe to `<id>` (it is a real
  process address in the CPython run), so the trace compares everything else exactly.
* An audit case (`"arg"`, `"hooks"`): one call of the model in a world whose audit hooks are
  the listed ones, each of which logs the event it was handed and then returns or raises.
  This is the `PySys_Audit` branch of `:1429`: hooks that observe leave the id int to be
  returned, the first hook that raises aborts the call with its exception.
-/

/-- The address the difftest gives the model for `v`, when `v` is a scenario argument.
`PyLong_FromVoidPtr` is not modelled (`callees.md`): a heap object gets its heap index, and an
immediate -- which the model has no address for -- gets a fixed nonnegative one. The value is
unobservable (the trace canonicalises it, as it does the CPython address), and the hook cases
observe only that the audited int is the one the model returns. -/
def scenarioAddr : Val → Int
  | .obj a => (a : Int) + 1024
  | _ => 0

/-- The clinic wrapper of `id` (`id as builtin_id / self: self(...), v: object /`, :1410-1415)
as `checkBuiltinArgs` gives it for an `METH_O` builtin (`Objects/methodobject.c`): the
keyword check first, then the argument count, both before the body (:1422). -/
def idModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "id() takes no keyword arguments"
  match args with
  | [v] => builtinId rt v (scenarioAddr v)          -- :1424 `builtin_id_impl(module, v)`
  | _ => typeErr s!"id() takes exactly one argument ({args.length} given)"

/-- The tags of the top-level probes that call `id`, whose results the trace canonicalises. -/
def idProbeTags : List Stmt → List String
  | [] => []
  | .probe tag (.call (.name n) _ _) :: rest =>
    (if n == "id" then [tag] else []) ++ idProbeTags rest
  | _ :: rest => idProbeTags rest

/-- Canonicalise an `id` probe's result. The model returns an `int` holding an address; the
CPython run returns the real address. Both are the address of the same argument, so neither is
comparable, and the trace writes `<id>` instead. An exception line (`!...`) is kept as it is:
the failure paths are comparable. -/
def normaliseIdLine (tags : List String) (line : String) : String :=
  match tags.find? (fun t => line.startsWith (t ++ "=")) with
  | none => line
  | some t =>
    let v := (line.drop (t.length + 1)).toString
    if (String.toInt? v).isSome then t ++ "=<id>" else line

/-- A scenario case through `Scenario.runJson`, with the `id` probe results canonicalised. -/
def runScenarioCase (j : Json) : Except String Json := do
  let out ← Scenario.runJson (fun n => if n == "id" then some idModel else none) j
  let main ← (← (← field j "main").getArr?).toList.mapM parseStmt
  let tags := idProbeTags main
  let lines ← (← (← field out "ok").getArr?).toList.mapM (·.getStr?)
  return Json.mkObj [("ok", toJson (lines.map (normaliseIdLine tags)))]

/-- One audit hook: it logs what `PySys_Audit` hands it, then either returns `None` or raises
the given class with the given message, which aborts the audited call. -/
structure HookSpec where
  /-- `some (class, message)`: raise it after logging; `none`: return `None`. -/
  exc : Option (Addr × String) := none

/-- The exception classes an audit case may raise, by `tp_name`. -/
def excClass : String → Option Addr
  | "BaseException" => some B.BaseException
  | "Exception" => some B.Exception
  | "TypeError" => some B.TypeError
  | "ValueError" => some B.ValueError
  | "RuntimeError" => some B.RuntimeError
  | "KeyError" => some B.KeyError
  | "LookupError" => some B.LookupError
  | "IndexError" => some B.IndexError
  | "AttributeError" => some B.AttributeError
  | "OverflowError" => some B.OverflowError
  | "ZeroDivisionError" => some B.ZeroDivisionError
  | "MemoryError" => some B.MemoryError
  | _ => none

/-- A hook installed in the world: index (for the log), heap address, and behaviour. -/
structure Hook where
  idx : Nat
  addr : Addr
  spec : HookSpec

/-- The `arg` field of an audit case: the object `id` is called on. -/
inductive ArgSpec where
  | none_ | bool (b : Bool) | int (i : Int) | str (s : String)
  /-- A fresh plain object of the builtin `object` type, as `object()` makes. -/
  | obj

def mkArg : ArgSpec → M Val
  | .none_ => pure .none
  | .bool b => pure (.bool b)
  | .int i => pure (.int i)
  | .str s => pure (.str s)
  | .obj => alloc B.object .plain

def getArgSpec (j : Json) : Except String ArgSpec := do
  match ← getStr j "kind" with
  | "none" => pure .none_
  | "bool" => pure (.bool (← getBool j "v"))
  | "int" => pure (.int (← getInt j "v"))
  | "str" => pure (.str (← getStr j "s"))
  | "obj" => pure .obj
  | k => throw s!"bad arg kind {k}"

def getHookSpec (j : Json) : Except String HookSpec := do
  match ← getStr j "act" with
  | "observe" => pure {}
  | "raise" =>
    let name ← getStr j "exc"
    let cls ← match excClass name with
      | some c => pure c
      | none => throw s!"bad exception {name}"
    pure { exc := some (cls, ← getStr j "msg") }
  | a => throw s!"bad hook act {a}"

/-- Allocate the hook objects, in order, and record their heap addresses. -/
def mkHooks : Nat → List HookSpec → M (List Hook)
  | _, [] => pure []
  | i, s :: rest => do
    let a ← allocCell (.val { cls := B.object, body := .plain })
    let more ← mkHooks (i + 1) rest
    pure ({ idx := i, addr := a, spec := s } :: more)

/-- What one hook observes of `PySys_Audit`'s call `(event, args)`: the event name, the
argument tuple's type and length, the type of its single item, and whether that item is the
same `id` int the model returns. Then the hook returns or raises. -/
def hookCall (h : Hook) (id : Val) (w : World) (args : List Val) : M Val := do
  let line := match args with
    | [ev, .tuple xs] =>
      let evs := (strOf w ev).getD "<non-str>"
      let item := match xs with
        | [x] => typeName w x
        | _ => "<none>"
      let eq := match xs with
        | [x] => x.is id
        | _ => false
      s!"hook{h.idx}:event={evs}:n={xs.length}:tup={typeName w (.tuple xs)}:item={item}:eq={if eq then "True" else "False"}"
    | _ => s!"hook{h.idx}:badargs"
  logEvent line
  match h.spec.exc with
  | some (cls, msg) => raise (.exc cls msg none)
  | none => pure .none

/-- `Rt` for an audit case: the hook objects are handled by `hookCall`; every other call (the
body makes none) is the `Inhabited` failure. -/
def hookRt (hooks : List Hook) (id : Val) : Rt :=
  let base : Rt := default
  { base with
    call := fun f args _kw => do
      match f with
      | .obj a =>
        match hooks.find? (fun h => h.addr == a) with
        | some h => hookCall h id (← getW) args
        | none => raise .fuel
      | _ => raise .fuel }

/-- One audit case: build the argument, install the listed hooks in the initial world, call
the model, and log the hooks' observations followed by `ret=<id>` or the propagated exception
(formatted as `errText` formats it, `!Class: message`). -/
def runHookCase (j : Json) : Except String Json := do
  let arg ← getArgSpec (← field j "arg")
  let specs ← (← (← field j "hooks").getArr?).toList.mapM getHookSpec
  let go : M Unit := do
    let v ← mkArg arg
    let hooks ← mkHooks 0 specs
    let id : Val := .int (scenarioAddr v)
    modW fun w => { w with auditHooks := hooks.map (fun h => .obj h.addr) }
    let rt := hookRt hooks id
    let r ← tryM (some <$> builtinId rt v (scenarioAddr v)) fun e => do
      let s ← errText rt e
      logEvent ("ret=" ++ s)
      pure none
    match r with
    | some (.int _) => logEvent "ret=<id>"
    | some x => do
      let w ← getW
      logEvent s!"ret={canon w 12 x}"
    | none => pure ()
  -- The argument, the hooks and the model's outcome are all that the case compares.
  match go (initialState).1 with
  | .ok _ w => pure (Json.mkObj [("ok", toJson w.trace.reverse)])
  | .err e w =>
    let tail := match e with
      | .fuel => "MODEL-FUEL"
      | .gap site => s!"MODEL-GAP@{site}"
      | .exc c m _ => s!"!{tpName w c}: {m}"
    pure (Json.mkObj [("ok", toJson ((tail :: w.trace).reverse))])

/-- Difftest cases `{"mod": "bltin", "fn": "builtin_id_impl", ...}`; a case with `"main"` is a
`typeobj` scenario, otherwise it is an audit case (`"arg"`, `"hooks"`). -/
def handler : Handler := fun fn j =>
  match fn with
  | "builtin_id_impl" =>
    some (match j.getObjVal? "main" with
      | .ok _ => runScenarioCase j
      | .error _ => runHookCase j)
  | _ => none

def entries : List Entry := [
  { id := "bltin-id-impl-value", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin_id_impl"]
    statement := "id(v) returns a new int holding the address of v -- the value PyLong_FromVoidPtr(v) gives, which is the address of the object and is unique among simultaneously existing objects -- and returns that same int; before returning it calls PySys_Audit(\"builtins.id\", \"O\", id) with exactly that int as the event's only argument, so every installed hook runs in order and an exception from one propagates unchanged instead of returning an int. id never runs user code on v."
    source := "docstring, Python/bltinmodule.c:1417-1420"
    status := .proven, prop := ``IdValue, thm := some ``idValue_proven }
]

end PyLean.Bltin.IdImpl
