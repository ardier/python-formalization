import PyLean.DiffCore
import PyLean.Registry
import PyLean.TypeObj.Call
import PyLean.TypeObj.ExcCore
import PyLean.Bltin.Scenario

/-!
`builtin_id_impl`, Python/bltinmodule.c:1424-1435, CPython 3.15.2, over the object model of
`TypeObj` (`World`, `Rt`, `M`).

The body allocates the id int with `PyLong_FromVoidPtr(v)` (:1427), then, unless it is NULL,
runs `PySys_Audit("builtins.id", "O", id)` (:1429), whose failure returns NULL after
`Py_DECREF(id)` (:1430-1431); otherwise it returns that same `id` (:1434).
`PySys_Audit` is the library's `pySysAudit` (`TypeObj/TypeNew.lean:773-783`): it calls every
installed hook in order with `("builtins.id", (id,))`, and the first exception aborts.

`PyLong_FromVoidPtr` (Objects/longobject.c) returns a new `int` holding the address of `v`;
the model's `addrOf` gives that address from the object model: heap objects use their heap
address, singleton immediates and small ints have fixed distinct negative addresses (other
immediates are values whose identity the object model does not track; `HasUniqueAddr` names
the objects whose address is unique). Its NULL outcome (`MemoryError`) is the `allocFail`
branch, which skips the audit and raises `MemoryError`. The actual address is not observable
in Python beyond this function (and the audit event), so the difftest canonicalises it: it is
the real process address in the CPython run and `addrOf` in the Lean run.
-/

namespace PyLean.Bltin.IdImpl

open Lean PyLean PyLean.Diff PyLean.Registry PyLean.TypeObj

/-! ## The model -/

/-- The address of `v` as `PyLong_FromVoidPtr(v)` exposes it. Heap objects use their heap
address (`a ≥ 0`); singleton immediates and small ints have fixed distinct negative
addresses. Other immediates are not assigned a unique identity here (`HasUniqueAddr`). -/
def addrOf : Val → Int
  | .obj a => (a : Int)
  | .none => -1
  | .notImpl => -2
  | .ellipsis => -3
  | .bool _ => -4
  | .int i => -(1000 + i)
  | .str _ => -2000000000
  | .tuple _ => -4000
  | .float bits => -(5000000000 + (bits : Int))

/-- The values whose address is unique among simultaneously existing objects in the object
model: heap objects (by their heap address), the singleton values and small ints `-5..256`. Other immediates (booleans, strings,
tuples, large ints, floats) are values without tracked object identity in this model. -/
def HasUniqueAddr : Val → Prop
  | .obj _ | .none | .notImpl | .ellipsis => True
  | .int i => -5 ≤ i ∧ i ≤ 256
  | _ => False

theorem addrOf_inj_unique {v v' : Val} (hv : HasUniqueAddr v) (hv' : HasUniqueAddr v')
    (h : addrOf v = addrOf v') : v = v' := by
  cases v <;> cases v' <;> simp [HasUniqueAddr, addrOf] at hv hv' h ⊢
  all_goals try omega
  all_goals try exact Int.ofNat.inj h

/-- `builtin_id_impl`, Python/bltinmodule.c:1424-1435. `allocFail` is the NULL outcome of
`PyLong_FromVoidPtr(v)` (:1427, `MemoryError`); otherwise `id` is the new `int` holding
`addrOf v` (:1427), then the audit runs (:1429), and `id` is returned (:1434). -/
def builtinId (rt : Rt) (v : Val) (allocFail : Bool) : M Val := do
  -- :1427  `PyObject *id = PyLong_FromVoidPtr(v);`
  if allocFail then
    -- `if (id == NULL) return NULL;`: allocation failure, no audit is run.
    raiseC B.MemoryError ""
  else
    let id : Val := .int (addrOf v)
    -- :1429  `if (id && PySys_Audit("builtins.id", "O", id) < 0) {`
    -- Every audit hook runs, in order, with `("builtins.id", (id,))`; an exception from one
    -- is the `.err` of `pySysAudit` and aborts the call.
    pySysAudit rt "builtins.id" [id]
    -- :1430-1431  `Py_DECREF(id); return NULL;` -- the exception propagates as `.err`.
    -- :1434  `return id;`
    pure id

/-- **What the docstring promises (:1417-1420), over every runtime, argument and world.**
`id(v)` returns the `int` holding the address `addrOf v` -- the value of
`PyLong_FromVoidPtr(v)` (:1427) -- and returns *that same* `int`; the audit event
`PySys_Audit("builtins.id", "O", id)` (:1429) runs with that `id` as its only argument: every
installed hook runs in order, an exception from one propagates unchanged (`:1429-1432`), and
otherwise the world the hooks leave is the world of the result (:1434). A NULL
`PyLong_FromVoidPtr` (`allocFail`) raises `MemoryError` without running the audit. The
uniqueness promise (:1419) holds for every pair of simultaneously existing objects with
tracked identity (`HasUniqueAddr`): distinct heap objects (distinct heap addresses), the
singletons `None`/`NotImplemented`/`Ellipsis`/`True`/`False`, small ints `-5..256`, and the
empty tuple have distinct `addrOf` values and hence distinct ids. -/
def IdValue : Prop :=
  (∀ (rt : Rt) (v : Val) (w : World),
    builtinId rt v true w = (raiseC B.MemoryError "" : M Val) w) ∧
  (∀ (rt : Rt) (v : Val) (w : World),
    builtinId rt v false w =
      (match pySysAudit rt "builtins.id" [.int (addrOf v)] w with
       | .ok _ w₁ => .ok (.int (addrOf v)) w₁
       | .err e w₁ => .err e w₁)) ∧
  -- The uniqueness: distinct simultaneously existing objects get distinct ids.
  (∀ (rt : Rt) (v v' : Val) (w w₁ w₂ : World),
    HasUniqueAddr v → HasUniqueAddr v' → v ≠ v' →
    pySysAudit rt "builtins.id" [.int (addrOf v)] w = .ok () w₁ →
    pySysAudit rt "builtins.id" [.int (addrOf v')] w = .ok () w₂ →
    builtinId rt v false w = .ok (.int (addrOf v)) w₁ ∧
    builtinId rt v' false w = .ok (.int (addrOf v')) w₂ ∧
    addrOf v ≠ addrOf v')

theorem idValue_proven : IdValue := by
  have key : ∀ (rt : Rt) (v : Val) (w : World),
      builtinId rt v false w =
        (match pySysAudit rt "builtins.id" [.int (addrOf v)] w with
         | .ok _ w₁ => .ok (.int (addrOf v)) w₁
         | .err e w₁ => .err e w₁) := by
    intro rt v w
    have h : builtinId rt v false =
        (pySysAudit rt "builtins.id" [.int (addrOf v)] >>= fun _ => pure (.int (addrOf v))) := rfl
    rw [h]
    cases ha : pySysAudit rt "builtins.id" [.int (addrOf v)] w with
    | ok a w₁ => simp [M.bind_app, ha]
    | err e w₁ => simp [M.bind_app, ha]
  refine ⟨?_, key, ?_⟩
  · intro rt v w
    simp [builtinId, raiseC]
  · intro rt v v' w w₁ w₂ hv hv' hne ha hb
    have hdiff : addrOf v ≠ addrOf v' := by
      intro h; exact hne (addrOf_inj_unique hv hv' h)
    refine ⟨by rw [key, ha], by rw [key, hb], hdiff⟩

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
abbrev scenarioAddr : Val → Int := addrOf

/-- The clinic wrapper of `id` (`id as builtin_id / self: self(...), v: object /`, :1410-1415)
as `checkBuiltinArgs` gives it for an `METH_O` builtin (`Objects/methodobject.c`): the
keyword check first, then the argument count, both before the body (:1422). -/
def idModel (rt : Rt) (args : List Val) (kw : Kw) : M Val := do
  if !kw.isEmpty then typeErr "id() takes no keyword arguments"
  match args with
  | [v] => builtinId rt v false          -- :1424 `builtin_id_impl(module, v)`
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
    let id : Val := .int (addrOf v)
    modW fun w => { w with auditHooks := hooks.map (fun h => .obj h.addr) }
    let rt := hookRt hooks id
    let r ← tryM (some <$> builtinId rt v false) fun e => do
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
    statement := "id(v) returns a new int holding the address addrOf v of v -- the value PyLong_FromVoidPtr(v) gives (its NULL allocation-failure outcome raises MemoryError without running the audit) -- and returns that same int; simultaneously existing objects with tracked identity (heap objects by their heap address, None, NotImplemented, Ellipsis, and small ints -5..256) have distinct addresses and hence distinct ids; before returning it calls PySys_Audit(\"builtins.id\", \"O\", id) with exactly that int as the event's only argument, so every installed hook runs in order and an exception from one propagates unchanged instead of returning an int. id never runs user code on v."
    source := "docstring, Python/bltinmodule.c:1417-1420; body :1424-1435"
    status := .proven, prop := ``IdValue, thm := some ``idValue_proven }
]

end PyLean.Bltin.IdImpl
