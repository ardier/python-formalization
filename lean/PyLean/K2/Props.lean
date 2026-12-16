import PyLean.K2.Model

/-! The ordered prefix from the store body to the first native read.
The launcher supplies the stock GIL execution model, a valid compiled frame
and decoded instruction, no native interposition and a trusted C reader.
No precondition on the release count, on pending work (including a GIL
drop request), on the rest of the stack, or on unrelated slots. -/
namespace PyLean.K2
open Bytecode

/-- Conditions at the store body. The i wrapper and its cleanup have
already returned. Successful offset boxing and enough C stack are explicit
resource premises. No inference from a missing j event. -/
structure Direct (r : Runtime) (e : Env) (regs : Regs) (old : Val) : Prop where
  store : e.opcode = .STORE_FAST
  valid : regs.frame.fast[e.oparg]? = some old
  kind : old = .null ∨ (∃ z, old = .int z) ∨ r.release.other ≠ some 0
  allocator : r.stockAllocator = true
  tracer : r.refTracer = false
  wrapper : (r.site (regs.next + 1)).outer = .INSTRUMENTED_INSTRUCTION
  top : ∃ rest, tools (r.site (regs.next + 1)).mask = r.reader :: rest
  first : r.callback r.reader = .reader
  enabled : r.tracing = false
  box : r.boxOK = true
  room : regs.rt.cRecursionReached = false

/-- Independent specification of the release events for a safe old local. -/
def released (old : Val) (other : Option Nat) : List Event :=
  match old, other with
  | .null, _ | _, none => []
  | _, some 0 => [.decrement 0, .freeInt]
  | _, some (n+1) => [.decrement (n+1)]

/-- Assert the *whole* state at R. The PC is in code units. INSTRUCTION
receives a byte offset. The wrapper has advanced next but has not yet
restored it to j to dispatch the underlying instruction. -/
def atRead (regs : Regs) (slot : Nat) (v : Val) (rest : List Val) : St :=
  { regs := { regs with next := regs.next + 2, frame :=
      { regs.frame with instrPtr := regs.next + 1,
                        fast := regs.frame.fast.setIfInBounds slot v } }
    stack := rest }

def path (reader i slot : Nat) (old : Val) (other : Option Nat) : List Event :=
  [.publish slot] ++ released old other ++
    [.dispatch (i+1), .box (2*(i+1)), .vector reader, .load slot]

/-- L1'. The first call is to the reader, no Python is entered, and the
value read is the argument on the stack, for *every* incoming value.
Lower tools in the j mask (even Python ones) only run after R.
Use .ref a for opaque object identity even if the object is an int. Equality
of the fork's unboxed numeric immediates alone asserts only value equality. -/
def L1 : Prop :=
  ∀ r e regs old, Direct r e regs old → ∀ v rest,
    run r e ⟨regs, v :: rest⟩ =
      ⟨atRead regs e.oparg v rest, path r.reader regs.next e.oparg old r.release.other, .read v⟩

private theorem close_leaf {r e regs old} (h : Direct r e regs old)
    (s : St) (es : List Event) (k : List Event → Run) :
    close r old s es k = k (es ++ released old r.release.other) := by
  rcases h.kind with rfl | ⟨z, rfl⟩ | shared
  · simp [close, released]
  · cases hc : r.release.other with
    | none => simp [close, released, hc]
    | some n =>
      cases n <;> simp [close, released, hc, h.tracer, h.allocator]
  · cases hc : r.release.other with
    | none => cases old <;> simp [close, released, hc]
    | some n =>
      cases n with
      | zero => exact absurd hc shared
      | succ n => cases old <;> simp [close, released, hc]

/-- The planned K2 layout satisfies `top`: reader 5 leads the j mask even
with a Python tool 3 enabled there. -/
example : tools 40 = [5, 3] := by decide

private theorem store_move (e : Env) (regs : Regs) (v : Val) (rest : List Val) :
    execOp e .STORE_FAST (beginInstr .STORE_FAST ⟨regs, v :: rest⟩) =
      .ok () (withLocal (beginInstr .STORE_FAST ⟨regs, rest⟩) e.oparg v) :=
  storeFast_ok e _ v rest

theorem l1_proven : L1 := by
  intro r e regs old h v rest
  obtain ⟨later, top⟩ := h.top
  have bounds : e.oparg < regs.frame.fast.size :=
    (Array.getElem?_eq_some_iff.mp h.valid).choose
  simp only [run, h.store, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    h.valid, store_move, close_leaf h]
  have pc : Uop.instrSize .STORE_FAST = 1 := by decide
  have next : Uop.instrSize .INSTRUMENTED_INSTRUCTION = 1 := by decide
  simp [dispatch, beginInstr, withLocal, pc, next, h.wrapper, h.enabled, h.tracer,
    h.allocator, h.box, top, callTools, h.first, h.room,
    bounds, atRead, path]

private theorem quiet_path (reader i slot : Nat) (old : Val) (other : Option Nat) :
    Event.detach ∉ path reader i slot old other ∧
    ∀ site, Event.python site ∉ path reader i slot old other := by
  unfold path released
  split <;> simp

private theorem owns {who : Nat} {es : List Event} {ts : List Nat}
    (sched : Schedule who es ts) (held : Event.detach ∉ es) :
    ts = List.replicate es.length who := by
  induction sched with
  | done => rfl
  | next _ ih =>
    simp only [List.mem_cons, not_or] at held
    rw [ih held.2, List.length_cons, List.replicate_succ]
  | switch => simp at held

private theorem uninterrupted (who : Nat) (es : List Event) :
    Schedule who es (List.replicate es.length who) := by
  induction es with
  | nil => exact .done
  | cons _ _ ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .next ih

/-- L2'. For every schedule through R, including every possible inserted
timeslice, only the storing thread runs. Also explicitly exclude *every*
Python entry in the observed trace. -/
def L2 : Prop :=
  ∀ r e regs old, Direct r e regs old → ∀ v rest,
    let result := run r e ⟨regs, v :: rest⟩
    result.finish = .read v ∧
    (∀ site, Event.python site ∉ result.events) ∧ Event.detach ∉ result.events ∧
    ∀ who ts, Schedule who result.events ts ↔ ts = List.replicate result.events.length who

theorem l2_proven : L2 := by
  intro r e regs old h v rest
  simp only [l1_proven r e regs old h v rest]
  obtain ⟨held, quiet⟩ := quiet_path r.reader regs.next e.oparg old r.release.other
  refine ⟨trivial, quiet, held, fun who ts => ⟨fun sched => owns sched held, ?_⟩⟩
  intro eq
  rw [eq]
  exact uninterrupted _ _

/-- Checking the live mask alone at i is insufficient. If no ID below the
checker's has a callback, *every* saved mask gives the same delivery,
preceded only by the release of the boxed i offset. No assumption on that
offset's count. The checker need not be the reader: with checker 0 the
premise on lower IDs is vacuous. -/
def FromReader : Prop :=
  ∀ r e regs old, Direct r e regs old → ∀ checker,
    (∀ id, id < checker → r.callback id = .absent) →
    ∀ v rest saved offsetOther,
      fromReader r e ⟨regs, v :: rest⟩ checker saved offsetOther =
        ⟨atRead regs e.oparg v rest,
         released (.int (2 * regs.next)) offsetOther ++
           path r.reader regs.next e.oparg old r.release.other, .read v⟩

theorem fromReader_proven : FromReader := by
  intro r e regs old h checker lower v rest saved offsetOther
  have skip : (fun id => decide (id < checker) && r.callback id != .absent) =
      (fun _ => false) := by
    funext id
    by_cases small : id < checker
    · simp [small, lower id small]
    · simp [small]
  have absent (ids : List Nat) : ids.find? (fun _ => false) = none := by
    induction ids <;> simp_all only [List.find?_nil, List.find?_cons]
  simp only [fromReader, skip, absent, l1_proven r e regs old h v rest]
  cases offsetOther with
  | none => simp [close, released]
  | some n => cases n <;> simp [close, released, h.tracer, h.allocator]

/-- Last release of a finalizable object, directly or below nested list
elements. The elements are the first ones released, each has no other
owner and no destruction is deferred. This is the state *at the call*,
not an assertion that the callback returns normally. -/
def nested (depth : Nat) (d : Disposal) : Disposal :=
  Nat.rec d (fun _ child => .element 0 child) depth

private theorem dispose_nested (d : Disposal) (n : Nat) (s : St) (es : List Event) :
    dispose s es (nested n d) =
      dispose s (es ++ List.replicate n (.decrement 0)) d := by
  induction n generalizing es with
  | zero => simp only [List.replicate_zero, List.append_nil]; rfl
  | succ n ih =>
    change dispose s es (.element 0 (nested n d)) = _
    simp [dispose, ih, List.replicate_succ]

/-- Publish before the finalizer or weakref callback, *at i*, with the
incoming value already popped. A model omitting the decref or moving it
before STORE_FAST violates this even if all quiet reads match. -/
def LastRelease : Prop :=
  ∀ (r : Runtime) (e : Env) (regs : Regs) (a : Addr) (n : Nat) (weak : Bool),
    e.opcode = .STORE_FAST → regs.frame.fast[e.oparg]? = some (.ref a) →
    r.refTracer = false → r.release.other = some 0 →
    r.release.last = nested n (if weak then .weakref else .finalizer) →
    ∀ v rest, let out := run r e ⟨regs, v :: rest⟩
      out.state.regs.frame.fast[e.oparg]? = some v ∧
      out.state.regs.frame.instrPtr = regs.next ∧ out.state.stack = rest ∧
      out.events = [.publish e.oparg, .decrement 0] ++ List.replicate n (.decrement 0) ++
        [.python (if weak then "weakref" else "__del__")] ∧
      out.finish = .outside (if weak then "weakref" else "finalizer")

theorem lastRelease_proven : LastRelease := by
  intro r e regs a n weak op localEq trace count last v rest
  have bounds := (Array.getElem?_eq_some_iff.mp localEq).choose
  simp only [run, op, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    localEq, store_move]
  cases weak <;> simp [close, count, trace, last, dispose_nested, dispose,
    withLocal, beginInstr, bounds]

end PyLean.K2
