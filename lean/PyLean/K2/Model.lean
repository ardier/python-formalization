import PyLean.Bytecode.SpecLocals

/-!
A *prefix* of the CPython **3.14.4**, release GIL, tier-one evaluator. All
citations in this module are to v3.14.4. Reuse the fork's decoded instruction
environment, machine state, PC advance and real STORE_FAST step. The 3.15.2
step has the same stack/local move. Its unmonitored loop has neither XCLOSE
nor the wrappers. Do not silently run that loop on an instrumented program.

Start with the decoded oparg at the store body (including any EXTENDED_ARGs),
or one step earlier at the return of the trusted i callback.
Stop at the native reader's first load, at an error, or on first transfer
outside this fragment. In particular we do not predict the result of a
finalizer, C hook or competing tool. It may raise, resurrect, change the
frame, detach, or start another thread. Stopping *before* that code lets us
specify absence of such a transfer without any contract on the callback.
-/

namespace PyLean.K2
open Bytecode

/-- Events relevant to the question, not interpreter instructions. -/
inductive Event where
  | publish (slot : Nat)
  | decrement (remaining : Nat)
  | freeInt
  | dispatch (unit : Nat)
  | box (byteOffset : Nat)
  | vector (tool : Nat)
  | python (site : String)
  | detach
  | load (slot : Nat)
  deriving DecidableEq, Repr

inductive End where
  | read (value : Val)
  | missed
  | error (where_ : String)
  | outside (where_ : String)
  deriving DecidableEq, Repr

structure Run where
  state : St
  events : List Event
  finish : End

/-- Some n represents an owned reference with n *other* references, none
represents a borrowed/immortal stackref. A last user release transfers to
its deallocator. Describe its first relevant effect, or stop at its entry
if unknown. For a container, the element decrements are in destruction
order, e.g. reverse order for list_dealloc (Objects/listobject.c:549-564).
These are per-occurrence observations, so aliasing cannot reuse a count. -/
inductive Disposal where
  | finalizer
  | weakref
  | element (other : Nat) (next : Disposal)
  | detach
  | unknown
  deriving Inhabited

structure Release where
  other : Option Nat := none
  last : Disposal := .unknown
  deriving Inhabited

/-- Effective instruction tool byte (per-offset if present, otherwise the
global/local union), after reading the physical outer opcode. The site
oracle indexes *code units*, not logical instruction ordinals.
Python/instrumentation.c:798-825,1404-1422. -/
structure Site where
  outer : Op := .INSTRUMENTED_INSTRUCTION
  mask : Nat := 16
  deriving Inhabited

inductive Tool where
  | reader
  | python
  | detachingC
  | foreign
  | absent
  deriving DecidableEq, Inhabited

/-- Snapshot on entry to a Python checker's RESUME, if there is one.
It need not agree with an earlier observation of the eval breaker. -/
structure Pending where
  stopWorld : Bool := false
  signals : Bool := false
  calls : Bool := false
  gc : Bool := false
  invalidate : Bool := false
  dropGIL : Bool := false
  asyncExc : Bool := false
  deriving Inhabited

structure Runtime where
  release : Release := {}
  site : Nat → Site := fun _ => {}
  callback : Nat → Tool := fun id => if id == 4 then .reader else .absent
  /-- Tool ID of the trusted C reader at j. -/
  reader : Nat := 4
  tracing : Bool := false
  refTracer : Bool := false
  stockAllocator : Bool := true
  boxOK : Bool := true
  pending : Pending := {}
  deriving Inhabited

/-- Objects/typeobject.c:2694-2715, Objects/weakrefobject.c:1075-1083.
Resurrection need not be decided: reaching the finalizer already ends
the prefix. A retained child need not be the last element released. -/
def dispose (s : St) (es : List Event) : Disposal → Run
  | .finalizer => ⟨s, es ++ [.python "__del__"], .outside "finalizer"⟩
  | .weakref => ⟨s, es ++ [.python "weakref"], .outside "weakref"⟩
  | .element n d =>
    if n = 0 then dispose s (es ++ [.decrement 0]) d
    else ⟨s, es ++ [.decrement n], .outside "remaining elements"⟩
  | .detach => ⟨s, es ++ [.detach], .outside "deallocator"⟩
  | .unknown => ⟨s, es, .outside "deallocator"⟩

/-- PyStackRef_XCLOSE (Include/internal/pycore_stackref.h:676-684),
Include/refcount.h:411-424, Objects/object.c:3177-3232. For exact longs,
both freelist and tp_free are leaves (Objects/longobject.c:3571-3588).
The GC-only trashcan branches cannot fire there. -/
def close (r : Runtime) (old : Val) (s : St) (es : List Event)
    (k : List Event → Run) : Run :=
  if old == .null then k es else
  match r.release.other with
  | none => k es
  | some n =>
    let es := es ++ [.decrement n]
    if n != 0 then k es
    else if r.refTracer then ⟨s, es, .outside "reference tracer"⟩
    else match old with
      | .int _ =>
        if r.stockAllocator then k (es ++ [.freeInt])
        else ⟨s, es, .outside "allocator"⟩
      | _ => dispose s es r.release.last

/-- RESUME at function entry checks the breaker. Only follow the snapshot
through its first transfer, in C order (Python/bytecodes.c:164-173,224-259,
Python/ceval_gil.c:1357-1424). Even the no-work case has entered Python. -/
def resume (p : Pending) (s : St) (es : List Event) : Run :=
  if p.stopWorld then ⟨s, es ++ [.detach], .outside "suspend"⟩
  else if p.signals then ⟨s, es, .outside "signals"⟩
  else if p.calls then ⟨s, es, .outside "pending calls"⟩
  else if p.gc then ⟨s, es, .outside "GC"⟩
  else if p.invalidate then ⟨s, es, .outside "invalidate"⟩
  else if p.dropGIL then ⟨s, es ++ [.detach], .outside "GIL handoff"⟩
  else if p.asyncExc then ⟨s, es, .outside "async exception"⟩
  else ⟨s, es, .outside "checker body"⟩

/-- Python/instrumentation.c:972-992,995-1011,1427-1451. Visit set bits
high to low, skipping unregistered callbacks. The tracing flag brackets
vectorcall. A direct METH_FASTCALL reader first passes the recursion check
(Objects/methodobject.c:425-452), then loads from the live frame. -/
def callTools (r : Runtime) (s : St) (slot : Nat) (es : List Event) : List Nat → Run
  | [] => ⟨s, es, .missed⟩
  | id :: ids =>
    let called := es ++ [.vector id]
    match r.callback id with
    | .absent => callTools r s slot es ids
    | .foreign => ⟨s, called, .outside "other tool"⟩
    | .detachingC => ⟨s, called ++ [.detach], .outside "C tool"⟩
    | .python => resume r.pending s (called ++ [.python "checker"])
    | .reader =>
      if s.regs.rt.cRecursionReached then ⟨s, called, .error "recursion"⟩
      else match s.regs.frame.fast[slot]? with
      | none => ⟨s, called, .outside "invalid local"⟩
      | some v => ⟨s, called ++ [.load slot], .read v⟩

def tools (mask : Nat) : List Nat :=
  (List.range 8).reverse.filter fun id => mask.testBit id

/-- DISPATCH and the next wrapper (Python/ceval_macros.h:160-167,
Python/generated_cases.c.h:7099-7123,7171-7202,
Python/instrumentation.c:1404-1454). A LINE wrapper needs its own
line-number and redirection argument. Stop before that handler. -/
def dispatch (r : Runtime) (s : St) (slot : Nat) (es : List Event) : Run :=
  let j := s.regs.next
  let site := r.site j
  let es := es ++ [.dispatch j]
  if site.outer == .INSTRUMENTED_LINE then ⟨s, es, .outside "line handler"⟩
  else if site.outer != .INSTRUMENTED_INSTRUCTION then ⟨s, es, .missed⟩
  else
    let s := beginInstr .INSTRUMENTED_INSTRUCTION s
    if r.tracing then ⟨s, es, .missed⟩
    else if !r.stockAllocator || r.refTracer then ⟨s, es, .outside "boxing hook"⟩
    else if !r.boxOK then ⟨s, es, .error "offset allocation"⟩
    else callTools r s slot (es ++ [.box (2*j)]) (tools site.mask)

/-- Python/generated_cases.c.h:11230-11252. Save the old local before
publication, close it *on the updated state*, then dispatch on fall-through.
Input is the body the i wrapper selected. A failed preflight never
substitutes a successful outcome for an unsupported instruction. -/
def run (r : Runtime) (e : Env) (s : St) : Run :=
  if e.opcode != .STORE_FAST then ⟨s, [], .outside "opcode"⟩ else
  match s.regs.frame.fast[e.oparg]? with
  | none => ⟨s, [], .outside "invalid local"⟩
  | some old =>
    match execOp e .STORE_FAST (beginInstr .STORE_FAST s) with
    | .error _ s' => ⟨s', [], .outside "invalid stack"⟩
    | .ok () s' =>
      close r old s' [.publish e.oparg] (dispatch r s' e.oparg)

/-- Python/instrumentation.c:978-992,1416-1453. The trusted i callback,
registered as tool `checker`, returns immortal None. Tracing is restored, DECREF of None is inert, and
there is no DISABLE. The remaining tool numbers come from the dispatcher's
*saved* mask, even if a higher tool changed the live mask. Stop before any
further call. With no remaining call, DECREF the boxed exact-int offset
before resuming the saved opcode (generated_cases.c.h:7117-7123).
The input state is normalized to this_instr, the PC restored by that code. -/
def fromReader (r : Runtime) (e : Env) (s : St) (checker saved : Nat)
    (offsetOther : Option Nat) : Run :=
  let live := (tools saved).find? fun id => id < checker && r.callback id != .absent
  match live with
  | some id => ⟨s, [.vector id], .outside "remaining tool"⟩
  | none =>
    close { r with release := { other := offsetOther } } (.int (2 * s.regs.next)) s []
      fun es =>
        let out := run r e s
        { out with events := es ++ out.events }

/-- A scheduler may insert any number of other threads' timeslices at
a detach (including a suspend). A GIL waiter requesting the lock cannot
take it from a running owner (Python/ceval_gil.c:327-361,1408-1416).
List elements record the owner at each event and each intervening slice.
The prefix ends before any code outside this fragment can execute. -/
inductive Schedule (owner : Nat) : List Event → List Nat → Prop
  | done : Schedule owner [] []
  | next {e es ts} : Schedule owner es ts → Schedule owner (e :: es) (owner :: ts)
  | switch {es ts} (others : List Nat) : Schedule owner es ts →
      Schedule owner (.detach :: es) (owner :: (others ++ ts))

end PyLean.K2
