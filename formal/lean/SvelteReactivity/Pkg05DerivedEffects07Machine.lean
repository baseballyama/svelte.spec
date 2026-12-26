/-
  Annex D.1, package 05-derived-effects-07 (sec-effects, sec-effect-tracking, sec-effect-pending): a machine in which
  the functions of effects, deriveds and teardowns are JavaScript values, which may be no functions at all, which are
  called with a `this` value and arguments, and which may go on later (after an `await`, in a promise reaction, in a
  timer or an event handler).

  It has the structure of the machine of `Pkg05DerivedEffects04Machine.lean` (programs, agent state, one operation
  `body` that calls others, recursion on the free resources of the host) and adds
  * calls: `Val`, `Call`, `bodyOf` (a call of a value that is not callable throws a `TypeError`);
  * jobs: a queue of microtasks, in which a write puts one flush (sec-microtask-flush), and registered
    callbacks; `await`;
  * `$effect.tracking()`, `$effect.pending()`, error-free boundaries with a count of pending work, `flushSync()` inside
    programs, and the effect kinds of a component (template expressions, instance scripts).
  It leaves out what package 04 is about (effects owned by deriveds), and it does not identify batches, which are not
  what the requirements of this package speak about:
  * the microtask of a batch that `flushSync()` has flushed stays in the queue, and flushes what was written after it
    (step 1.c of sec-ensurebatch: it does nothing). So a flush may come one microtask earlier than in the clause;
  * a flush inside a flush (`flushSync()` in an effect function) runs every effect that has something to do and is not
    running, also those that the outer flush was about to run (sec-processbatch: they wait for the outer flush);
  * after an exception ended a flush, the next flush runs all effects that this exception left, where
    reactivity.error.effect-no-boundary-ends-flush runs each when it is next scheduled. (The theorems say only
    of effects whose dependencies have changed that they run after an exception: `reruns`.)

  As in the reference, and unlike in package 04, there is one list of recorded reads (`acc`) and one agent state; a
  run saves them, and restores them when it ends (sec-updatereaction). That this gives each read to the right run is
  what the theorems of this package say; they compare the machine with a reading of its log (`View`, in
  `Pkg05DerivedEffects07View.lean`) which knows only which function was called when.

  Clause references: sec-get, sec-adddependency, sec-checkmutation, sec-internalset, sec-isdirty, sec-updatederived,
  sec-executederived, sec-createeffect, sec-runeffect, sec-updatereaction, sec-commitdependencies, sec-runteardown,
  sec-destroyeffect, sec-validateeffectcreation, sec-createeffectroot, sec-evaluateeffectpending, sec-flushbatch,
  sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Basic

namespace SvelteReactivity.Pkg05DerivedEffects07

/-- Pointwise update of a function. -/
def upd {α : Type} [DecidableEq α] {β : Type} (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

/-- The JavaScript values that are not callable: `undefined`, `null`, numbers, strings, and promises (by identity). -/
inductive Prim where
  | undef
  | null
  | num (i : Int)
  | str (s : String)
  | promise (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- How a function is called: the `this` value and the arguments. -/
structure Call where
  this : Prim
  args : List Prim
  deriving DecidableEq, Repr

/-- A call `f()`, as step 6 of UpdateReaction makes it (sec-updatereaction). -/
def Call.plain : Call := ⟨.undef, []⟩

/-- The call of a teardown function: `this` is `null` (step 4 of sec-runteardown). -/
def Call.teardown : Call := ⟨.null, []⟩

/-- A signal: a source, a derived, or the count of pending work of a boundary (step 4 of
  sec-evaluateeffectpending). -/
inductive Sig where
  | src (i : Nat)
  | der (d : Nat)
  | cnt (b : Nat)
  deriving DecidableEq, Repr

/-- An exception: a `TypeError`, the runtime errors of the clauses, a variable that does not exist (which JavaScript
  has no way to express), the `RangeError` of the host, something that this machine leaves out, or a value that the
  program throws. -/
inductive Err where
  | typeError
  | orphan
  | unowned
  | inTeardown
  | unsafeMutation
  | selfRef
  | pendingOutside
  | missing
  | overflow
  | unmodelled
  | user (p : Prim)
  deriving DecidableEq, Repr

/-- The kinds of effects: `$effect`, `$effect.pre`, a template expression (kind `render`), `$effect.root`, the content
  of a block or of a component, whose function is the instance script (kind `branch`), and a boundary. -/
inductive EKind where
  | user
  | pre
  | render
  | root
  | branch
  | boundary
  deriving DecidableEq, Repr

/-- Whether an effect of this kind is the active reaction while its function runs (step 3 of sec-updatereaction). -/
def EKind.reactive : EKind → Bool
  | .user | .pre | .render => true
  | .root | .branch | .boundary => false

mutual
/-- A JavaScript value: a value that is not callable, or a function, whose code depends on the call. -/
inductive Val where
  | prim (p : Prim)
  | fn (f : Call → Prog)

/-- The code of a function (`k` is what follows; where an operation can throw, `k` receives the completion, so that
  the program may catch the exception):
  * `ret v`; `throw x`; `say p next`: `console.log(p)`;
  * `read s k`: a read of a state variable or of a derived; `write i v k`: an assignment to a state variable;
  * `mkSrc v k`: `let x = $state(v)`; `mkDer fn k`: `const d = $derived.by(fn)`;
  * `mkEff kind fn k`: `$effect(fn)`, `$effect.pre(fn)`, `$effect.root(fn)`, or a part of a component;
  * `stop e k`: a call of the function that `$effect.root` returned;
  * `tracking k`: `$effect.tracking()`; `pending k`: `$effect.pending()`;
  * `call u f cl k`: a call of `f`, as the argument of `untrack` if `u`;
  * `await k`: in an async function: the function returns a promise, and `k` runs in a microtask;
  * `micro f k`: `queueMicrotask(f)` or a reaction of a settled promise; `on f k`: registers `f` for later calls (a
    timer, an event listener);
  * `start k`: an async expression of the current boundary starts to wait for a promise;
  * `flushSync k`. -/
inductive Prog where
  | ret (v : Val)
  | throw (x : Err)
  | say (p : Prim) (next : Prog)
  | read (s : Sig) (k : Except Err Prim → Prog)
  | write (i : Nat) (v : Prim) (k : Except Err Unit → Prog)
  | mkSrc (v : Prim) (k : Nat → Prog)
  | mkDer (fn : Val) (k : Nat → Prog)
  | mkEff (kind : EKind) (fn : Val) (k : Except Err Nat → Prog)
  | stop (e : Nat) (k : Except Err Unit → Prog)
  | tracking (k : Bool → Prog)
  | pending (k : Except Err Nat → Prog)
  | call (u : Bool) (f : Val) (cl : Call) (k : Except Err Prim → Prog)
  | await (k : Prog)
  | micro (f : Val) (k : Prog)
  | on (f : Val) (k : Nat → Prog)
  | start (k : Nat → Prog)
  | flushSync (k : Except Err Unit → Prog)
end

instance : Inhabited Val := ⟨.prim .undef⟩
instance : Inhabited Prog := ⟨.ret default⟩

/-- Call(f, this, args): the code that runs. A value that is not callable throws a `TypeError`. -/
def bodyOf : Val → Call → Prog
  | .prim _, _ => .throw .typeError
  | .fn f, c => f c

/-- An entry of [[Deps]] or of the recorded reads: the signal, and its version when it was read. -/
structure Dp where
  sig : Sig
  ver : Nat
  deriving DecidableEq, Repr

/-- The record of a derived (sec-reactivity-derived-records). `val`: `none` until its function has run. -/
structure DR where
  fn : Val
  owner : Option Nat
  val : Option (Except Err Prim) := none
  deps : List Dp := []

/-- The record of an effect (sec-reactivity-effect-records). `pending`: it has not started its first run;
  `running`: its function is executing, and [[Status]] is clean (step 5 of sec-runeffect); `bnd`: the
  nearest boundary that contains it (step 2 of sec-evaluateeffectpending). -/
structure ER where
  kind : EKind := .user
  fn : Val := .prim .undef
  bnd : Option Nat := none
  kids : List Nat := []
  deps : List Dp := []
  td : Option (Call → Prog) := none
  dead : Bool := false
  pending : Bool := false
  running : Bool := false

/-- A microtask: a flush, or a call. -/
inductive Job where
  | flush
  | call (f : Val)

/-- What is being executed: run `r` of the function of effect `e` or of derived `d`; the teardown function of effect
  `e`, called with current effect `a`; the function passed to `untrack`; a callback that the host calls (an event
  handler, a timer, a microtask); a flush, started by `flushSync()` or by a microtask. -/
inductive Fr where
  | effect (e r : Nat)
  | derived (d r : Nat)
  | teardown (e : Nat) (a : Option Nat)
  | untrack
  | callback
  | flush (sync : Bool)
  deriving DecidableEq, Repr

/-- How an execution ended: with a value, callable or not, or with an exception. -/
inductive Ended where
  | value (callable : Bool)
  | threw (x : Err)
  deriving DecidableEq, Repr

/-- What happened: an execution starts, with the call; the innermost one ends; a source, derived or effect is created; a
  signal is read, changes; the result of `$effect.tracking()` and of `$effect.pending()` (`none`: it throws); work `w`
  starts in the current boundary, is done (in boundary `b`); `console.log`; the end of an operation. -/
inductive Ev where
  | enter (f : Fr) (c : Call)
  | leave (r : Ended)
  | made (s : Sig)
  | madeE (e : Nat) (k : EKind)
  | read (s : Sig)
  | wrote (s : Sig)
  | tracked (b : Bool)
  | pend (r : Option Nat)
  | work (w : Nat)
  | done (w b : Nat)
  | say (p : Prim)
  | out (x : Option Err)
  deriving DecidableEq, Repr

/-- The state: the sources; the versions of all signals; the deriveds; `maker s`: the run that created `s`
  (sec-reactivity-owned-sources); the effects; the number of the next run; the reads that the current run has recorded
  (`acc`); the deriveds that are being updated, innermost first; the count of pending work of each boundary, and the
  work that is not done, with its boundary; the numbers of the next work and promise; the microtasks; the registered
  callbacks; `armed`: a flush for the current batch is in the queue (sec-microtask-flush). `wc` counts what makes a flush
  necessary (writes and new user effects). `bad` is instrumentation: a flush threw, a derived read itself, or the host
  was out of resources. -/
structure St where
  sval : Nat → Prim
  ns : Nat
  ver : Sig → Nat
  ders : Nat → DR
  nd : Nat
  maker : Sig → Option Nat
  effs : Nat → ER
  ne : Nat
  nr : Nat
  acc : List Dp
  evals : List Nat
  cval : Nat → Nat
  opened : List (Nat × Nat)
  nw : Nat
  np : Nat
  jobs : List Job
  cbs : List Val
  armed : Bool
  wc : Nat
  bad : Bool
  log : List Ev

/-- The agent state that a function sees (sec-reactivity-agent-state): the current effect, the active reaction (the
  number of its run) and whether it is a derived, Untracking, and InTeardown. -/
structure Ctx where
  ae : Option Nat
  ar : Option Nat
  der : Bool
  ut : Bool
  td : Bool
  deriving DecidableEq, Repr

/-- Code that the host calls: no current effect and no active reaction. -/
def Ctx.top : Ctx := ⟨none, none, false, false, false⟩

/-- Whether reads are recorded (step 1 of sec-get), which is what `$effect.tracking()` returns
  (sec-effect-tracking-runtime-client). -/
def Ctx.tracks (c : Ctx) : Bool := c.ar.isSome && !c.ut

/-! ### Changes of the state -/

def St.emit (st : St) (e : Ev) : St := { st with log := st.log ++ [e] }

def St.setE (st : St) (e : Nat) (r : ER) : St := { st with effs := upd st.effs e r }

def St.setBad (st : St) : St := { st with bad := true }

/-- Something changed that the effects must follow: unless a flush for the current batch is in the queue of
  microtasks, one is put into it (sec-microtask-flush). -/
def bump (st : St) : St :=
  { st with wc := st.wc + 1, jobs := if st.armed then st.jobs else st.jobs ++ [.flush], armed := true }

/-- Steps 4 and following of InternalSet (sec-internalset): no effect runs. -/
def setSrc (i : Nat) (v : Prim) (st : St) : St :=
  bump ({ st with sval := upd st.sval i v, ver := upd st.ver (.src i) (st.ver (.src i) + 1) }.emit (.wrote (.src i)))

/-- Whether effect `ae` is destroyed. -/
def St.isDead (st : St) : Option Nat → Bool
  | none => false
  | some e => (st.effs e).dead

/-- Step 1 of Get (sec-get): whether a read of `s` is recorded. A signal that the run itself created is not
  (sec-adddependency). -/
def records (c : Ctx) (s : Sig) (st : St) : Bool := c.tracks && decide (st.maker s ≠ c.ar) && !st.isDead c.ae

/-- A read: AddDependency (sec-adddependency), if it is recorded. -/
def note (c : Ctx) (s : Sig) (st : St) : St :=
  St.emit { st with acc := if records c s st then st.acc ++ [⟨s, st.ver s⟩] else st.acc } (.read s)

/-- CreateSource (sec-createsource). -/
def newSrc (c : Ctx) (v : Prim) (st : St) : St :=
  { st with sval := upd st.sval st.ns v, ns := st.ns + 1, maker := upd st.maker (.src st.ns) c.ar }.emit (.made (.src st.ns))

/-- CreateDerived (sec-createderived): the owner is the current effect. -/
def newDer (c : Ctx) (fn : Val) (st : St) : St :=
  { st with ders := upd st.ders st.nd { fn := fn, owner := c.ae }, nd := st.nd + 1,
            maker := upd st.maker (.der st.nd) c.ar }.emit (.made (.der st.nd))

/-- The nearest boundary of the current effect. -/
def curB (c : Ctx) (st : St) : Option Nat := c.ae.bind (fun e => (st.effs e).bnd)

/-- The record that CreateEffect makes (sec-createeffect). The function is not looked at. -/
def newER (c : Ctx) (kind : EKind) (fn : Val) (st : St) : ER :=
  { kind := kind, fn := fn, bnd := if kind = .boundary then some st.ne else curB c st, pending := decide (kind = .user) }

/-- The effect is added to the effects. -/
def addEff (c : Ctx) (kind : EKind) (fn : Val) (st : St) : St :=
  { st with effs := upd st.effs st.ne (newER c kind fn st), ne := st.ne + 1 }.emit (.madeE st.ne kind)

/-- Effect `e` becomes the last child of `p`. -/
def addKid (p : Option Nat) (e : Nat) (st : St) : St :=
  match p with
  | some p => st.setE p { st.effs p with kids := (st.effs p).kids ++ [e] }
  | none => st

/-- Steps 1 to 4 of CreateEffect: the new effect is a child of the current effect; a user effect waits for a flush. -/
def newEff (c : Ctx) (kind : EKind) (fn : Val) (st : St) : St :=
  let st1 := addKid c.ae st.ne (addEff c kind fn st)
  if kind = .user then bump st1 else st1

/-- An async expression starts to wait: the count of its boundary grows, if there is one. -/
def startWork (c : Ctx) (st : St) : St :=
  let st1 := { st with nw := st.nw + 1 }.emit (.work st.nw)
  match curB c st with
  | some b => bump ({ st1 with opened := st1.opened ++ [(st.nw, b)], cval := upd st1.cval b (st1.cval b + 1),
                               ver := upd st1.ver (.cnt b) (st1.ver (.cnt b) + 1) }.emit (.wrote (.cnt b)))
  | none => st1

/-- The promise of work `w` settles: the count of its boundary shrinks. -/
def endWork (w : Nat) (st : St) : St :=
  match st.opened.find? (fun p => decide (p.1 = w)) with
  | some (w, b) =>
    let st1 := { st with opened := st.opened.erase (w, b), cval := upd st.cval b (st.cval b - 1),
                         ver := upd st.ver (.cnt b) (st.ver (.cnt b) + 1) }.emit (.done w b)
    bump (st1.emit (.wrote (.cnt b)))
  | none => st

/-- The values of the operations. -/
inductive Out where
  | unit
  | val (v : Val)
  | num (n : Nat)
  | dirty (b : Bool)

abbrev Res := St × Except Err Out

def endOf : Except Err Out → Ended
  | .ok (.val (.fn _)) => .value true
  | .ok _ => .value false
  | .error x => .threw x

/-- Step 8.c of RunEffect (sec-runeffect): the returned value is the teardown function if it is callable; anything else
  is ignored. -/
def tdOf : Except Err Out → Option (Call → Prog)
  | .ok (.val (.fn f)) => some f
  | _ => none

/-- A completion as a program sees it: a value that is not callable. A function is outside this machine here. -/
def asPrim : Except Err Out → Except Err Prim
  | .ok (.val (.prim p)) => .ok p
  | .ok (.val (.fn _)) => .error .unmodelled
  | .ok (.num n) => .ok (.num n)
  | .ok _ => .ok .undef
  | .error x => .error x

def asUnit : Except Err Out → Except Err Unit
  | .ok _ => .ok ()
  | .error x => .error x

def toOut : Except Err Unit → Except Err Out
  | .ok _ => .ok .unit
  | .error x => .error x

def asNum : Except Err Out → Except Err Nat
  | .ok (.num n) => .ok n
  | .ok _ => .ok 0
  | .error x => .error x

/-- Steps 2 and 3 of UpdateReaction (sec-updatereaction) for effect `e`: nothing is recorded yet. -/
def beginE (e : Nat) (st : St) : St :=
  { st with nr := st.nr + 1, acc := [], effs := upd st.effs e { st.effs e with pending := false, running := true } }.emit
    (.enter (.effect e st.nr) .plain)

/-- The end of a run of effect `e` with completion `r`: CommitDependencies (sec-commitdependencies), unless it was
  destroyed; the teardown function; the recorded reads of the caller (`acc`) are restored. `run`: whether an outer run
  of `e` is in progress. -/
def endE (e : Nat) (acc : List Dp) (run : Bool) (r : Except Err Out) (st : St) : St :=
  (St.setE { st with acc := acc } e
    { st.effs e with deps := if (st.effs e).dead then (st.effs e).deps else st.acc, td := tdOf r,
                     pending := false, running := run }).emit (.leave (endOf r))

/-- Derived `d` is being updated. -/
def push (d : Nat) (st : St) : St := { st with evals := d :: st.evals }

def pop (st : St) : St := { st with evals := st.evals.tail }

/-- Steps 2 and 3 of UpdateReaction for derived `d`. -/
def beginD (d : Nat) (st : St) : St :=
  { st with nr := st.nr + 1, acc := [] }.emit (.enter (.derived d st.nr) .plain)

/-- Step 2 of SetDerivedValue (sec-setderivedvalue): whether the value stays. -/
def sameVal : Option (Except Err Prim) → Except Err Prim → Bool
  | some (.ok w), .ok v => decide (v = w)
  | _, _ => false

/-- The end of a run of derived `d`: its dependencies and SetDerivedValue (an exception is stored); the recorded reads
  of the caller are restored. -/
def endD (d : Nat) (acc : List Dp) (r : Except Err Out) (st : St) : St :=
  { st with acc := acc, ders := upd st.ders d { st.ders d with deps := st.acc, val := some (asPrim r) },
            ver := if sameVal (st.ders d).val (asPrim r) then st.ver else upd st.ver (.der d) (st.ver (.der d) + 1)
    }.emit (.leave (endOf r))

/-- Step 3 of RunTeardown (sec-runteardown). -/
def beginT (e : Nat) (a : Option Nat) (st : St) : St :=
  (st.setE e { st.effs e with td := none }).emit (.enter (.teardown e a) .teardown)

/-- The start of DestroyEffect (sec-destroyeffect): no children, no dependencies, destroyed. -/
def kill (e : Nat) (st : St) : St := st.setE e { st.effs e with kids := [], deps := [], dead := true }

/-- Step 1 of DestroyEffectChildren (sec-destroyeffectchildren). -/
def clearKids (e : Nat) (st : St) : St := st.setE e { st.effs e with kids := [] }

/-! ### Checks and agent states -/

/-- ValidateEffectCreation (sec-validateeffectcreation). Only `$effect` and `$effect.pre` perform it; the parts of a
  component and roots are created anywhere. -/
def validate (c : Ctx) : EKind → Option Err
  | .user | .pre => match c.ae, c.ar with
    | none, none => some .orphan
    | none, some _ => some .unowned
    | some _, _ => if c.td then some .inTeardown else none
  | _ => none

/-- CheckMutation (sec-checkmutation): a derived writes only signals that it created, except in `untrack`. -/
def mayWrite (c : Ctx) (i : Nat) (st : St) : Bool := !c.der || c.ut || decide (st.maker (.src i) = c.ar)

/-- The agent state in run `r` of the function of effect `e` (step 2 of sec-runeffect, step 3 of
  sec-updatereaction). -/
def ctxE (c : Ctx) (e : Nat) (kind : EKind) (r : Nat) : Ctx :=
  ⟨some e, if kind.reactive then some r else none, false, false, c.td⟩

/-- The agent state in run `r` of the function of a derived (step 4 of sec-executederived). -/
def ctxD (c : Ctx) (owner : Option Nat) (r : Nat) : Ctx := ⟨owner, some r, true, false, c.td⟩

/-- The agent state in a teardown function (step 4 of sec-runteardown). -/
def ctxT (c : Ctx) : Ctx := ⟨c.ae, none, false, false, true⟩

/-- The agent state in the function passed to `untrack` (sec-untrack). -/
def ctxU (c : Ctx) : Ctx := { c with ut := true }

/-! ### The operations -/

/-- `exec c p`: the code `p`; `get c s`: Get; `update c d`: UpdateDerived with ExecuteDerived; `check c ps`: IsDirty for
  the dependencies `ps`; `runE c e`: RunEffect; `runF c e`: its steps 5 to 8, UpdateReaction; `mk c kind fn`:
  CreateUserEffect, CreatePreEffect, CreateEffectRoot or CreateEffect; `destroy c e`, `destroyL c es`: DestroyEffect,
  DestroyEffectChildren; `tear c e`: RunTeardown; `visit u es`: the effects `es` of one phase of a round (the user
  effects if `u`), in this order, except those that are running (a nested flush); `loop`: the rounds of a flush; `flush sync`: FlushBatch. -/
inductive Task where
  | exec (c : Ctx) (p : Prog)
  | get (c : Ctx) (s : Sig)
  | update (c : Ctx) (d : Nat)
  | check (c : Ctx) (ps : List Dp)
  | runE (c : Ctx) (e : Nat)
  | runF (c : Ctx) (e : Nat)
  | mk (c : Ctx) (kind : EKind) (fn : Val)
  | destroy (c : Ctx) (e : Nat)
  | destroyL (c : Ctx) (es : List Nat)
  | tear (c : Ctx) (e : Nat)
  | visit (u : Bool) (es : List Nat)
  | loop
  | flush (sync : Bool)

/-- Effect `e` and its descendants, to a depth of `n`, in tree order (sec-traverseeffecttree). An effect root is a tree of
  its own. -/
def St.sub (st : St) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, e => e :: (st.effs e).kids.flatMap (fun k => if (st.effs k).kind = .root then [] else st.sub n k)

/-- The order of the visits in a phase: the effect trees in creation order of their roots, and then all effects, so
  that none is left out. An effect that has nothing to do any more is not run by its second visit. -/
def order (st : St) : List Nat :=
  ((List.range st.ne).filter (fun e => decide ((st.effs e).kind = .root))).flatMap (st.sub st.ne) ++ List.range st.ne

theorem mem_order {st : St} {e : Nat} (h : e < st.ne) : e ∈ order st :=
  List.mem_append_right _ (List.mem_range.mpr h)

/-- `?` (sec-notational-conventions). -/
def andThen (r : Res) (f : Out → St → Res) : Res :=
  match r with
  | (st, .ok o) => f o st
  | (st, .error x) => (st, .error x)

/-- The completion of a read of a derived (steps 5 and 6 of sec-get). -/
def readVal (r : DR) : Except Err Out :=
  match r.val with
  | some (.ok p) => .ok (.val (.prim p))
  | some (.error x) => .error x
  | none => .ok (.val (.prim .undef))

/-- The function of derived `d` runs (sec-executederived, sec-updatereaction). -/
def evalD (rec : Task → St → Res) (c : Ctx) (d : Nat) (st : St) : Res :=
  let q := rec (.exec (ctxD c (st.ders d).owner st.nr) (bodyOf (st.ders d).fn .plain)) (beginD d st)
  (pop (endD d st.acc q.2 q.1), .ok .unit)

/-- One operation; `rec` performs the operations that it calls. -/
def body (rec : Task → St → Res) : Task → St → Res
  | .exec _ (.ret v), st => (st, .ok (.val v))
  | .exec _ (.throw x), st => (st, .error x)
  | .exec c (.say p next), st => rec (.exec c next) (st.emit (.say p))
  | .exec c (.read s k), st => let r := rec (.get c s) st; rec (.exec c (k (asPrim r.2))) r.1
  | .exec c (.write i v k), st =>
    if i < st.ns then
      if mayWrite c i st then rec (.exec c (k (.ok ()))) (if v = st.sval i then st else setSrc i v st)
      else rec (.exec c (k (.error .unsafeMutation))) st
    else rec (.exec c (k (.error .missing))) st
  | .exec c (.mkSrc v k), st => rec (.exec c (k st.ns)) (newSrc c v st)
  | .exec c (.mkDer fn k), st => rec (.exec c (k st.nd)) (newDer c fn st)
  | .exec c (.mkEff kind fn k), st => let r := rec (.mk c kind fn) st; rec (.exec c (k (asNum r.2))) r.1
  | .exec c (.stop e k), st =>
    if (st.effs e).kind = .root then let r := rec (.destroy c e) st; rec (.exec c (k (asUnit r.2))) r.1
    else rec (.exec c (k (.error .missing))) st
  | .exec c (.tracking k), st => rec (.exec c (k c.tracks)) (st.emit (.tracked c.tracks))
  | .exec c (.pending k), st =>
    match c.ae with
    | none =>
      if c.ar.isSome then rec (.exec c (k (.ok 0))) (st.emit (.pend (some 0)))
      else rec (.exec c (k (.error .pendingOutside))) (st.emit (.pend none))
    | some e =>
      match (st.effs e).bnd with
      | none => rec (.exec c (k (.ok 0))) (st.emit (.pend (some 0)))
      | some b => rec (.exec c (k (.ok (st.cval b)))) ((note c (.cnt b) st).emit (.pend (some (st.cval b))))
  | .exec c (.call u f cl k), st =>
    if u then
      let r := rec (.exec (ctxU c) (bodyOf f cl)) (st.emit (.enter .untrack cl))
      rec (.exec c (k (asPrim r.2))) (r.1.emit (.leave (endOf r.2)))
    else let r := rec (.exec c (bodyOf f cl)) st; rec (.exec c (k (asPrim r.2))) r.1
  | .exec _ (.await k), st =>
    ({ st with np := st.np + 1, jobs := st.jobs ++ [.call (.fn fun _ => k)] }, .ok (.val (.prim (.promise st.np))))
  | .exec c (.micro f k), st => rec (.exec c k) { st with jobs := st.jobs ++ [.call f] }
  | .exec c (.on f k), st => rec (.exec c (k st.cbs.length)) { st with cbs := st.cbs ++ [f] }
  | .exec c (.start k), st => rec (.exec c (k st.nw)) (startWork c st)
  | .exec c (.flushSync k), st => let r := rec (.flush true) st; rec (.exec c (k (asUnit r.2))) r.1
  | .get c s, st =>
    match s with
    | .src i => if i < st.ns then (note c s st, .ok (.val (.prim (st.sval i)))) else (st, .error .missing)
    | .der d =>
      let r := rec (.update c d) st
      (note c s r.1, match r.2 with | .ok _ => readVal (r.1.ders d) | .error x => .error x)
    | .cnt _ => (st, .error .missing)
  | .update c d, st =>
    if ¬ d < st.nd then (st.setBad, .error .missing)
    else if d ∈ st.evals then (st.setBad, .error .selfRef)
    else
      let r := if (st.ders d).val.isNone then (push d st, .ok (.dirty true)) else rec (.check c (st.ders d).deps) (push d st)
      match r.2 with
      | .error x => (pop r.1, .error x)
      | .ok (.dirty true) => evalD rec c d r.1
      | .ok _ => (pop r.1, .ok .unit)
  | .check _ [], st => (st, .ok (.dirty false))
  | .check c (p :: ps), st =>
    match p.sig with
    | .der k => andThen (rec (.update c k) st) fun _ st =>
        if st.ver p.sig = p.ver then rec (.check c ps) st else (st, .ok (.dirty true))
    | _ => if st.ver p.sig = p.ver then rec (.check c ps) st else (st, .ok (.dirty true))
  | .runE c e, st =>
    let c1 : Ctx := { c with ae := some e }
    andThen (rec (.destroyL c1 (st.effs e).kids) (clearKids e st)) fun _ st =>
    andThen (rec (.tear c1 e) st) fun _ st =>
    if (st.effs e).dead then (st, .ok .unit) else rec (.runF c e) st
  | .runF c e, st =>
    let q := rec (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st)
    let st1 := endE e st.acc (st.effs e).running q.2 q.1
    match q.2 with
    | .error x => (st1, .error x)
    | .ok _ => if (st1.effs e).dead then rec (.tear c e) st1 else (st1, .ok .unit)
  | .mk c kind fn, st =>
    match validate c kind with
    | some x => (st, .error x)
    | none =>
      if c.der && decide (kind ≠ .root) then (st, .error .unmodelled)
      else if kind = .user then (newEff c kind fn st, .ok (.num st.ne))
      else
        let r := rec (.runF c st.ne) (newEff c kind fn st)
        match r.2 with
        | .ok _ => (r.1, .ok (.num st.ne))
        | .error x => andThen (rec (.destroy c st.ne) r.1) fun _ st => (st, .error x)
  | .destroy c e, st =>
    if (st.effs e).dead || !decide (e < st.ne) then (st, .ok .unit)
    else andThen (rec (.destroyL c (st.effs e).kids) (kill e st)) fun _ st => rec (.tear c e) st
  | .destroyL _ [], st => (st, .ok .unit)
  | .destroyL c (e :: es), st =>
    if (st.effs e).kind = .root then rec (.destroyL c es) st
    else andThen (rec (.destroy c e) st) fun _ st => rec (.destroyL c es) st
  | .tear c e, st =>
    match (st.effs e).td with
    | none => (st, .ok .unit)
    | some f =>
      let r := rec (.exec (ctxT c) (f .teardown)) (beginT e c.ae st)
      (r.1.emit (.leave (endOf r.2)), toOut (asUnit r.2))
  | .visit _ [], st => (st, .ok .unit)
  | .visit u (e :: es), st =>
    if (st.effs e).dead || (st.effs e).running || decide ((st.effs e).kind = .user) != u then rec (.visit u es) st
    else if (st.effs e).pending then andThen (rec (.runE .top e) st) fun _ st => rec (.visit u es) st
    else andThen (rec (.check .top (st.effs e).deps) st) fun o st =>
      match o with
      | .dirty true => andThen (rec (.runE .top e) st) fun _ st => rec (.visit u es) st
      | _ => rec (.visit u es) st
  | .loop, st =>
    andThen (rec (.visit false (order st)) st) fun _ st1 =>
    andThen (rec (.visit true (order st1)) st1) fun _ st2 =>
    if st2.wc = st.wc then (st2, .ok .unit) else rec .loop st2
  | .flush sync, st =>
    let r := rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))
    let st1 := { r.1 with armed := false }.emit (.leave (endOf r.2))
    match r.2 with
    | .ok _ => (st1, .ok .unit)
    | .error x => (st1.setBad, .error x)

/-- An operation with `n` free resources of the host. -/
def go : Nat → Task → St → Res
  | 0, _, st => (st.setBad, .error .overflow)
  | n + 1, t, st => body (go n) t st

/-- What the host does: it calls `p` (an event handler, the top level of a module), calls the registered callback `n`,
  settles the promise of work `w`, or performs the first microtask. -/
inductive Op where
  | run (p : Prog)
  | fire (n : Nat)
  | settle (w : Nat)
  | job

/-- The completion of an operation, for the log. -/
def outOf : Except Err Out → Option Err
  | .ok _ => none
  | .error x => some x

/-- The host calls code `p`. -/
def hostCall (n : Nat) (p : Prog) (st : St) : St :=
  let r := go n (.exec .top p) (st.emit (.enter .callback .plain))
  (r.1.emit (.leave (endOf r.2))).emit (.out (outOf r.2))

/-- One operation of the host. -/
def step (n : Nat) (o : Op) (st : St) : St :=
  match o with
  | .run p => hostCall n p st
  | .fire i => match st.cbs[i]? with
    | some f => hostCall n (bodyOf f .plain) st
    | none => st
  | .settle w => endWork w st
  | .job => match st.jobs with
    | [] => st
    | .flush :: js => let r := go n (.flush false) { st with jobs := js, armed := false }; r.1.emit (.out (outOf r.2))
    | .call f :: js => hostCall n (bodyOf f .plain) { st with jobs := js }

def steps (n : Nat) (os : List Op) (st : St) : St := os.foldl (fun st o => step n o st) st

/-- The initial state: nothing exists. -/
def init : St :=
  { sval := fun _ => .undef, ns := 0, ver := fun _ => 0, ders := fun _ => { fn := .prim .undef, owner := none }, nd := 0,
    maker := fun _ => none, effs := fun _ => {}, ne := 0, nr := 0, acc := [], evals := [],
    cval := fun _ => 0, opened := [], nw := 0, np := 0, jobs := [], cbs := [], armed := false, wc := 0, bad := false, log := [] }

/-- The states that the host can reach, with `n` free resources in each operation. -/
def Reach (n : Nat) (st : St) : Prop := ∃ os, st = steps n os init

/-- Performs microtasks until there are none, at most `m`. -/
def drain (n : Nat) : Nat → St → St
  | 0, st => st
  | m + 1, st => if st.jobs.isEmpty then st else drain n m (step n .job st)

end SvelteReactivity.Pkg05DerivedEffects07
