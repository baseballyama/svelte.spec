/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-06: `createSubscriber`
  (sec-createsubscriber-function) in programs with effects and deriveds.

  `Subscriber.lean` counts the reactions of one state record. Here the reactions are identified: an
  effect or a derived runs user code, records its dependencies with their versions, and owns the
  render effects of step 2.c. User code is a tree (`Code`) whose next step is any function of the
  results so far: it reads state, deriveds and variables that are not reactive, writes them, calls
  *subscribe* of any state record, calls functions (such as the *update* that `start` received and
  stored somewhere), and calls `untrack`. The start functions are such code too. `exec` runs code,
  `run` a program of code outside reactions, creations and destructions of effects, and flushes, and
  both append what happens to a trace (`Ev`). The command `create-subscriber` runs `run`.
  Code can also change the browser (`Host`, Pkg20StdlibReactivity07Host.lean); the command `create-subscriber` does not
  use that, the package 20-stdlib-reactivity-07 does.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-subscriber).
-/
import SvelteStdlib.Pkg20StdlibReactivity07Host

namespace SvelteStdlib
namespace Pkg20StdlibReactivity06

open Pkg20StdlibReactivity07 (Host HostOp)

/-- The variant of `svelte/reactivity` (sec-svelte-reactivity). -/
inductive Variant where
  | client
  | server
deriving DecidableEq, Repr

/-- An ECMAScript value. `update s` is the built-in function *update* of the state record `s`
    (sec-createsubscriber-function, step 2.c.i.1); `fn n` is a function of user code without parameters; `off ids` is a
    function that removes these registrations of the browser (sec-addmanagedlistener). -/
inductive Val where
  | undef
  | null
  | num (n : Nat)
  | str (s : String)
  | bool (b : Bool)
  | update (s : Nat)
  | fn (n : Nat)
  | off (ids : List Nat)
deriving DecidableEq, Repr

/-- IsCallable (ECMA-262). -/
def Val.callable : Val → Bool
  | .update _ | .fn _ | .off _ => true
  | _ => false

/-- An exception: `state_unsafe_mutation` (sec-checkmutation), `derived_references_self`
    (sec-executederived), a TypeError, the RangeError of a call stack that is too deep, or a value that
    user code throws. -/
inductive Err where
  | unsafeMutation
  | selfReference
  | typeError
  | overflow
  | thrown (n : Nat)
deriving DecidableEq, Repr

abbrev Res := Except Err Val

/-- A signal: [[VersionSource]] of the state record `s`, a state variable, a derived. -/
inductive Sig where
  | ver (s : Nat)
  | st (x : Nat)
  | der (d : Nat)
deriving DecidableEq, Repr

/-- A reaction (sec-reactivity-reactions): an effect or a derived. -/
inductive Rx where
  | eff (e : Nat)
  | der (d : Nat)
deriving DecidableEq, Repr

/-- User code: it returns or throws; it reads a state variable, a derived, or a variable that is not
    reactive; it writes a state variable or such a variable; it calls *subscribe* of the record `s`; it
    calls a value; it calls `untrack(b)`; it changes the browser, whose state before that the continuation gets. The continuation gets the result, so code can catch exceptions. -/
inductive Code where
  | ret (v : Val)
  | throw (e : Err)
  | state (x : Nat) (k : Val → Code)
  | write (x : Nat) (v : Val) (k : Res → Code)
  | derived (d : Nat) (k : Res → Code)
  | ext (x : Nat) (k : Val → Code)
  | assign (x : Nat) (v : Val) (k : Code)
  | subscribe (s : Nat) (k : Res → Code)
  | call (f : Val) (k : Res → Code)
  | untrack (b : Code) (k : Res → Code)
  | host (op : HostOp Val) (k : Host Val → Code)

/-- What does not change during a program: the variant; for each state record (sec-createsubscriber-function
    step 1) the function `start` that createSubscriber was called with, applied to its arguments; the deriveds, `nd` of
    them, each with the runes flag of its component and its function; the depth of the call stack; and
    the number of rounds that a flush may take (batch.depth-limit). -/
structure Env where
  variant : Variant
  start : Nat → List Val → Code
  nd : Nat
  der : Nat → Bool × Code
  depth : Nat
  limit : Nat

/-- A run in progress (sec-updatereaction): its reaction, the runes flag, [[Reads]] with
    [[ReadVersions]], and the deriveds of [[Reads]] (`noted`: step 1.c of sec-get adds a derived before its
    version is known). -/
structure Frame where
  rx : Rx
  runes : Bool
  reads : List (Sig × Nat)
  noted : List Nat
  start : Sig → Nat

/-- A derived (sec-reactivity-derived-records): value or error (none before the first evaluation),
    [[Version]], [[Deps]] and [[Connected]]. -/
structure DerR where
  val : Option Res
  ver : Nat
  deps : List (Sig × Nat)
  conn : Bool

/-- An effect (sec-reactivity-effect-records). -/
structure EffR where
  body : Code
  alive : Bool
  ran : Bool
  deps : List (Sig × Nat)

/-- The state of the agent.
    Of the state records: [[Count]], [[Stop]] and the version of [[VersionSource]] (its number of increments).
    `live` are the render effects of step 2.c with a teardown to run, each with the reaction that owns it and its
    record; `susp` those that a disconnected derived suspended (sec-suspendownedeffects); `tasks` the
    records whose teardown tasks (step 2.c.iii.1) are queued. Then the state variables with their versions, the
    deriveds, the effects, the runs in progress (ActiveReaction is that of the first), Untracking, and the
    variables that are not reactive, and the browser. -/
structure Core where
  count : Nat → Nat
  stop : Nat → Option Val
  sver : Nat → Nat
  live : List (Rx × Nat)
  susp : List (Nat × Nat)
  tasks : List Nat
  vars : Nat → Val × Nat
  ders : Nat → DerR
  effs : List EffR
  frames : List Frame
  untracking : Bool
  exts : Nat → Val
  host : Host Val

/-- What happens. `subscribed` and `updated` are calls of *subscribe* and *update*, with the state before and after
    the call; `inner` is what happened during the call. `started` is a call of a start function, with its arguments;
    `released` is step 2.c.iii.1.b, with the function that was called; `called n` a call of `fn n`;
    `hosted` an operation of the browser, with the state before it. -/
inductive Ev where
  | began (x : Rx)
  | ended (x : Rx) (r : Res)
  | subscribed (pre : Core) (s : Nat) (inner : List Ev) (r : Res) (post : Core)
  | started (s : Nat) (args : List Val) (inner : List Ev) (r : Res)
  | updated (pre : Core) (s : Nat) (r : Res) (post : Core)
  | released (s : Nat) (f : Option Val)
  | wrote (x : Nat)
  | called (n : Nat)
  | overflow
  | acted (r : Res)
  | destroyed (e : Nat)
  | hosted (pre : Core) (op : HostOp Val)

structure St where
  c : Core
  tr : List Ev

/-- Code that has been started: it completes and changes the state. -/
abbrev Act := St → Res × St

def St.emit (w : St) (ev : Ev) : St := { w with tr := w.tr ++ [ev] }
def St.on (w : St) (g : Core → Core) : St := { w with c := g w.c }

/-- A function with one value replaced. -/
def put {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

/-! ### The primitives of the reactivity model -/

/-- [[Version]] of a signal. -/
def Core.verOf (c : Core) : Sig → Nat
  | .ver s => c.sver s
  | .st x => (c.vars x).2
  | .der d => (c.ders d).ver

/-- The reaction that a read is tracked for: ActiveReaction if IsTrackingContext() (sec-istrackingcontext) is
    true, none otherwise. -/
def Core.active (c : Core) : Option Rx := if c.untracking then none else c.frames.head?.map (·.rx)

def Core.running (c : Core) (x : Rx) : Bool := (c.frames.map (·.rx)).contains x

/-- AddDependency (sec-adddependency) with step 4 of Get (sec-get): the first read of a signal in a run is
    recorded with the version that it saw. -/
def Frame.read (f : Frame) (x : Sig) (v : Nat) : Frame :=
  if x ∈ f.reads.map (·.1) then f else { f with reads := f.reads ++ [(x, v)] }

/-- A change of the record of the run of ActiveReaction. -/
def onTop (g : Frame → Frame) : List Frame → List Frame
  | [] => []
  | f :: fs => g f :: fs

/-- The dependency that Get(x) records; none in untracked contexts. -/
def Core.record (c : Core) (x : Sig) : Core :=
  if c.untracking then c else { c with frames := onTop (·.read x (c.verOf x)) c.frames }

/-- Step 1.c of Get for a derived, before it is brought up to date. -/
def Core.note (c : Core) (d : Nat) : Core :=
  if c.untracking then c else { c with frames := onTop (fun f => { f with noted := d :: f.noted }) c.frames }

/-- The condition of steps 1 to 4 of CheckMutation (sec-checkmutation) for a source that no run owns. -/
def Core.blocked (c : Core) : Bool :=
  match c.frames with
  | ⟨.der _, true, _, _, _⟩ :: _ => !c.untracking
  | _ => false

/-- IncrementSource of [[VersionSource]] (sec-incrementsource). -/
def Core.bump (c : Core) (s : Nat) : Core := { c with sver := put c.sver s (c.sver s + 1) }

/-- Set (sec-set) of a state variable. -/
def write (x : Nat) (v : Val) : Act := fun w =>
  if w.c.blocked then (.error .unsafeMutation, w)
  else if (w.c.vars x).1 = v then (.ok v, w)
  else (.ok v, (w.on fun c => { c with vars := put c.vars x (v, (c.vars x).2 + 1) }).emit (.wrote x))

/-- The steps of *update* (sec-createsubscriber-function, step 2.c.i.1). -/
def update (s : Nat) : Act := fun w =>
  if w.c.blocked then (.error .unsafeMutation, w.emit (.updated w.c s (.error .unsafeMutation) w.c))
  else (.ok .undef, (w.on (·.bump s)).emit (.updated w.c s (.ok .undef) (w.c.bump s)))

/-- An operation of the browser. -/
def St.browser (w : St) (op : HostOp Val) : St :=
  (w.on fun c => { c with host := op.apply c.host }).emit (.hosted w.c op)

/-- Call(f, undefined). -/
def callVal : Val → Act
  | .update s => update s
  | .fn n => fun w => (.ok .undef, w.emit (.called n))
  | .off ids => fun w => (.ok .undef, w.browser (.remove ids))
  | _ => fun w => (.error .typeError, w)

/-! ### Owned render effects and connection -/

/-- The records of the render effects that a reaction owns. -/
def Core.owned (c : Core) (x : Rx) : List Nat := (c.live.filter (·.1 = x)).map (·.2)

/-- The render effects of a reaction are destroyed (step 3 of sec-runeffect, step 5 of sec-executederived,
    sec-destroyeffect): each of their teardowns queues its task. The teardown of a suspended one does
    nothing. -/
def Core.dropOwned (c : Core) (x : Rx) : Core :=
  { c with live := c.live.filter (·.1 ≠ x), tasks := c.tasks ++ c.owned x, susp := c.susp.filter (Rx.der ·.1 ≠ x) }

/-- The deriveds among signals. -/
def derDeps (l : List (Sig × Nat)) : List Nat := l.filterMap fun p => match p.1 with | .der d => some d | _ => none

/-- The deriveds that an effect depends on or that a run in progress has read. -/
def Core.roots (c : Core) : List Nat :=
  c.effs.flatMap (fun e => if e.alive then derDeps e.deps else []) ++ c.frames.flatMap (fun f => derDeps f.reads ++ f.noted)

def Core.reach (c : Core) : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => Core.reach c n ((l ++ l.flatMap fun d => derDeps (c.ders d).deps).eraseDups)

def Core.setConn (c : Core) (d : Nat) (b : Bool) : Core := { c with ders := put c.ders d { c.ders d with conn := b } }

/-- The disconnection of a derived (step 2 of sec-removereaction) with SuspendOwnedEffects
    (sec-suspendownedeffects). -/
def Core.disconnect (c : Core) (d : Nat) : Core :=
  { (c.setConn d false) with
    live := c.live.filter (·.1 ≠ .der d), tasks := c.tasks ++ c.owned (.der d),
    susp := c.susp ++ (c.owned (.der d)).map (d, ·) }

/-- RemoveReaction (sec-removereaction) in closed form: every connected derived that no effect and no run in progress reaches
    is disconnected. -/
def Core.settle (E : Env) (c : Core) : Core :=
  let l := c.reach E.nd c.roots
  (List.range E.nd).foldl (fun c d => if (c.ders d).conn && !l.contains d then c.disconnect d else c) c

/-- The new render effect of `x` has run step 2.c.ii. -/
def Core.attach (c : Core) (x : Rx) (s : Nat) : Core :=
  { c with count := put c.count s (c.count s + 1), live := c.live ++ [(x, s)] }

/-- [[Stop]] is the result of `start` if that is a function. (Another result is ignored, see the
    simplifications.) -/
def Core.setStop (c : Core) (s : Nat) (v : Val) : Core :=
  { c with stop := put c.stop s (if v.callable then some v else none) }

/-! ### Runs -/

/-- The start of a run (steps 1 to 4 of sec-updatereaction) after the owned effects were destroyed. -/
def St.push (w : St) (x : Rx) (runes : Bool) : St :=
  (w.on fun c => { c with frames := ⟨x, runes, [], [], c.verOf⟩ :: c.frames, untracking := false }).emit (.began x)

/-- Step 2 of SetDerivedValue (sec-setderivedvalue): whether the value stays. -/
def same : Option Res → Res → Bool
  | some (.ok a), .ok b => a = b
  | _, _ => false

/-- The end of an evaluation of a derived: CommitDependencies (sec-commitdependencies) and SetDerivedValue
    (sec-setderivedvalue). The version of a dependency is the one that it has at the end: an *update* during
    the evaluation does not make the derived evaluate again (lib.reactivity.subscriber.update). -/
def Core.commitDer (c : Core) (d : Nat) (r : Res) (u : Bool) : Core :=
  match c.frames with
  | [] => c
  | f :: fs =>
    let D := c.ders d
    { c with
      ders := put c.ders d ⟨some r, if same D.val r then D.ver else D.ver + 1, f.reads.map fun p => (p.1, c.verOf p.1), D.conn⟩
      frames := fs, untracking := u }

/-- The version that an effect records for a dependency: for a derived the one that the first read saw, for a source the
    one that it had when the run started. -/
def Frame.seen (f : Frame) (p : Sig × Nat) : Sig × Nat :=
  (p.1, match p.1 with | .der _ => p.2 | x => min (f.start x) p.2)

/-- The end of a run of an effect: CommitDependencies (sec-commitdependencies) and step 7.d of sec-updatereaction with
    ScheduleSelfInvalidation (sec-scheduleselfinvalidation). An effect that reads a source which was written
    during the run, before or after the read, is dirty; one that depends on it only through a derived is dirty if the derived changed
    after its first read (reactivity.set.self-invalidation). The versions of `Frame.seen` say so. -/
def Core.commitEff (c : Core) (e : Nat) (u : Bool) : Core :=
  match c.frames with
  | [] => c
  | f :: fs => { c with effs := c.effs.modify e fun x => { x with ran := true, deps := f.reads.map f.seen }, frames := fs, untracking := u }

/-- The operations with a smaller depth of the call stack: a call of a function of user code, UpdateDerived, and
    Reconnect. -/
structure Lvl where
  call : Code → Act
  refresh : Nat → St → St
  connect : Nat → Act

/-- An action for each element of a list, until one throws. -/
def each {α : Type} (g : α → Act) : List α → Act
  | [], w => (.ok .undef, w)
  | a :: l, w => match g a w with
    | (.ok _, w) => each g l w
    | (.error e, w) => (.error e, w)

/-- A run of effectFn (steps 2.c.i and 2.c.ii) in the render effect that `x` owns: `start` is called with the argument
    *update* in Untrack (sec-untrack). If it throws, CreateEffect destroys the render effect, which has no
    teardown yet. -/
def effectFn (E : Env) (L : Lvl) (x : Rx) (s : Nat) : Act := fun w =>
  if w.c.count s = 0 then
    let r := L.call (E.start s [.update s]) (w.on ({ · with untracking := true }))
    let w' := (r.2.on ({ · with untracking := w.c.untracking })).emit
      (.started s [.update s] (r.2.tr.drop w.tr.length) r.1)
    match r.1 with
    | .error e => (.error e, w')
    | .ok v => (.ok .undef, w'.on fun c => (c.setStop s v).attach x s)
  else (.ok .undef, w.on (·.attach x s))

/-- The function *subscribe* of the record `s` (sec-createsubscriber-function, step 2). In the server variant it does
    nothing. -/
def subscribe (E : Env) (L : Lvl) (s : Nat) : Act := fun w =>
  match E.variant, w.c.active with
  | .client, some x => effectFn E L x s (w.on (·.record (.ver s)))
  | _, _ => (.ok .undef, w)

/-- UpdateDerived (sec-updatederived) of a signal: nothing happens for a source. -/
def bring (L : Lvl) : Sig → St → St
  | .der d, w => L.refresh d w
  | _, w => w

/-- Step 4 of IsDirty (sec-isdirty): the dependencies in order, each derived after it was brought up to date, until
    one has another version than the recorded one. -/
def checkDeps (L : Lvl) : List (Sig × Nat) → St → Bool × St
  | [], w => (false, w)
  | (x, v) :: l, w =>
    if (bring L x w).c.verOf x = v then checkDeps L l (bring L x w) else (true, bring L x w)

/-- ExecuteDerived (sec-executederived) for a derived without an owner. -/
def evaluate (E : Env) (L : Lvl) (d : Nat) (w : St) : St :=
  let r := L.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)
  ((r.2.on (·.commitDer d r.1 w.c.untracking)).emit (.ended (.der d) r.1)).on (·.settle E)

/-- UpdateDerived (sec-updatederived). A derived that is being evaluated is left alone. -/
def refresh (E : Env) (L : Lvl) (d : Nat) (w : St) : St :=
  if w.c.running (.der d) then w
  else match (w.c.ders d).val with
    | none => evaluate E L d w
    | some _ =>
      let r := checkDeps L (w.c.ders d).deps w
      if r.1 then evaluate E L d r.2 else r.2

/-- Reconnect (sec-reconnect) with ResumeOwnedEffects (sec-resumeownedeffects): the suspended render effects run
    again, then the deriveds that this one depends on are connected. The server has no connection. -/
def connect (E : Env) (L : Lvl) (d : Nat) : Act := fun w =>
  if E.variant = .server then (.ok .undef, w) else
  let ss := (w.c.susp.filter (·.1 = d)).map (·.2)
  match each (effectFn E L (.der d)) ss (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }) with
  | (.error e, w) => (.error e, w)
  | (.ok _, w) => each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else L.connect d w) (derDeps (w.c.ders d).deps) w

/-- Whether the reaction that reads is connected (step 3.a of sec-get). -/
def Core.readerConnected (c : Core) : Bool :=
  match c.active with
  | some (.eff _) => true
  | some (.der d) => (c.ders d).conn
  | none => false

/-- Get (sec-get) of a derived. -/
def getDerived (L : Lvl) (d : Nat) : Act := fun w =>
  if w.c.running (.der d) then (.error .selfReference, w.on (·.record (.der d)))
  else
    let should := w.c.readerConnected && !(w.c.ders d).conn
    let hadRun := (w.c.ders d).val.isSome
    let w := L.refresh d (w.on fun c => if should then (c.note d).setConn d true else c.note d)
    let r := if should && hadRun then L.connect d w else (.ok .undef, w)
    let w := r.2.on (·.record (.der d))
    match r.1 with
    | .error e => (.error e, w)
    | .ok _ => ((w.c.ders d).val.getD (.ok .undef), w)

/-- The execution of user code. -/
def exec (E : Env) (L : Lvl) : Code → Act
  | .ret v, w => (.ok v, w)
  | .throw e, w => (.error e, w)
  | .state x k, w => exec E L (k (w.c.vars x).1) (w.on (·.record (.st x)))
  | .write x v k, w => let r := write x v w; exec E L (k r.1) r.2
  | .derived d k, w => let r := getDerived L d w; exec E L (k r.1) r.2
  | .ext x k, w => exec E L (k (w.c.exts x)) w
  | .assign x v k, w => exec E L k (w.on fun c => { c with exts := put c.exts x v })
  | .subscribe s k, w =>
    let r := subscribe E L s w
    exec E L (k r.1) (r.2.emit (.subscribed w.c s (r.2.tr.drop w.tr.length) r.1 r.2.c))
  | .call f k, w => let r := callVal f w; exec E L (k r.1) r.2
  | .untrack b k, w =>
    let r := exec E L b (w.on ({ · with untracking := true }))
    exec E L (k r.1) (r.2.on ({ · with untracking := w.c.untracking }))
  | .host op k, w => exec E L (k w.c.host) (w.browser op)

/-- The operations at each depth. When the call stack is full, a call throws a RangeError. -/
def lvl (E : Env) : Nat → Lvl
  | 0 => { call := fun _ w => (.error .overflow, w.emit .overflow),
           refresh := fun _ w => w.emit .overflow,
           connect := fun _ w => (.error .overflow, w.emit .overflow) }
  | n + 1 => { call := exec E (lvl E n), refresh := refresh E (lvl E n), connect := connect E (lvl E n) }

/-! ### Effects, tasks, flushes -/

/-- RunEffect (sec-runeffect) of an effect. An effect function catches its exceptions, so the result is only logged. -/
def runEff (E : Env) (e : Nat) (b : Code) (w : St) : St :=
  let r := (lvl E E.depth).call b ((w.on (·.dropOwned (.eff e))).push (.eff e) true)
  ((r.2.on (·.commitEff e w.c.untracking)).emit (.ended (.eff e) r.1)).on (·.settle E)

/-- The turn of an effect in a flush: it runs if it has not run yet or is dirty (sec-isdirty). -/
def visit (E : Env) (w : St) (e : Nat) : St :=
  match w.c.effs[e]? with
  | none => w
  | some x =>
    if x.alive then
      if x.ran then
        let r := checkDeps (lvl E E.depth) x.deps w
        if r.1 then runEff E e x.body r.2 else r.2
      else runEff E e x.body w
    else w

/-- One round over the effects. -/
def pass (E : Env) (w : St) : St := (List.range w.c.effs.length).foldl (visit E) w

/-- The first queued task (sec-createsubscriber-function, step 2.c.iii.1). -/
def runTask (w : St) : St :=
  match w.c.tasks with
  | [] => w
  | s :: ts =>
    let w := w.on fun c => { c with tasks := ts, count := put c.count s (c.count s - 1) }
    if w.c.count s = 0 then
      let f := w.c.stop s
      let w := match f with
        | some f => (callVal f w).2
        | none => w
      (w.on fun c => { c with stop := put c.stop s none }.bump s).emit (.released s f)
    else w

def runTasks : Nat → St → St
  | 0, w => w
  | n + 1, w => runTasks n (runTask w)

/-- Flush() (sec-flush): the queued tasks and a round over the effects, until nothing happens. The Boolean is false if this takes
    more than the given number of rounds (`effect_update_depth_exceeded`). -/
def flush (E : Env) : Nat → St → Bool × St
  | 0, w => (false, w)
  | n + 1, w =>
    let w1 := runTasks w.c.tasks.length w
    let w2 := pass E w1
    if w2.tr.length = w1.tr.length ∧ w2.c.tasks = [] then (true, w2) else flush E n w2

/-- A statement of a program: code outside every reaction (an event handler); the creation of an effect with
    this function (in an effect root of its own); the destruction of an effect; `flushSync()`. -/
inductive Stmt where
  | act (b : Code)
  | effect (b : Code)
  | destroy (e : Nat)
  | flush

/-- A statement. No effect runs on the server (sec-reactivity-server). -/
def step (E : Env) (w : St) : Stmt → St
  | .act b => let r := (lvl E E.depth).call b w; r.2.emit (.acted r.1)
  | .effect b => w.on fun c => { c with effs := c.effs ++ [⟨b, true, false, []⟩] }
  | .destroy e => (w.on fun c => ({ c.dropOwned (.eff e) with effs := c.effs.modify e fun x => { x with alive := false } }.settle E)).emit (.destroyed e)
  | .flush => match E.variant with
    | .client => (flush E E.limit w).2
    | .server => w

/-- The state before a program. -/
def init : St :=
  ⟨{ count := fun _ => 0, stop := fun _ => none, sver := fun _ => 0, live := [], susp := [], tasks := [],
     vars := fun _ => (.num 0, 0), ders := fun _ => ⟨none, 0, [], false⟩, effs := [], frames := [], untracking := false,
     exts := fun _ => .undef, host := .empty .undef }, []⟩

/-- A program. -/
def run (E : Env) (p : List Stmt) : St := p.foldl (step E) init

end Pkg20StdlibReactivity06
end SvelteStdlib
