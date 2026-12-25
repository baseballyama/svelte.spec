/-
  Annex D.1, package 07-reactivity-04: a machine for exceptions, error boundaries and the round limit.

  `goB` runs the operations of sec-reactivity-errors and of the flush with the state and the elementary
  operations of `MachineEffects.lean` (`XM.readE`, `XM.wr`, `XM.asgE`, `XM.startRun`, `XM.commitRun`,
  `XM.markDead`, ...), so with sources, deriveds that hold values or errors, and a tree of effects that the
  runs of the effects build. It adds to `XM.go`:

  * exceptions as values (`Err`), thrown by functions of effects, by teardowns and by `onerror`, which a
    function can catch around the creation of an effect, a call of `flushSync()` or of the function that
    `$effect.root` returned;
  * error boundaries (`BKind.boundary`), HandleError, InvokeErrorBoundary and BoundaryHandleError, and the
    boundary tasks that call `onerror` and render the `failed` snippet;
  * FlushBatch with the rounds of step 5 of ProcessBatch: a traversal in tree order, then the user
    effects, and the round limit and the hard limit of step 5.a;
  * Flush, which runs the boundary tasks and flushes until nothing is pending;
  * partiality: the machine has fuel and gives `none` when it runs out of it. `Ev` (an evaluation that
    ends, for some fuel) does not depend on the fuel.

  Simplifications: no `getAbortSignal()`, no block effects other than boundaries (which never re-run), no
  paused effect, no `reset` and no `transformError`, no teardown view (a teardown only writes and throws),
  and the effects that a write of the traversal invalidates run in the next traversal of the same batch.
  [[Scheduled]] has an effect once: an effect that becomes dirty while it is maybe-dirty and scheduled keeps
  its place, where sec-scheduleeffect appends it again. The most recently scheduled effect is the last one
  (`round_last`, `schedule_last`). The microtask flush performs FlushBatch only: the boundary tasks run in the next
  `flushSync()` or `tick()`.

  Clause references: sec-reactivity-errors, sec-handleerror, sec-invokeerrorboundary,
  sec-boundaryhandleerror, sec-boundaryhandleerrornow, sec-boundaryfail, sec-createboundary, sec-createeffect,
  sec-runeffect, sec-updatereaction, sec-runteardown, sec-destroyeffect, sec-destroyeffectchildren,
  sec-flushbatch, sec-processbatch, sec-traverseeffecttree, sec-runusereffects, sec-flush, sec-tick,
  sec-microtask-flush.
-/
import SvelteReactivity.MachineUnifyRootRuns
import SvelteReactivity.MachineUnifyFuel

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM

/-- An exception: one that user code throws (also the error that a derived holds), or the runtime error
  `effect_update_depth_exceeded` (step 5.a.i of sec-processbatch, req batch.depth-exceeded). -/
inductive Err (X : Type) where
  | user (x : X)
  | depth
  deriving DecidableEq, Repr

/-- [[Kind]] of an effect (sec-reactivity-effect-kinds): `user`; `sync`, an effect that runs when it is
  created and re-runs (`pre`, `render`); `root`; `branch`; and `boundary`, the effect of an error boundary
  (sec-createboundary) together with the branch of its content. -/
inductive BKind where
  | user
  | sync
  | root
  | branch
  | boundary
  deriving DecidableEq, Repr

/-- The function [[Fn]] of an effect (sec-reactivity-effect-records). `ret td tx` returns: `td` is the
  teardown (the writes that it makes, or none) and `tx` what the teardown throws after them (step 5 of
  sec-runteardown). `spawn`, `destroy` and `flush` continue with the exception that the operation threw, if
  any, so a function can catch it or let it propagate; `spawn` continues with the number of the new
  effect. -/
inductive BP (V X : Type) where
  | ret (td : Option (List (Nat × V))) (tx : Option X)
  | throw (x : Err X)
  | read (s : Sig) (k : Except X V → BP V X)
  | readU (s : Sig) (k : Except X V → BP V X)
  | write (i : Nat) (v : V) (next : BP V X)
  | assign (d : Nat) (v : V) (next : BP V X)
  | spawn (t : Nat) (k : Except (Err X) Nat → BP V X)
  | destroy (e : Nat) (k : Option (Err X) → BP V X)
  | flush (k : Option (Err X) → BP V X)

/-- The properties of an error boundary (sec-svelte-boundary): `onerror`, which makes writes and may throw,
  and the template of the effects of the `failed` snippet. -/
structure Handler (V X : Type) where
  onerror : Option (Err X → List (Nat × V) × Option (Err X))
  failed : Option Nat

/-- Whether a boundary is able to handle errors (step 1 of sec-boundaryhandleerror). -/
def Handler.able {V X : Type} (h : Handler V X) : Bool := h.onerror.isSome || h.failed.isSome

/-- The static part of the machine: the graph of sources and deriveds, and for each template of effect its
  kind, its function and, for a boundary, its properties; `limit` is the round limit and `hard` the hard
  limit (step 5.a of sec-processbatch, req batch.depth-limit). -/
structure BG (V X R : Type) where
  x : XGraph V X R
  kind : Nat → BKind
  prog : Nat → BP V X
  handler : Nat → Handler V X := fun _ => ⟨none, none⟩
  limit : Nat
  hard : Nat

/-- The kinds of `MachineEffects.lean`: a branch and a boundary run with ActiveReaction null, as a root
  effect (step 3 of sec-updatereaction), so they record no dependency. -/
def BKind.toE : BKind → EKind
  | .user => .user
  | .sync => .sync
  | _ => .root

/-- The graph for the elementary operations of `MachineEffects.lean`, none of which reads `prog`. -/
def BG.mg {V X R : Type} (g : BG V X R) : MG V X R :=
  { x := g.x, kind := fun t => (g.kind t).toE, prog := fun _ => .done none, limit := g.limit }

/-- The events of the machine, in order (instrumentation, which no operation reads):
  * `run e`: the function of effect `e` is called;
  * `td e`: the teardown of `e` is called;
  * `pass b x`: InvokeErrorBoundary passes `x` to boundary `b` (step 2.a.ii of sec-invokeerrorboundary);
  * `onerror b x`: the boundary task calls `onerror` (step 4.a of sec-boundaryfail);
  * `batch`: a FlushBatch starts while no other is in progress;
  * `round`: a round of step 5 of sec-processbatch starts;
  * `exceeded`: that round creates `effect_update_depth_exceeded` (step 5.a.i);
  * `dropped`: a flush ends with an exception and drops its batch (step 3.b of sec-flushbatch). -/
inductive BE (X : Type) where
  | run (e : Nat)
  | td (e : Nat)
  | pass (b : Nat) (x : Err X)
  | onerror (b : Nat) (x : Err X)
  | batch
  | round
  | exceeded
  | dropped
  deriving DecidableEq, Repr

/-- The state: that of `MachineEffects.lean` (whose `exc` stays false here), the exception that propagates
  (`err`), what [[Teardown]] of each effect throws (`tx`), the effects whose destruction has started
  (`dying`), the boundary tasks queued (`tasks`), and the events. -/
structure BS (V X R : Type) where
  m : MS V X R
  err : Option (Err X)
  tx : Nat → Option X
  dying : Nat → Bool
  tasks : List (Nat × Err X)
  log : List (BE X)

variable {V X R : Type}

/-- The initial state. -/
def BS.init (vals : Nat → V) : BS V X R := ⟨MS.init vals, none, fun _ => none, fun _ => false, [], []⟩

/-- An operation on the state of `MachineEffects.lean`. -/
def BS.up (st : BS V X R) (f : MS V X R → MS V X R) : BS V X R := { st with m := f st.m }

/-- An event. -/
def BS.emit (st : BS V X R) (e : BE X) : BS V X R := { st with log := st.log ++ [e] }

/-- The exception that propagates. -/
def BS.throwing (st : BS V X R) (x : Option (Err X)) : BS V X R := { st with err := x }

/-- [[Kind]] of effect `e`. -/
def kindOf (g : BG V X R) (st : MS V X R) (e : Nat) : Option BKind := (st.effs e).map (fun r => g.kind r.t)

/-- Whether `a` is the effect of an error boundary that is neither destroyed nor being destroyed (step 2.a
  of sec-invokeerrorboundary). -/
def liveB (g : BG V X R) (st : BS V X R) (a : Nat) : Bool :=
  match st.m.effs a with
  | some r => g.kind r.t == .boundary && !r.dead && !st.dying a
  | none => false

/-- The preorder (tree order, sec-reactivity-effect-records) of the trees rooted at `es`, to depth `n`. -/
def preorder (st : MS V X R) : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, e :: es =>
    e :: (preorder st n (match st.effs e with | some r => r.kids | none => []) ++ preorder st n es)

/-- The effects without a [[Parent]], in the order of creation: the roots of the independent trees. Their
  relative order is implementation-defined (sec-resolveroots). -/
def tops (st : MS V X R) : List Nat :=
  (List.range st.next).filter (fun e => match st.effs e with | some r => r.parent.isNone | none => false)

/-- The effects of `l` in tree order; those outside the trees come last. -/
def ordered (st : MS V X R) (l : List Nat) : List Nat :=
  let p := preorder st (2 * st.next + 1) (tops st)
  p.filter (fun e => l.contains e) ++ l.filter (fun e => !p.contains e)

/-- The new effect of CreateEffect (steps 1 and 2 of sec-createeffect), with [[Parent]] `par`. -/
def createP (par : Option Nat) (t : Nat) (st : MS V X R) : MS V X R :=
  { st with effs := oset st.effs st.next ⟨t, par, [], [], false, false, false, none, 0, false⟩, next := st.next + 1,
            ev := st.ev ++ [MEv.create st.next t par] }

/-- Step 6.a of CreateEffect: effect `c` is appended to the [[Children]] of its [[Parent]]. -/
def attachB (c : Nat) (st : MS V X R) : MS V X R :=
  match st.effs c with
  | some r => attach r.parent c st
  | none => st

/-- The end of a run that throws (step 8 of sec-updatereaction): `XM.abruptRun`; the exception is `err`. -/
def popRun (st : MS V X R) : MS V X R := { abruptRun st with exc := false }

/-- The tasks of the machine. -/
inductive T (V X : Type) where
  /-- InvokeErrorBoundary(x, a) (sec-invokeerrorboundary). -/
  | invoke (x : Err X) (a : Option Nat)
  /-- Step 2 of sec-invokeerrorboundary from effect `a` on. -/
  | up (x : Err X) (a : Option Nat)
  /-- BoundaryHandleError(b, x) (sec-boundaryhandleerror). -/
  | handle (b : Nat) (x : Err X)
  /-- RunTeardown(e) (sec-runteardown). -/
  | tear (e : Nat)
  /-- Step 2 of DestroyEffectChildren (sec-destroyeffectchildren) for the children `cs`. -/
  | kids (cs : List Nat)
  /-- DestroyEffect(e) (sec-destroyeffect). -/
  | destroy (e : Nat)
  /-- RunEffect(e) (sec-runeffect). -/
  | run (e : Nat)
  /-- The rest of the function of the run in progress, and the end of UpdateReaction and RunEffect. -/
  | exec (p : BP V X)
  /-- CreateEffect (sec-createeffect) of template `t` with ActiveEffect `par`. -/
  | spawn (par : Option Nat) (t : Nat)
  /-- The visits of a traversal or of RunUserEffects to `es`; `fs` are the lists of the enclosing ones. -/
  | visits (es : List Nat) (fs : List (List Nat))
  /-- A round (steps 5.b to 5.d and 9 of sec-processbatch). -/
  | round
  /-- The loop of FlushBatch (sec-flushbatch, step 5 of sec-processbatch). -/
  | flush
  /-- The boundary tasks (step 4.a of sec-flush). -/
  | tasks
  /-- Flush() (sec-flush): `flushSync()`. -/
  | sync

/-- One step of a task: it ends in a state, or it performs another task from a state and goes on from the
  state in which that task ends. So the tasks that a task performs are part of its definition (`calls`,
  `Pkg07Reactivity04Base.lean`). -/
inductive Pr (V X R : Type) where
  | done (s : BS V X R)
  | call (t : T V X) (st : BS V X R) (k : BS V X R → Pr V X R)

/-- Performs a task. -/
def perform (t : T V X) (st : BS V X R) : Pr V X R := .call t st .done

/-- `p`, then `f` with its state: an exception does not stop the sequence. -/
def Pr.bind : Pr V X R → (BS V X R → Pr V X R) → Pr V X R
  | .done s, f => f s
  | .call t st k, f => .call t st (fun s => (k s).bind f)

/-- `? p`, then `f`: if an exception propagates, the operation ends with it. -/
def Pr.seqE (p : Pr V X R) (f : BS V X R → Pr V X R) : Pr V X R :=
  p.bind (fun s => if s.err.isSome then .done s else f s)

/-- The result of a step when `rec` gives the results of the tasks that it performs. -/
def Pr.interp (rec : T V X → BS V X R → Option (BS V X R)) : Pr V X R → Option (BS V X R)
  | .done s => some s
  | .call t st k => (rec t st).bind (fun s => (k s).interp rec)

section ops
variable [Inhabited V] [DecidableEq V] (g : BG V X R)

/-- The children of `e` (empty if there is no such effect). -/
def kidsOf (st : MS V X R) (e : Nat) : List Nat := match st.effs e with | some r => r.kids | none => []

/-- [[Parent]] of `e`. -/
def parentOf (st : MS V X R) (e : Nat) : Option Nat := (st.effs e).bind (·.parent)

/-- Whether the function of `e` has been run to its end: [[HasRun]], which HandleError and InvokeErrorBoundary
  read for effects other than user effects (`ER.ran`; the first run of such an effect either completes or
  the effect is destroyed; for a boundary whose content throws, see `setRan`). -/
def ranB (st : MS V X R) (e : Nat) : Bool := match st.effs e with | some r => r.ran | none => false

/-- [[HasRun]] of boundary `e`: the exception of the first creation of its content is handled inside the first
  run of the boundary's effect (step 3 of sec-createboundary), so [[HasRun]] is false until the boundary has
  taken the exception, and becomes true then. -/
def setRan (e : Nat) (b : Bool) (st : MS V X R) : MS V X R :=
  match st.effs e with
  | some r => { st with effs := oset st.effs e { r with ran := b } }
  | none => st

/-- The end of a flush by an exception (step 3.b of sec-flushbatch): the batch is dropped, its effects keep
  their status. -/
def dropB (fs : List (List Nat)) (st : BS V X R) : BS V X R :=
  { st with m := { st.m with sched := [], frames := fs, bopen := false }, log := st.log ++ [.dropped] }

/-- The start of a round: the counter is incremented (step 5.a of sec-processbatch). -/
def tick (st : BS V X R) : BS V X R :=
  { st with m := { st.m with count := st.m.count + 1 }, log := st.log ++ [.round] }

/-- FlushBatch, when no other is in progress, starts with the counter 0 (step 4 of sec-flushbatch: the
  previous one has set it to 0). -/
def startBatch (st : BS V X R) : BS V X R := if st.m.frames = [] then st.emit .batch else st

/-- Step 4 of FlushBatch: the counter becomes 0 if no other FlushBatch is in progress. -/
def endBatch (st : BS V X R) : BS V X R :=
  if st.m.frames = [] then st.up (fun m => { m with count := 0 }) else st

/-- The effects that a round visits: those scheduled, and those of the enclosing rounds that its traversal
  reaches (`XM.pullE`), in tree order. -/
def visitList (st : MS V X R) : List Nat := ordered st (st.sched ++ pullE g.mg st)

/-- Whether `e` is a user effect. -/
def isUser (st : MS V X R) (e : Nat) : Bool := kindOf g st e == some .user

/-- One step of the machine. When the traversal of a round has scheduled effects, the user effects that it
  collected go back to [[Scheduled]] (step 5.d of sec-processbatch). They are put before the others: the order
  of [[Scheduled]] only matters for the effect scheduled last (step 5.a.iii), and step 5.d is no
  ScheduleEffect (`round_last`, `schedule_last`). -/
def stepB : T V X → BS V X R → Pr V X R
  | .invoke x a, st =>
    match a with
    | none => perform (.up x none) st
    | some e => if st.m.dead e then .done st else perform (.up x (some e)) st
  | .up x a, st =>
    match a with
    | none => .done (st.throwing (some x))
    | some e =>
      if liveB g st e then
        if ranB st.m e then
          Pr.bind (perform (.handle e x) st) (fun s => match s.err with
            | none => .done s
            | some y => perform (.up y (parentOf s.m e)) (s.throwing none))
        else .done (st.throwing (some x))
      else perform (.up x (parentOf st.m e)) st
  | .handle b x, st =>
    let st1 := st.emit (.pass b x)
    if (match st.m.effs b with | some r => (g.handler r.t).able | none => false) then
      Pr.seqE (perform (.kids (kidsOf st.m b)) (st1.up (clearKids b))) (fun s => .done { s with tasks := s.tasks ++ [(b, x)] })
    else .done (st1.throwing (some x))
  | .tear e, st =>
    match st.m.effs e with
    | none => .done st
    | some r =>
      if r.td.isSome then
        let st1 := (st.up (teardownE g.mg e)).emit (.td e)
        match st.tx e with
        | some x => perform (.invoke (.user x) r.parent) st1
        | none => .done st1
      else .done st
  | .kids cs, st =>
    match cs with
    | [] => .done st
    | c :: cs =>
      if kindOf g st.m c = some .root then perform (.kids cs) (st.up (detach c))
      else Pr.seqE (perform (.destroy c) st) (perform (.kids cs))
  | .destroy e, st =>
    if st.m.live e then
      Pr.seqE (perform (.kids (kidsOf st.m e)) { st with m := clearKids e st.m, dying := fset st.dying e true }) (fun s =>
      Pr.seqE (perform (.tear e) s) (fun s => .done (s.up (markDead e))))
    else .done st
  | .run e, st =>
    if st.m.live e then
      Pr.seqE (perform (.kids (kidsOf st.m e)) (st.up (clearKids e))) (fun s =>
      Pr.seqE (perform (.tear e) s) (fun s =>
        match s.m.effs e with
        | none => .done s
        | some r => if r.dead then .done s else perform (.exec (g.prog r.t)) ((s.up (startRun g.mg e)).emit (.run e))))
    else .done st
  | .exec p, st =>
    match p with
    | .ret td tx =>
      match st.m.stk with
      | [] => .done st
      | f :: _ =>
        if st.m.dead f.e then
          -- step 8.b of sec-runeffect: the effect was destroyed during the run
          let st1 := st.up (commitRun g.mg none)
          match td with
          | none => .done st1
          | some ws =>
            let st2 := (st1.up (wrList g.mg ws)).emit (.td f.e)
            match tx with
            | some x => perform (.invoke (.user x) (parentOf st.m f.e)) st2
            | none => .done st2
        else .done { st with m := commitRun g.mg td st.m, tx := fset st.tx f.e (if td.isSome then tx else none) }
    | .throw x =>
      match st.m.stk with
      | [] => .done (st.throwing (some x))
      | f :: _ =>
        -- step 8 of sec-updatereaction, HandleError
        let st1 := st.up popRun
        if ranB st.m f.e || isUser g st.m f.e then perform (.invoke x (some f.e)) st1 else .done (st1.throwing (some x))
    | .read s k => let r := readE g.mg (tracksTop g.mg st.m) s st.m; perform (.exec (k r.2)) { st with m := r.1 }
    | .readU s k => let r := readE g.mg false s st.m; perform (.exec (k r.2)) { st with m := r.1 }
    | .write i v next => perform (.exec next) (st.up (fun m => wr g.mg (tracksTop g.mg m) m i v))
    | .assign d v next => perform (.exec next) (st.up (asgE g.mg d v))
    | .spawn t k =>
      Pr.bind (perform (.spawn (topEff st.m) t) st) (fun s =>
        perform (.exec (k (match s.err with | some x => .error x | none => .ok st.m.next))) (s.throwing none))
    | .destroy e k => Pr.bind (perform (.destroy e) st) (fun s => perform (.exec (k s.err)) (s.throwing none))
    | .flush k => Pr.bind (perform .sync st) (fun s => perform (.exec (k s.err)) (s.throwing none))
  | .spawn par t, st =>
    let c := st.m.next
    let st1 := st.up (createP par t)
    if g.kind t = .user then .done (st1.up (fun m => attachB c (schedule (ensureBatch m) c)))
    else
      Pr.bind (perform (.exec (g.prog t)) ((st1.up (startRun g.mg c)).emit (.run c))) (fun s =>
        match s.err with
        | none => .done (s.up (attachB c))
        | some x =>
          let s0 := s.throwing none
          if g.kind t = .boundary then
            Pr.bind (perform (.handle c x) (s0.up (setRan c false))) (fun s => match s.err with
              | none => .done ((s.up (setRan c true)).up (attachB c))
              | some y => Pr.bind (perform (.destroy c) (s.throwing none)) (fun s => .done (s.throwing (some (s.err.getD y)))))
          else Pr.bind (perform (.destroy c) s0) (fun s => .done (s.throwing (some (s.err.getD x)))))
  | .visits es fs, st =>
    match es with
    | [] => .done (st.up (fun m => { m with frames := fs }))
    | e :: es =>
      let st1 := st.up (fun m => { m with frames := es :: fs })
      if st.m.live e then
        let r := isDirtyE g.mg e st1.m
        if r.1 then Pr.seqE (perform (.run e) { st1 with m := r.2 }) (perform (.visits es fs))
        else perform (.visits es fs) { st1 with m := r.2 }
      else perform (.visits es fs) st1
  | .round, st =>
    let l := visitList g st.m
    let us := l.filter (isUser g st.m)
    let fs := st.m.frames
    Pr.seqE (perform (.visits (l.filter (fun e => !isUser g st.m e)) (us :: fs)) (st.up (fun m => { m with sched := [] }))) (fun s =>
      if s.m.sched = [] then perform (.visits us fs) s
      else .done (s.up (fun m => { m with sched := us.filter (fun e => !m.sched.contains e) ++ m.sched, frames := fs })))
  | .flush, st =>
    let fs := st.m.frames
    let stop (s : BS V X R) : Pr V X R := .done (dropB fs s)
    let loop (s : BS V X R) : Pr V X R :=
      Pr.bind (perform .round s) (fun s => if s.err.isSome then stop s else perform .flush s)
    if st.m.sched = [] then .done (st.up (fun m => { m with bopen := false }))
    else if g.limit < st.m.count then
      let st1 := (tick st).emit .exceeded
      if g.hard < st.m.count then stop (st1.throwing (some .depth))
      else Pr.bind (perform (.invoke .depth st.m.sched.getLast?) st1) (fun s => if s.err.isSome then stop s else loop s)
    else loop (tick st)
  | .tasks, st =>
    match st.tasks with
    | [] => .done st
    | (b, x) :: ts =>
      let st1 := { st with tasks := ts }
      match st.m.effs b with
      | none => perform .tasks st1
      | some r =>
        if r.dead || st.dying b then perform .tasks st1 else
        let h := g.handler r.t
        let failed (s : BS V X R) : Pr V X R :=
          match h.failed with
          | none => perform .tasks s
          | some t =>
            if !s.m.live b || s.dying b then perform .tasks s else
            Pr.bind (perform (.spawn (some b) t) s) (fun s => match s.err with
              | none => perform .tasks s
              | some y => Pr.seqE (perform (.invoke y (parentOf s.m b)) (s.throwing none)) (perform .tasks))
        match h.onerror with
        | none => failed st1
        | some f =>
          let s := (st1.emit (.onerror b x)).up (wrList g.mg (f x).1)
          match (f x).2 with
          | none => failed s
          | some y => Pr.seqE (perform (.invoke y (parentOf s.m b)) s) failed
  | .sync, st =>
    Pr.seqE (perform .tasks st) (fun s =>
      if s.m.sched = [] then .done s
      else Pr.bind (perform .flush (startBatch s)) (fun s => Pr.seqE (.done (endBatch s)) (perform .sync)))

/-- The machine: every step consumes one unit of fuel, and with no fuel left there is no result. -/
def goB : Nat → T V X → BS V X R → Option (BS V X R)
  | 0, _, _ => none
  | n + 1, t, st => (stepB g t st).interp (goB n)

/-- The task `t` ends, from the state `st`, in the state `s`. -/
def Ev (t : T V X) (st s : BS V X R) : Prop := ∃ n, goB g n t st = some s

/-- How a flush is performed (req reactivity.error.effect-no-boundary): `flushSync()` (sec-flush), `tick()`
  (sec-tick), or the microtask flush (sec-microtask-flush), which performs FlushBatch. -/
inductive How where
  | sync
  | tick
  | micro
  deriving DecidableEq, Repr

/-- An operation from outside any reaction: Set, AssignDerived, Get, a flush, the creation of a top-level
  effect (`mount`, `$effect.root`), and the destruction of an effect (the function that `$effect.root`
  returned, `unmount`). -/
inductive Op (V : Type) where
  | set (i : Nat) (v : V)
  | assign (d : Nat) (v : V)
  | get (s : Sig)
  | flush (h : How)
  | mount (t : Nat)
  | destroy (e : Nat)

/-- What the code that performs an operation observes. -/
inductive Obs (V X : Type) where
  | returned
  | value (r : Except X V)
  | throws (x : Err X)
  /-- The promise of `tick()` is rejected (req tick.applies-pending). -/
  | rejects (x : Err X)
  /-- An uncaught exception of a microtask. -/
  | uncaught (x : Err X)
  deriving Repr

/-- What an exception that leaves the flush becomes (req reactivity.error.effect-no-boundary). -/
def How.obs {V X : Type} : How → Option (Err X) → Obs V X
  | _, none => .returned
  | .sync, some x => .throws x
  | .tick, some x => .rejects x
  | .micro, some x => .uncaught x

/-- The task of a flush. -/
def How.task {V X : Type} : How → T V X
  | .micro => .flush
  | _ => .sync

/-- The end of an operation from outside: no exception propagates any more, and no flush is in progress. -/
def settleB (st : BS V X R) : BS V X R :=
  { st with err := none, m := { st.m with count := 0, frames := [], stk := [] } }

/-- An operation from outside any reaction, with the given fuel. -/
def runOp (fuel : Nat) : Op V → BS V X R → Option (BS V X R × Obs V X)
  | .set i v, st => some (st.up (fun m => wr g.mg false m i v), .returned)
  | .assign d v, st => some (st.up (asgE g.mg d v), .returned)
  | .get s, st => let r := readE g.mg false s st.m; some ({ st with m := r.1 }, .value r.2)
  | .flush h, st =>
    (goB g fuel h.task (match h with | .micro => startBatch st | _ => st)).map (fun s => (settleB s, h.obs s.err))
  | .mount t, st => (goB g fuel (.spawn none t) st).map (fun s => (settleB s, How.sync.obs s.err))
  | .destroy e, st => (goB g fuel (.destroy e) st).map (fun s => (settleB s, How.sync.obs s.err))

/-- The states between operations from outside any reaction. -/
inductive Reach : BS V X R → Prop where
  | init (vals : Nat → V) : Reach (BS.init vals)
  | step {st s : BS V X R} {o : Obs V X} (fuel : Nat) (op : Op V) : Reach st → runOp g fuel op st = some (s, o) → Reach s

end ops

end SvelteReactivity.Pkg07Reactivity04
