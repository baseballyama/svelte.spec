/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-ext): effects over the graph of
  `MachineDerived.lean`, with a dynamic effect tree, nested flushes, abort signals, writes and
  assignments of effects, and exceptions.

  The machine of `Lifecycle.lean` has a fixed tree of effects and no `flushSync()` inside an
  effect. Here a run of an effect creates its children (`spawn`, sec-createeffect), so the tree is
  built at run time: an effect that runs when it is created is destroyed if that run throws (step
  5.c) and is appended to the [[Children]] of its parent after that run (step 6.a); a run may call
  `flushSync()` (`flush`, req batch.flushsync.nested), which runs a FlushBatch nested in the run,
  whose rounds count towards the same limit (sec-flushbatch) and which visits, besides the
  scheduled effects, the effects of the enclosing rounds that its traversal reaches (`pullE`,
  ResolveRoots and TraverseEffectTree in closed form); the writes of a run are passed to the run
  that encloses it (step 7.e of sec-updatereaction); the controllers of the runs of effects are
  aborted on re-run and by DestroyEffectChildren (sec-reactivity-abort-runs), and the writes of
  their listeners are made with ActiveReaction null. The writes are numbered by batch as
  instrumentation only: there is one set of scheduled effects, not several batches.

  The machine is a function with fuel (`go`): every step consumes one unit, so Lean checks that it
  terminates; running out of fuel is treated as an exception that ends the flush. The theorems
  about safety hold for every fuel.

  Clause references: sec-createeffect, sec-runeffect, sec-updatereaction, sec-commitdependencies,
  sec-runteardown, sec-destroyeffect, sec-destroyeffectchildren, sec-internalset,
  sec-markreactions, sec-scheduleeffect, sec-scheduleselfinvalidation, sec-ensurebatch,
  sec-flushbatch, sec-processbatch, sec-resolveroots, sec-traverseeffecttree, sec-runusereffects,
  sec-flush, sec-isdirty, sec-reactivity-abort-runs, sec-handleerror.
-/
import SvelteReactivity.MachineDerived

namespace SvelteReactivity.XM

open SvelteReactivity

/-- [[Kind]] of an effect (sec-reactivity-effect-kinds), as far as this machine distinguishes
  them: a `user` effect is scheduled when it is created and runs in a flush; a `sync` effect
  (`pre`, `render`, `block`) runs when it is created and in a flush when it is dirty; a `root`
  effect runs once when it is created, with ActiveReaction null, and is not destroyed with its
  parent (req reactivity.effect.root-independent). -/
inductive EKind where
  | user
  | sync
  | root
  deriving DecidableEq, Repr

/-- The function [[Fn]] of an effect (sec-reactivity-effect-records):
  * `done td`: the function returns, with a teardown (the source writes that it makes when it is
    called, `none` for no teardown, req reactivity.effect.non-function-return);
  * `throw`: the function throws (step 8 of sec-updatereaction);
  * `read s k`, `readU s k`: Get(s), tracked or inside `untrack` (sec-get, sec-untrack);
  * `write i v`: Set of source `i` (sec-set; writes of effects are allowed,
    req reactivity.set.effects-may-write);
  * `assign d v`: AssignDerived of derived `d` (sec-assignderived);
  * `spawn t`: CreateEffect of an effect of template `t`, a child of the running effect
    (sec-createeffect);
  * `flush`: `flushSync()` (sec-flush, req batch.flushsync.nested);
  * `signal`: `getAbortSignal()` (sec-getabortsignal);
  * `tracking k`: `$effect.tracking()` (sec-effect-tracking), continuing with its result. -/
inductive EP (V X : Type) where
  | done (td : Option (List (Nat × V)))
  | throw
  | read (s : Sig) (k : Except X V → EP V X)
  | readU (s : Sig) (k : Except X V → EP V X)
  | write (i : Nat) (v : V) (next : EP V X)
  | assign (d : Nat) (v : V) (next : EP V X)
  | spawn (t : Nat) (next : EP V X)
  | flush (next : EP V X)
  | signal (next : EP V X)
  | tracking (k : Bool → EP V X)

/-- The static part of the machine: the graph of sources and deriveds, and for each template of
  effect its kind and function; `listenE t n` are the source writes that the abort listeners of
  run `n` of an effect of template `t` make; `limit` is the round limit of a flush
  (req batch.depth-limit); `server` is true for the server build of the runtime
  (sec-reactivity-server), where no effect runs and writes schedule nothing. -/
structure MG (V X R : Type) where
  x : XGraph V X R
  kind : Nat → EKind
  prog : Nat → EP V X
  listenE : Nat → Nat → List (Nat × V) := fun _ _ => []
  limit : Nat
  server : Bool := false

/-- An effect record (sec-reactivity-effect-records): its template, [[Parent]], [[Children]],
  [[Deps]], whether its [[Status]] is `dirty` by self-invalidation (`forced`), whether a run of it
  has recorded its dependencies (`ran`: while it is false, the [[Status]] is the `dirty` that
  CreateEffect gives; a run that throws sets it too, unlike [[HasRun]], because IsDirty then
  compares the versions that the run recorded, reactivity.derived.maybe-dirty-check),
  [[Destroyed]], [[Teardown]], the number of runs started, and whether the last run requested an
  abort signal ([[AbortController]]). -/
structure ER (V X : Type) where
  t : Nat
  parent : Option Nat
  kids : List Nat
  deps : List (Dep (Except X V))
  forced : Bool
  ran : Bool
  dead : Bool
  td : Option (List (Nat × V))
  runs : Nat
  req : Bool

/-- A run record in progress (sec-updatereaction): the effect, its [[Reads]] with their versions,
  its [[Writes]] (sources), and whether it called `getAbortSignal()`. -/
structure Fr (V X : Type) where
  e : Nat
  acc : List (Dep (Except X V))
  ws : List Nat
  rq : Bool

/-- The events of the machine (instrumentation): an effect is created, a run starts (with its
  number), a run ends (whether it returned a teardown and requested a signal), a teardown is
  called, an effect is destroyed, a controller is aborted. -/
inductive MEv (R : Type) where
  | create (e t : Nat) (parent : Option Nat)
  | start (e n : Nat)
  | stop (e : Nat) (td rq : Bool)
  | teardown (e : Nat)
  | destroy (e : Nat)
  | abort (a : Abort R)

/-- The state of the machine:
  * `d`: the sources and deriveds;
  * `effs`, `next`: the effects created so far and the number of the next one;
  * `sched`: [[Scheduled]] of the current batch (sec-reactivity-batches);
  * `frames`: the effects of the rounds in progress not visited yet, innermost flush first;
  * `stk`: the runs in progress, innermost first;
  * `held`: the effects that a dropped batch left (instrumentation, as `St.held`);
  * `count`: the flush round counter (sec-processbatch);
  * `exc`: an exception propagates (instrumentation, as `St.exc`);
  * `ev`: the events so far;
  * `bid`, `bopen`: the number of the current batch and whether it exists (CurrentBatch,
    sec-currentbatch); `bws`: the writes that changed a source, with their batch. These three are
    instrumentation: no transition reads them. -/
structure MS (V X R : Type) where
  d : DS V X R
  effs : Nat → Option (ER V X)
  next : Nat
  sched : List Nat
  frames : List (List Nat)
  stk : List (Fr V X)
  held : List Nat
  count : Nat
  exc : Bool
  ev : List (MEv R)
  bid : Nat
  bopen : Bool
  bws : List (Nat × Nat × V)

variable {V X R : Type}

/-- The initial state: the sources have the values `vals`, no effect exists. -/
def MS.init (vals : Nat → V) : MS V X R :=
  ⟨DS.init vals, fun _ => none, 0, [], [], [], [], 0, false, [], 0, false, []⟩

/-- Pointwise update of an optional function. -/
def oset {α : Type} (f : Nat → Option α) (a : Nat) (b : α) : Nat → Option α :=
  fun x => if x = a then some b else f x

/-- Whether effect `e` exists and is not destroyed. -/
def MS.live (st : MS V X R) (e : Nat) : Bool :=
  match st.effs e with
  | some r => !r.dead
  | none => false

/-- The effect of the run in progress (ActiveEffect), if any. -/
def topEff (st : MS V X R) : Option Nat := st.stk.head?.map (·.e)

/-- Whether a run of `e` is in progress. -/
def MS.running (st : MS V X R) (e : Nat) : Bool := st.stk.any (fun f => decide (f.e = e))

section
variable [Inhabited V] [DecidableEq V]

/-- Whether an effect needs to run (sec-isdirty for an effect): its status is `dirty`
  (self-invalidation, or no run of it has recorded dependencies yet), or a dependency is not up to
  date or does not have the recorded version. -/
def MS.dirtyB (st : MS V X R) (e : Nat) : Bool :=
  match st.effs e with
  | some r => r.forced || !r.ran ||
      !(r.deps.all (fun d => decide (st.d.curVer d.sig = d.ver) && freshB st.d d.sig))
  | none => false

end

/-- ScheduleEffect (sec-scheduleeffect): append `e` to [[Scheduled]] of the current batch. -/
def schedule (st : MS V X R) (e : Nat) : MS V X R :=
  if e ∈ st.sched then st else { st with sched := st.sched ++ [e] }

/-- EnsureBatch (sec-ensurebatch): a write when no batch exists creates one. -/
def ensureBatch (st : MS V X R) : MS V X R :=
  if st.bopen then st else { st with bopen := true, bid := st.bid + 1 }

section ops
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- The live effects that a change of `x` invalidates: those that recorded a dependency that
  reaches `x` (MarkReactions, sec-markreactions, in closed form). -/
def affected (st : MS V X R) (x : Sig) : List Nat :=
  (List.range st.next).filter (fun e => match st.effs e with
    | some r => !r.dead && r.deps.any (fun d => reachB st.d x d.sig)
    | none => false)

/-- MarkReactions (sec-markreactions) of a change of `x`: every invalidated effect is scheduled. -/
def markAll (st : MS V X R) (x : Sig) : MS V X R := (affected st x).foldl schedule st

/-- MarkReactions (sec-markreactions) of a change of `x` made by the function of the run in progress,
  whose effect is ActiveEffect: step 1.a passes over that effect, also when its previous run read
  `x`. `commitRun` decides whether it runs again. Outside any run, every invalidated effect is
  scheduled. -/
def markRun (st : MS V X R) (x : Sig) : MS V X R :=
  ((affected st x).filter (fun e => topEff st != some e)).foldl schedule st

/-- Step 8 of InternalSet: the write is appended to the [[Writes]] of the run in progress. -/
def addWrite (st : MS V X R) (i : Nat) : MS V X R :=
  match st.stk with
  | [] => st
  | f :: fs => { st with stk := { f with ws := f.ws ++ [i] } :: fs }

/-- Set (sec-set, sec-internalset) of source `i`: an equal value is no change; otherwise the batch
  is ensured, the write is recorded with the batch, the source changes, the invalidated effects are
  scheduled, and, if `inRun` (the function of the run in progress writes), the running effect is
  passed over (`markRun`) and the write is appended to the [[Writes]] of the run. -/
def wr (inRun : Bool) (st : MS V X R) (i : Nat) (v : V) : MS V X R :=
  if g.x.srcEquals i v (st.d.sval i) then st else
  if g.server then { st with d := setS g.x i v st.d } else
  let st1 := ensureBatch st
  let st2 := { st1 with d := setS g.x i v st1.d, bws := st1.bws ++ [(st1.bid, i, v)] }
  if inRun then addWrite (markRun st2 (.src i)) i else markAll st2 (.src i)

/-- Writes made with ActiveReaction null (a teardown, an abort listener). -/
def wrList (ws : List (Nat × V)) (st : MS V X R) : MS V X R :=
  ws.foldl (fun st p => wr g false st p.1 p.2) st

/-- The writes of the abort listeners of deriveds, queued by `abortD`, made with ActiveReaction
  null (req reactivity.abort.listener-writes). -/
def drainD (st : MS V X R) : MS V X R :=
  wrList g st.d.lw { st with d := { st.d with lw := [] } }

/-- Records a tracked read in the run in progress (AddDependency, step 4 of sec-get). -/
def recordTop (st : MS V X R) (s : Sig) (ver : Nat) (x : Except X V) : MS V X R :=
  match st.stk with
  | [] => st
  | f :: fs => { st with stk := { f with acc := recordX f.acc s ver x } :: fs }

/-- Get (sec-get) made by the machine: the derived is brought up to date, the read is recorded if
  `tracked`, and the writes of abort listeners are made. -/
def readE (tracked : Bool) (s : Sig) (st : MS V X R) : MS V X R × Except X V :=
  let r := get g.x s st.d
  let st1 := { st with d := r.1 }
  let st2 := if tracked then recordTop st1 s (r.1.curVer s) r.2 else st1
  (drainD g st2, r.2)

/-- AssignDerived (sec-assignderived) made by the machine: if the derived changes, the batch is
  ensured and the invalidated effects are scheduled. -/
def asgE (d : Nat) (w : V) (st : MS V X R) : MS V X R :=
  let d1 := upd g.x d st.d
  let d2 := assignStep g.x d1 d w
  let st1 := { st with d := d1 }
  let st2 := if d2.dver d = d1.dver d then { st1 with d := d2 }
    else markRun (ensureBatch { st1 with d := d2 }) (.der d)
  drainD g st2

/-- Aborts the controller of the last run of effect `e` if it requested a signal
  (sec-reactivity-abort-runs): the abort is recorded with the stale reaction error, and the
  listeners make their writes with ActiveReaction null. -/
def abortE (why : Why) (e : Nat) (st : MS V X R) : MS V X R :=
  match st.effs e with
  | some r =>
    if r.req then
      let st1 := { st with effs := oset st.effs e { r with req := false },
                           ev := st.ev ++ [MEv.abort ⟨.eff e, r.runs - 1, why, g.x.stale⟩] }
      wrList g (g.listenE r.t (r.runs - 1)) st1
    else st
  | none => st

/-- RunTeardown (sec-runteardown): [[Teardown]] is cleared, then the teardown is called; its writes
  are made with ActiveReaction null. -/
def teardownE (e : Nat) (st : MS V X R) : MS V X R :=
  match st.effs e with
  | some r =>
    match r.td with
    | some ws => wrList g ws { st with effs := oset st.effs e { r with td := none },
                                       ev := st.ev ++ [MEv.teardown e] }
    | none => st
  | none => st

/-- Steps 5 and 6 of RunEffect and steps 1 to 5 of UpdateReaction (sec-runeffect,
  sec-updatereaction): the signal of the previous run is aborted, the status becomes clean, and a
  run record is pushed. -/
def startRun (e : Nat) (st : MS V X R) : MS V X R :=
  let st1 := abortE g .rerun e st
  match st1.effs e with
  | some r => { st1 with effs := oset st1.effs e { r with forced := false, runs := r.runs + 1 },
                         stk := ⟨e, [], [], false⟩ :: st1.stk,
                         ev := st1.ev ++ [MEv.start e r.runs] }
  | none => st1

/-- Whether effect `a` is a root effect, which runs with ActiveReaction null (step 3 of
  sec-updatereaction). -/
def isRootB (st : MS V X R) (a : Nat) : Bool :=
  match st.effs a with
  | some r => g.kind r.t == .root
  | none => false

/-- Step 7.e of UpdateReaction (sec-updatereaction, req reactivity.set.self-invalidation.nested):
  the [[Writes]] of the run of `f` are appended to those of the enclosing run record (the head of
  `fs`), when the saved ActiveReaction is not null (the enclosing run is not that of a root effect)
  and is not the effect of `f` (a re-entered effect). -/
def passW (f : Fr V X) (st : MS V X R) : List (Fr V X) → List (Fr V X)
  | [] => []
  | f' :: fs => if f'.e != f.e && !isRootB g st f'.e then { f' with ws := f'.ws ++ f.ws } :: fs else f' :: fs

/-- The end of a run that completes normally (steps 7 and 8 of sec-runeffect, step 7 of
  sec-updatereaction): the run record is popped and its writes are passed to the enclosing run
  (step 7.e); if the effect was destroyed during the run, the teardown it returned is called at
  once (step 8.b); otherwise its dependencies, [[HasRun]] and [[Teardown]] are stored, its status
  is `dirty` if it wrote a source that it read, the writes of the runs nested in it included (step
  7.c, ScheduleSelfInvalidation), and it is scheduled if it is not clean (steps 7.c and 7.d). -/
def commitRun (td : Option (List (Nat × V))) (st : MS V X R) : MS V X R :=
  match st.stk with
  | [] => st
  | f :: fs =>
    let st0 := { st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e) }
    match st0.effs f.e with
    | none => st0
    | some r =>
      if r.dead then
        let st1 := { st0 with ev := st0.ev ++ [MEv.stop f.e td.isSome f.rq] }
        match td with
        | some ws => wrList g ws { st1 with ev := st1.ev ++ [MEv.teardown f.e] }
        | none => st1
      else
        let forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i)))
        let st1 := { st0 with effs := oset st0.effs f.e
                                { r with deps := f.acc, ran := true, td := td, req := f.rq, forced := forced },
                              ev := st0.ev ++ [MEv.stop f.e td.isSome f.rq] }
        if st1.dirtyB f.e then schedule st1 f.e else st1

/-- The end of a run that throws (step 8 of sec-updatereaction): the dependencies read so far are
  committed (unless the effect was destroyed during the run, step 1 of sec-commitdependencies), so
  the effect is not dirty while the versions recorded hold (`ran`,
  reactivity.derived.maybe-dirty-check), no re-run is scheduled, and the exception propagates (HandleError with no
  error boundary, sec-handleerror). -/
def abruptRun (st : MS V X R) : MS V X R :=
  match st.stk with
  | [] => { st with exc := true }
  | f :: fs =>
    let st0 := { st with stk := fs, exc := true, ev := st.ev ++ [MEv.stop f.e false f.rq] }
    match st0.effs f.e with
    | none => st0
    | some r =>
      if r.dead then st0 else
      { st0 with effs := oset st0.effs f.e { r with deps := f.acc, ran := true, req := f.rq } }

/-- Whether reads of the run in progress are tracked: ActiveReaction is the running effect, which
  is not a root effect (step 3 of sec-updatereaction). -/
def tracksTop (st : MS V X R) : Bool :=
  match st.stk with
  | [] => false
  | f :: _ => match st.effs f.e with
    | some r => g.kind r.t != .root
    | none => false

/-- Steps 1 to 3 of CreateEffect (sec-createeffect): a new effect, whose [[Parent]] is the running
  effect (ActiveEffect). It is appended to the [[Children]] of its parent by `attach` (step 6.a),
  after its first run for an effect that runs when it is created
  (req reactivity.effect.tree-position). -/
def create (t : Nat) (st : MS V X R) : MS V X R :=
  let c := st.next
  let parent := topEff st
  { st with effs := oset st.effs c ⟨t, parent, [], [], false, false, false, none, 0, false⟩, next := c + 1,
            ev := st.ev ++ [MEv.create c t parent] }

/-- Step 6.a of CreateEffect (sec-createeffect): effect `c` is appended to the [[Children]] of
  `parent`, if any. -/
def attach (parent : Option Nat) (c : Nat) (st : MS V X R) : MS V X R :=
  match parent with
  | some p => match st.effs p with
    | some rp => { st with effs := oset st.effs p { rp with kids := rp.kids ++ [c] } }
    | none => st
  | none => st

/-- Step 1 of DestroyEffectChildren: the [[Children]] of `e` become empty. -/
def clearKids (e : Nat) (st : MS V X R) : MS V X R :=
  match st.effs e with
  | some r => { st with effs := oset st.effs e { r with kids := [] } }
  | none => st

/-- Step 2.b of DestroyEffectChildren: a root child becomes independent. -/
def detach (c : Nat) (st : MS V X R) : MS V X R :=
  match st.effs c with
  | some r => { st with effs := oset st.effs c { r with parent := none } }
  | none => st

/-- Step 6 of DestroyEffect (sec-destroyeffect): the effect is removed from the [[Children]] of its
  parent. -/
def unlink (e : Nat) (st : MS V X R) : MS V X R :=
  match st.effs e with
  | some r => match r.parent with
    | some p => match st.effs p with
      | some rp => { st with effs := oset st.effs p { rp with kids := rp.kids.filter (fun x => x ≠ e) } }
      | none => st
    | none => st
  | none => st

/-- Step 6 of DestroyEffect (sec-destroyeffect): the effect is destroyed. -/
def kill (e : Nat) (st : MS V X R) : MS V X R :=
  match st.effs e with
  | some r => { st with effs := oset st.effs e { r with dead := true }, ev := st.ev ++ [MEv.destroy e] }
  | none => st

/-- Step 6 of DestroyEffect (sec-destroyeffect): `unlink`, then `kill`. -/
def markDead (e : Nat) (st : MS V X R) : MS V X R := kill e (unlink e st)

/-- `getAbortSignal()` in the run in progress (sec-getabortsignal). -/
def setRq (st : MS V X R) : MS V X R :=
  match st.stk with
  | [] => st
  | f :: fs => { st with stk := { f with rq := true } :: fs }

/-- IsDirty (sec-isdirty) of an effect: its dependencies in order, each derived brought up to date,
  stopping at the first whose version differs. -/
def checkDepsE : List (Dep (Except X V)) → DS V X R → Bool × DS V X R
  | [], d => (false, d)
  | dp :: rest, d =>
    match dp.sig with
    | .src i => if d.sver i = dp.ver then checkDepsE rest d else (true, d)
    | .der j =>
      let d' := upd g.x j d
      if d'.dver j = dp.ver then checkDepsE rest d' else (true, d')

/-- IsDirty (sec-isdirty) of effect `e`, followed by the writes of abort listeners. -/
def isDirtyE (e : Nat) (st : MS V X R) : Bool × MS V X R :=
  match st.effs e with
  | some r =>
    if r.forced || !r.ran then (true, st)
    else
      let c := checkDepsE g r.deps st.d
      (c.1, drainD g { st with d := c.2 })
  | none => (false, st)

/-- The ancestors of effect `e` in the effect tree (sec-reactivity-effect-records), nearest first,
  following [[Parent]] (at most `k` of them), as step 2.c of ResolveRoots climbs them
  (sec-resolveroots). -/
def ancestors (st : MS V X R) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, e =>
    match st.effs e with
    | some r => match r.parent with
      | some p => p :: ancestors st k p
      | none => []
    | none => []

/-- The effect whose subtree a traversal must enter to visit `e` (sec-resolveroots,
  sec-traverseeffecttree): the nearest strict ancestor of `e` that is a root effect, or else the
  topmost ancestor of `e` (`e` itself if it has no parent). TraverseEffectTree starts from the
  topmost ancestors that ResolveRoots finds, and skips, with its descendants, a root effect whose
  status is clean (step 2.a), that is, one above which ResolveRoots marked no scheduled effect. -/
def scope (st : MS V X R) (e : Nat) : Nat :=
  let as := ancestors st st.next e
  match as.find? (isRootB g st) with
  | some a => a
  | none => as.getLast?.getD e

/-- Whether the traversal of a round whose scheduled effects are `st.sched` visits `e`: the effect
  that holds `e` (`scope`) is a live scheduled effect or an ancestor of one (step 2 of
  sec-resolveroots, step 2 of sec-traverseeffecttree). -/
def visitB (st : MS V X R) (e : Nat) : Bool :=
  let a := scope g st e
  st.sched.any (fun s => st.live s && (s == a || (ancestors st st.next s).contains a))

/-- The effects that a round visits besides its scheduled effects (sec-traverseeffecttree,
  sec-runusereffects, req batch.flushsync.nested): the effects pending in an enclosing round (in a
  nested flush, those that the enclosing RunUserEffects has not reached yet) that are live, not
  running (a running effect has clean status unless it was scheduled again), and in a part of the
  tree that the traversal of the round enters. IsDirty decides which of them run. The effects held
  by a batch that an exception dropped are not visited: without statuses the machine cannot tell
  those whose status is clean (an effect whose run threw) from the others. -/
def pullE (st : MS V X R) : List Nat :=
  (st.frames.flatten.filter
    (fun e => st.live e && !st.running e && !st.sched.contains e && visitB g st e)).eraseDups

/-- The tasks of the machine. -/
inductive Task (V X : Type) where
  /-- RunEffect(e) (sec-runeffect). -/
  | runE (e : Nat)
  /-- The rest of the function of the run in progress (sec-updatereaction). -/
  | exec (p : EP V X)
  /-- CreateEffect of an effect of template `t` (sec-createeffect): a user effect is scheduled
  (step 4); another effect runs at once (step 5), is destroyed if its first run throws (step 5.c),
  and otherwise is appended to the [[Children]] of its parent after that run (step 6.a). -/
  | spawn (t : Nat)
  /-- DestroyEffect(e) (sec-destroyeffect). -/
  | destroyE (e : Nat)
  /-- Step 2 of DestroyEffectChildren for the children `cs` (sec-destroyeffectchildren). -/
  | destroyKids (cs : List Nat)
  /-- FlushBatch (sec-flushbatch), with the loop of step 5 of ProcessBatch: a round fails when the
  counter before the increment is greater than the limit (step 5.a); otherwise it visits the
  scheduled effects and `pullE` (steps 5.b and 5.c, ResolveRoots and TraverseEffectTree in closed
  form). -/
  | flush
  /-- The rest of the current round (step 5.c of sec-processbatch). An effect whose run is in
  progress is run again, nested in that run (a re-entered effect, sec-reactivity-invariant-no-lost-updates). -/
  | round

/-- The machine. Every step consumes one unit of fuel; with no fuel left, an exception
  propagates. -/
def go : Nat → Task V X → MS V X R → MS V X R
  | 0, _, st => { st with exc := true }
  | n + 1, .runE e, st =>
    match st.effs e with
    | none => st
    | some r =>
      if r.dead then st else
      let st1 := go n (.destroyKids r.kids) (clearKids e st)
      let st2 := teardownE g e st1
      if st2.exc || !st2.live e then st2 else
      go n (.exec (g.prog r.t)) (startRun g e st2)
  | n + 1, .exec p, st =>
    match p with
    | .done td => commitRun g td st
    | .throw => abruptRun st
    | .read s k =>
      let r := readE g (tracksTop g st) s st
      go n (.exec (k r.2)) r.1
    | .readU s k =>
      let r := readE g false s st
      go n (.exec (k r.2)) r.1
    | .write i v next => go n (.exec next) (wr g (tracksTop g st) st i v)
    | .assign d v next => go n (.exec next) (asgE g d v st)
    | .spawn t next =>
      let st1 := go n (.spawn t) st
      if st1.exc then abruptRun st1 else go n (.exec next) st1
    | .flush next =>
      let st1 := go n .flush st
      if st1.exc then abruptRun st1 else go n (.exec next) st1
    | .signal next => go n (.exec next) (setRq st)
    | .tracking k => go n (.exec (k (tracksTop g st))) st
  | n + 1, .spawn t, st =>
    if g.server then st else
    let c := st.next
    let par := topEff st
    let st1 := create t st
    match g.kind t with
    | .user => attach par c (schedule (ensureBatch st1) c)
    | _ =>
      let st2 := go n (.exec (g.prog t)) (startRun g c st1)
      if st2.exc then go n (.destroyE c) st2 else attach par c st2
  | n + 1, .destroyE e, st =>
    match st.effs e with
    | none => st
    | some r =>
      if r.dead then st else
      let st1 := go n (.destroyKids r.kids) (clearKids e st)
      markDead e (teardownE g e st1)
  | _ + 1, .destroyKids [], st => st
  | n + 1, .destroyKids (c :: cs), st =>
    let st1 := abortE g .destroy c st
    let st2 := match st1.effs c with
      | some rc => if g.kind rc.t = .root then detach c st1 else go n (.destroyE c) st1
      | none => st1
    go n (.destroyKids cs) st2
  | n + 1, .flush, st =>
    if g.server then st
    else if st.exc then st
    else if st.sched = [] then { st with bopen := false }
    else if g.limit < st.count then { st with exc := true }
    else go n .flush (go n .round
      { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] })
  | n + 1, .round, st =>
    if st.exc then st else
    match st.frames with
    | [] => st
    | [] :: fs => { st with frames := fs }
    | (e :: es) :: fs =>
      let st1 := { st with frames := es :: fs }
      if st1.live e then
        let r := isDirtyE g e st1
        if r.1 then go n .round (go n (.runE e) r.2) else go n .round r.2
      else go n .round st1

/-- The end of a flush ended by an exception or by the round limit (step 3.b of sec-flushbatch):
  the batch is dropped, and the effects that are not clean are held. -/
def drop (st : MS V X R) : MS V X R :=
  { st with held := st.held ++ (List.range st.next).filter (fun e => st.live e && st.dirtyB e),
            sched := [], frames := [], stk := [], exc := false, count := 0, bopen := false }

/-- An operation from outside any reaction (an event handler, the code that mounts or unmounts):
  Set, AssignDerived, Get, `flushSync()` with the given fuel, the creation of a top-level effect,
  the destruction of an effect (`unmount`, the cleanup of `$effect.root`), and the disconnection of
  a derived (sec-reactivity-connection), which happens only when no live effect depends on it (its
  last reaction was removed). -/
inductive TopOp (V : Type) where
  | set (i : Nat) (v : V)
  | assign (d : Nat) (v : V)
  | get (s : Sig)
  | flush (fuel : Nat)
  | mount (t : Nat) (fuel : Nat)
  | destroy (e : Nat) (fuel : Nat)
  | disconnect (k : Nat)

/-- Ends an operation: an exception that reached the top level drops the batch; a flush that
  completed resets the round counter (step 4 of sec-flushbatch). -/
def settle (st : MS V X R) : MS V X R :=
  if st.exc then drop st else { st with count := 0 }

/-- Performs an operation from outside any reaction. -/
def TopOp.run : TopOp V → MS V X R → MS V X R
  | .set i v, st => wr g false st i v
  | .assign d v, st => asgE g d v st
  | .get s, st => (readE g false s st).1
  | .flush fuel, st => settle (go g fuel .flush st)
  | .mount t fuel, st => settle (go g fuel (.spawn t) st)
  | .destroy e fuel, st => settle (go g fuel (.destroyE e) st)
  | .disconnect k, st =>
    if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st

end ops

end SvelteReactivity.XM
