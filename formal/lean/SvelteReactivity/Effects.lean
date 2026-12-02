/-
  Annex D.1: sources, Set, MarkReactions, effects, ScheduleEffect and Flush.

  Clause references: sec-set, sec-internalset, sec-markreactions, sec-scheduleeffect,
  sec-runeffect, sec-updatereaction, sec-commitdependencies, sec-scheduleselfinvalidation,
  sec-reachselfinvalidation, sec-isdirty, sec-processbatch, sec-traverseeffecttree,
  sec-runusereffects, sec-flushbatch, sec-flush, sec-get, sec-removereaction.
-/
import SvelteReactivity.DerivedProofs

namespace SvelteReactivity

/-- The whole machine state. -/
structure St (V : Type) where
  /-- Sources: [[Value]], [[Version]]. -/
  src : Src V
  /-- Deriveds and WriteVersion. -/
  ds : DSt V
  /-- [[Deps]] of each effect. -/
  effDeps : Nat → List (Dep V)
  /-- [[Status]] of each effect. -/
  effStatus : Nat → Status
  /-- [[HasRun]] of each effect. -/
  effRan : Nat → Bool
  /-- [[Scheduled]] of the current batch. -/
  sched : List Nat
  /-- Instrumentation (not in the spec): the effects run so far, in order. -/
  log : List Nat
  /-- [[Destroyed]] of each effect (sec-destroyeffect). An effect that its parent has not
    created yet (sec-createeffect) is also `true`: the model reuses the number of an effect for
    each effect that the runs of its parent create in its place. -/
  dead : Nat → Bool
  /-- [[Inert]] of each effect (sec-pauseeffect). -/
  inert : Nat → Bool
  /-- Whether the effect is the root of a paused subtree (step 1 of sec-pauseeffect). -/
  paused : Nat → Bool
  /-- Whether the effect is marked as suspended (step 1.d of sec-suspendownedeffects). -/
  susp : Nat → Bool
  /-- [[Teardown]] of each effect (step 8 of sec-runeffect). -/
  td : Nat → Option (Eff V)
  /-- Whether a flush is in progress (FlushBatch, sec-flushbatch): TeardownView is not null. -/
  flushing : Bool
  /-- The sources when the batch being processed (or, outside a flush, the pending batch)
    started: its [[Previous]] entries are the values here of the sources whose version has
    changed since (sec-recordpreviousvalue). -/
  bsnap : Src V
  /-- While the user effects of a batch run (steps 7 to 9 of sec-processbatch), the sources
    when the next batch started: writes go to that batch. -/
  nsnap : Option (Src V)
  /-- TeardownWrite (sec-teardownwrite): the version that a source had when a teardown wrote it.
    The entry of the source is out of TeardownView while the source keeps this version
    (RecordPreviousValue puts it back at the next write, step 3 of sec-recordpreviousvalue). -/
  tdrop : Nat → Option Nat
  /-- Instrumentation (not in the spec): the lifecycle events of the effects, in order. -/
  ev : List Event
  /-- Instrumentation (not in the spec): the effects of the batch that a flush stopped by the
    round limit dropped (step 3.b of sec-flushbatch, reactivity.error.effect-no-boundary-ends-flush)
    and that have not been visited since: a round of a later flush visits every effect, and
    ResumeOwnedEffects runs one. The model never reads it; the theorems exclude these effects, as
    reactivity.inv.no-lost-updates does. -/
  held : List Nat

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- An effect is **live** if it has not been destroyed and is not inert
  (sec-reactivity-invariants). -/
def St.live (st : St V) (e : Nat) : Bool := !st.dead e && !st.inert e

/-! ### Reachability over the [[Reactions]] edges -/

/-- Whether derived `k` is reached by MarkReactions from signal `s` through the
  [[Reactions]] lists. The edges are enumerated from the reaction's side: an edge from `t`
  to `k` is a dependency `t` of `k` such that `k` is in `t.[[Reactions]]`. An element of a
  [[Reactions]] list that is not also a recorded dependency is not followed; that the
  reachable states have no such element is not proved (Annex D.1 says so). -/
def affDer (ds : DSt V) (s : Sig) (k : Nat) : Bool :=
  (ds.deps k).attach.any (fun ⟨d, _⟩ => decide (Rx.der k ∈ ds.rx d.sig) && (decide (d.sig = s) ||
    match d.sig with
    | .der j => if _h : j < k then affDer ds s j else false
    | .src _ => false))
termination_by k

/-- Whether derived `k` is in `s.[[Reactions]]` and depends on `s`. -/
def directDer (ds : DSt V) (s : Sig) (k : Nat) : Bool :=
  (ds.deps k).any (fun d => decide (d.sig = s) && decide (Rx.der k ∈ ds.rx s))

/-- Whether effect `e` is reached by MarkReactions from `s`. -/
def affEff (st : St V) (s : Sig) (e : Nat) : Bool :=
  (st.effDeps e).any (fun d => decide (Rx.eff e ∈ st.ds.rx d.sig) && (decide (d.sig = s) ||
    match d.sig with
    | .der j => affDer st.ds s j
    | .src _ => false))

/-- Whether effect `e` is in `s.[[Reactions]]` and depends on `s`. -/
def directEff (st : St V) (s : Sig) (e : Nat) : Bool :=
  (st.effDeps e).any (fun d => decide (d.sig = s) && decide (Rx.eff e ∈ st.ds.rx s))

/-- The status a reaction has after MarkReactions(s, dirty): direct dependents become
  `dirty`, indirect ones `maybe-dirty`, and a `dirty` status is never lowered
  (steps 1.c.i and 1.d of sec-markreactions, and step 5 of sec-scheduleeffect). -/
def markStatus (affected direct : Bool) (old : Status) : Status :=
  if affected then (if direct then .dirty else if old = .dirty then .dirty else .maybeDirty) else old

section ops
variable (g : Graph V)

/-- MarkReactions(s, dirty, user) (sec-markreactions), in closed form. The result of the
  recursive algorithm does not depend on the order in which paths are explored (the spec
  says so below the algorithm), so it is given here pointwise: every derived reached from
  `s` is marked, and every effect reached from `s` that is not already `dirty` is
  scheduled with ScheduleEffect (sec-scheduleeffect). -/
def mark (st : St V) (s : Sig) : St V :=
  { st with
    ds := { st.ds with
      status := fun k => markStatus (affDer st.ds s k) (directDer st.ds s k) (st.ds.status k) }
    effStatus := fun e =>
      if e < g.nEff then markStatus (affEff st s e) (directEff st s e) (st.effStatus e)
      else st.effStatus e
    sched := st.sched ++ (List.range g.nEff).filter
      (fun e => affEff st s e && decide (st.effStatus e ≠ .dirty)) }

/-- Set(source, value) = InternalSet(source, value, user) (sec-set, sec-internalset):
  an equal value is not a change; otherwise the source gets the value and a new version
  (sec-newversion), and its reactions are marked. -/
def set (st : St V) (i : Nat) (v : V) : St V :=
  if v = st.src.val i then st else
  let w := st.ds.wv + 1
  mark g { st with src := ⟨fset st.src.val i v, fset st.src.ver i w⟩, ds := { st.ds with wv := w } }
    (.src i)

/-- Step 4.b of IsDirty for an effect: check dependencies in order, bringing each
  derived up to date with UpdateDerived. -/
def checkDepsTop (σ : Src V) : List (Dep V) → DSt V → Bool × DSt V
  | [], ds => (false, ds)
  | d :: rest, ds =>
    match d.sig with
    | .src i => if σ.ver i = d.ver then checkDepsTop σ rest ds else (true, ds)
    | .der j =>
      let ds' := upd g σ [] j ds
      if ds'.ver j = d.ver then checkDepsTop σ rest ds' else (true, ds')

/-- IsDirty (sec-isdirty) for effect `e`. -/
def isDirtyEff (st : St V) (e : Nat) : Bool × St V :=
  match st.effStatus e with
  | .clean => (false, st)
  | .dirty => (true, st)
  | .maybeDirty =>
    if !(st.effRan e) then (true, st) else
    let r := checkDepsTop g st.src (st.effDeps e) st.ds
    if r.1 then (true, { st with ds := r.2 })
    else (false, { st with ds := r.2, effStatus := fset st.effStatus e .clean })

/-- Get (sec-get) for a read made while an effect runs, with the runs in progress `stk`:
  an effect is connected, so a derived that it reads is connected (step 3). -/
def getEff (σ : Src V) (stk : Stk) (s : Sig) (ds : DSt V) : DSt V × V :=
  match s with
  | .src i => (ds, σ.val i)
  | .der j =>
    let ds' := connGet true j (upd g σ stk j) ds
    (ds', (ds'.val j).getD default)

/-- Get (sec-get) inside `untrack` (Untracking true) while an effect runs, with the runs in
  progress `stk`: no dependency is recorded (step 1) and no derived is connected (step 3.a); a
  derived is brought up to date (step 3.d). -/
def getU (σ : Src V) (stk : Stk) (s : Sig) (ds : DSt V) : DSt V × V :=
  match s with
  | .src i => (ds, σ.val i)
  | .der j =>
    let ds' := upd g σ stk j ds
    (ds', (ds'.val j).getD default)

/-- Call(effect.[[Fn]]) inside UpdateReaction (sec-updatereaction) for effect `e`:
  reads perform Get and AddDependency (the run in progress has read the signals of `acc`
  and the signal being read); writes perform Set, and a write that changes a source is
  appended to the run's [[Writes]] if the effect is still `clean` after MarkReactions
  (step 8 of sec-internalset, which comes after step 7); untracked reads perform Get only. -/
def execEff (e : Nat) : Eff V → List (Dep V) → List Nat → St V → St V × List (Dep V) × List Nat
  | .done, acc, ws, st => (st, acc, ws)
  | .read s k, acc, ws, st =>
    let r := getEff g st.src [sigs acc ++ [s]] s st.ds
    execEff e (k r.2) (record acc s (curVer st.src r.1 s) r.2) ws { st with ds := r.1 }
  | .write i v next, acc, ws, st =>
    let st' := set g st i v
    let ws' := if v ≠ st.src.val i ∧ st'.effStatus e = .clean then ws ++ [i] else ws
    execEff e next acc ws' st'
  | .readU s k, acc, ws, st =>
    let r := getU g st.src [sigs acc] s st.ds
    execEff e (k r.2) acc ws { st with ds := r.1 }

/-- ScheduleEffect(effect, status) (sec-scheduleeffect), steps 5-6. -/
def scheduleEffect (st : St V) (e : Nat) (status : Status) : St V :=
  { st with
    effStatus := fset st.effStatus e (if st.effStatus e = .dirty then .dirty else status)
    sched := st.sched ++ [e] }

/-- One step of ScheduleSelfInvalidation (sec-scheduleselfinvalidation) for a source `i` that
  the run of effect `e` wrote, with ReachSelfInvalidation (sec-reachselfinvalidation) in
  closed form: `e` is scheduled `dirty` if it depends on `i` directly, `maybe-dirty` if it
  depends on `i` through deriveds. -/
def siStep (e : Nat) (st : St V) (i : Nat) : St V :=
  if directEff st (.src i) e then scheduleEffect st e .dirty
  else if affEff st (.src i) e then scheduleEffect st e .maybeDirty
  else st

/-- ScheduleSelfInvalidation (sec-scheduleselfinvalidation). -/
def selfInval (e : Nat) (ws : List Nat) (st : St V) : St V :=
  ws.foldl (siStep e) st

/-- Whether a dependency recorded for effect `e` no longer has the version it was read with
  (the condition of step 7.d of sec-updatereaction). -/
def staleDeps (st : St V) (e : Nat) : Bool :=
  (st.effDeps e).any (fun d => curVer st.src st.ds d.sig != d.ver)

/-- Step 4 of CommitDependencies (sec-commitdependencies) for effect `e`, which read `new`
  and had read `old`: `e` is added to the [[Reactions]] of the new dependencies and removed
  from those of the dropped ones (RemoveReaction, while the run of `e` is in progress). -/
def linkEff (e : Nat) (old new : List Sig) (ds : DSt V) : DSt V :=
  let ds := new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds
  old.foldl (fun a s => if s ∈ new then a else removeR g.variant [new] s (.eff e) a) ds

/-- The dependencies that CommitDependencies (step 3) records for an effect whose run read
  `acc`: in the specification, the versions that the first reads saw (step 4 of sec-get);
  in the variant `atCommit`, the versions at the end of the run (the value read is kept in
  the ghost field). -/
def commitVers (acc : List (Dep V)) (st : St V) : List (Dep V) :=
  match g.variant with
  | .spec => acc
  | .innermost => acc
  | .atCommit => acc.map (fun d => { d with ver := curVer st.src st.ds d.sig })
  | .keepDeps => acc

/-- Steps 7.a and 7.b of UpdateReaction (sec-updatereaction) for effect `e`, whose run read
  `acc`: [[HasRun]] becomes true, and CommitDependencies (sec-commitdependencies) records the
  reads with the versions that their first reads saw (step 4 of sec-get) and updates the
  [[Reactions]] lists. -/
def commitEff (e : Nat) (acc : List (Dep V)) (st : St V) : St V :=
  { st with ds := linkEff g e (sigs (st.effDeps e)) (sigs acc) st.ds,
            effDeps := fset st.effDeps e (commitVers g acc st), effRan := fset st.effRan e true }

/-- Step 7.c of UpdateReaction (sec-updatereaction): ScheduleSelfInvalidation
  (sec-scheduleselfinvalidation), if the effect is still clean and its run read and wrote
  signals. -/
def selfInvalIf (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) : St V :=
  if st.effStatus e = .clean ∧ acc.isEmpty = false ∧ ws.isEmpty = false then selfInval e ws st else st

/-- Step 7.d of UpdateReaction (sec-updatereaction): an effect that is still clean although a
  dependency it recorded has changed since it was read is scheduled `dirty`
  (sec-scheduleeffect). -/
def recheck (e : Nat) (st : St V) : St V :=
  if st.effStatus e = .clean ∧ staleDeps st e = true then scheduleEffect st e .dirty else st

/-- Step 5 of RunEffect (sec-runeffect): the status becomes clean before the function runs. -/
def runStart (e : Nat) (st : St V) : St V := { st with effStatus := fset st.effStatus e .clean }

/-- Steps 5 and 6 of RunEffect (sec-runeffect) for effect `e`: set it clean (step 5), then
  UpdateReaction: run its function, commit its dependencies (7.b), schedule it again if it
  invalidated itself (7.c) or if a dependency it recorded changed after it was read (7.d).
  The whole of RunEffect, with the children and the teardown, is `runEffect`
  (`Lifecycle.lean`). -/
def runEff (e : Nat) (st : St V) : St V :=
  let r : St V × List (Dep V) × List Nat := execEff g e (g.eff e) [] [] (runStart e st)
  let st4 := recheck e (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1))
  { st4 with log := st4.log ++ [e] }

end ops

end SvelteReactivity
