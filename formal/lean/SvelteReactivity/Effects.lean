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
  /-- [[Previous]] of CurrentBatch, the batch that receives writes (sec-reactivity-batches): for
    each source written by the batch, its value and version before the batch's first write to it
    (step 1 of sec-recordpreviousvalue). Empty when there is no current batch. -/
  prev : Nat → Option (V × Nat)
  /-- The entries of TeardownView (sec-teardown-view) during a flush: initialized from the
    [[Previous]] of the batch that the flush starts with (step 1 of sec-flushbatch), set again by
    each write of a batch (step 3 of sec-recordpreviousvalue), removed by TeardownWrite
    (sec-teardownwrite), and pruned when the next batch starts (step 12 of sec-processbatch). -/
  tview : Nat → Option (V × Nat)
  /-- Whether ScheduleEffect has appended an effect to the [[Scheduled]] of the batch since the
    current traversal started (sec-scheduleeffect): step 5 of sec-processbatch then traverses the
    tree again before the user effects run. -/
  again : Bool
  /-- Whether the flush is between two traversals of one batch (step 5 of sec-processbatch): the
    last traversal scheduled effects in the batch, so the next step of the flush traverses the tree
    again before the user effects of the batch run. -/
  mid : Bool
  /-- Whether an exception is propagating (an abrupt completion, sec-reactivity-errors): the run of
    an effect threw and no error boundary has handled the exception yet. The operations in
    progress do nothing more until the operation that performed the flush, or the operation outside
    a flush, ends with the exception. -/
  exc : Bool
  /-- Instrumentation (not in the spec): the effects whose last run threw an exception (and that
    have not completed a run since, nor been created again). Such an effect is clean with the
    dependencies that its run read before the exception (step 8 of sec-updatereaction: no
    self-invalidation, no check of the versions), so it can have read a value that is no longer
    current, also when an error boundary handled the exception and the effect survived. The
    theorems leave these effects out. This is broader than the exclusions of
    reactivity.inv.no-lost-updates, which leave out only an effect that has not run since an
    exception escaped a flush: the requirement does not hold for the algorithm of
    sec-updatereaction there (Annex D.1, the example `lostAfterError`). The model never reads it. -/
  failed : List Nat
  /-- Instrumentation (not in the spec): the lifecycle events of the effects, in order. -/
  ev : List Event
  /-- Instrumentation (not in the spec): the effects of the batch that a flush dropped (step 3.b
    of sec-flushbatch, reactivity.error.effect-no-boundary-ends-flush), because the round limit
    stopped it or because an exception that no error boundary handled ended it, and that have
    not been visited since: a round of a later flush visits every effect, and ResumeOwnedEffects
    runs one. The model never reads it; the theorems exclude these effects, as
    reactivity.inv.no-lost-updates does. -/
  held : List Nat
  /-- For each effect, how many times its [[Children]] list has been emptied: by
    DestroyEffectChildren (step 2 of sec-destroyeffect, step 3 of sec-runeffect, step 1.f of
    sec-suspendownedeffects, the destruction of the content of an error boundary) or by step 3 of
    RunEffect for a block effect. With `born`, it gives the [[Parent]] of a root effect, which
    step 2.b of sec-destroyeffectchildren sets to null. -/
  kidsGen : Nat → Nat
  /-- For each effect, the value of `kidsGen` when it was created (sec-createeffect). A root
    effect `c` whose parent `p` has `kidsGen p ≠ born c p` was left in place by
    DestroyEffectChildren of `p`: its [[Parent]] is null (step 2.b of
    sec-destroyeffectchildren), so InvokeErrorBoundary stops at it (step 2.b of
    sec-invokeerrorboundary). -/
  born : Nat → Nat → Nat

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

/-- Step 1 of RecordPreviousValue (sec-recordpreviousvalue) for source `i`, before a write:
  [[Previous]] of the current batch records the value and version of `i` if it has no entry. -/
def recPrev (st : St V) (i : Nat) : Nat → Option (V × Nat) :=
  if st.prev i = none then fset st.prev i (some (st.src.val i, st.src.ver i)) else st.prev

/-- Step 3 of RecordPreviousValue (sec-recordpreviousvalue): during a flush, the entry of
  TeardownView for `i` becomes the entry of [[Previous]]. (In a teardown, step 2 replaces it by
  TeardownWrite, which `runTd` performs after the write.) -/
def recView (st : St V) (i : Nat) : Nat → Option (V × Nat) :=
  if st.flushing = true then fset st.tview i (recPrev st i i) else st.tview

/-- Set(source, value) = InternalSet(source, value, user) (sec-set, sec-internalset):
  a value that the source's equality function finds equal to the current one is not a change
  (step 1; the source keeps its value); otherwise RecordPreviousValue (step 4,
  sec-recordpreviousvalue), the source gets the value and a new version (step 5,
  sec-newversion), and its reactions are marked (step 7). -/
def set (st : St V) (i : Nat) (v : V) : St V :=
  if g.srcEquals i v (st.src.val i) = true then st else
  let w := st.ds.wv + 1
  mark g { st with src := ⟨fset st.src.val i v, fset st.src.ver i w⟩, ds := { st.ds with wv := w },
                   prev := recPrev st i, tview := recView st i } (.src i)

/-- Set(source, value) by the function of effect `e` while it runs: `e` is ActiveEffect, so
  MarkReactions passes over it (step 1.a of sec-markreactions): `e` keeps its [[Status]] and is not
  scheduled, also when its previous run read the source. Whether it runs again is decided at the
  end of the run (`selfInvalIf`, `recheck`). For every other reaction it is `set`. -/
def setBy (e : Nat) (st : St V) (i : Nat) (v : V) : St V :=
  let st1 := set g st i v
  { st1 with
    effStatus := fset st1.effStatus e (st.effStatus e)
    sched := st1.sched.filter (fun x => decide (x ≠ e) || decide (x ∈ st.sched)) }

/-- Step 4.a of IsDirty for an effect: check dependencies in order, bringing each
  derived up to date with UpdateDerived. -/
def checkDepsTop (σ : Src V) : List (Dep V) → DSt V → Bool × DSt V
  | [], ds => (false, ds)
  | d :: rest, ds =>
    match d.sig with
    | .src i => if σ.ver i = d.ver then checkDepsTop σ rest ds else (true, ds)
    | .der j =>
      let ds' := upd g σ [] j ds
      if ds'.ver j = d.ver then checkDepsTop σ rest ds' else (true, ds')

/-- IsDirty (sec-isdirty) for effect `e`. An effect that has not run yet is `dirty` (step 2 of
  sec-createeffect), so step 3 answers for it; an effect whose first run threw is compared with the
  versions that the run recorded, like any other (reactivity.derived.maybe-dirty-check). -/
def isDirtyEff (st : St V) (e : Nat) : Bool × St V :=
  match st.effStatus e with
  | .clean => (false, st)
  | .dirty => (true, st)
  | .maybeDirty =>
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
  and the signal being read); writes perform Set, which passes over `e` (`setBy`), and a write that
  changes a source is appended to the run's [[Writes]] if the effect is `clean` after MarkReactions
  (step 8 of sec-internalset, which comes after step 7; it is `clean` during its whole run here,
  because no other run is nested in it); untracked reads perform Get only. -/
def execEff (e : Nat) : Eff V → List (Dep V) → List Nat → St V → St V × List (Dep V) × List Nat
  | .done, acc, ws, st => (st, acc, ws)
  | .read s k, acc, ws, st =>
    let r := getEff g st.src [sigs acc ++ [s]] s st.ds
    execEff e (k r.2) (record acc s (curVer st.src r.1 s) r.2) ws { st with ds := r.1 }
  | .write i v next, acc, ws, st =>
    let st' := setBy g e st i v
    let ws' := if ¬ g.srcEquals i v (st.src.val i) = true ∧ st'.effStatus e = .clean then ws ++ [i] else ws
    execEff e next acc ws' st'
  | .readU s k, acc, ws, st =>
    let r := getU g st.src [sigs acc] s st.ds
    execEff e (k r.2) acc ws { st with ds := r.1 }
  | .throw, acc, ws, st => ({ st with exc := true }, acc, ws)

/-- ScheduleEffect(effect, status) (sec-scheduleeffect), steps 5-6. During the traversal of a
  batch (the only time the model calls it during a flush, from steps 7.c and 7.d of
  sec-updatereaction), the batch receiving the effect is the one being processed, so step 5 of
  sec-processbatch traverses the tree again (`again`). -/
def scheduleEffect (st : St V) (e : Nat) (status : Status) : St V :=
  { st with
    effStatus := fset st.effStatus e (if st.effStatus e = .dirty then .dirty else status)
    sched := st.sched ++ [e]
    again := true }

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

/-- Step 8 of UpdateReaction (sec-updatereaction) for effect `e`, whose run read `acc` and threw:
  CommitDependencies records the reads made before the exception (steps 8.c and 8.d); [[HasRun]]
  is not set (step 7.a is for a normal completion only), and there is no self-invalidation and no
  check of the versions (steps 7.c and 7.d). The model commits before HandleError, which RunEffect
  (`runEffect`) performs after the run, while step 8 performs HandleError (8.b) first and then
  CommitDependencies (8.c, 8.d). The two orders give the same state unless HandleError destroys the
  effect itself (an error boundary that destroys its content, the effect included):
  then step 1 of CommitDependencies does nothing and the destroyed effect keeps the [[Deps]] of its
  previous run, while here it has those of the failed run, and DestroyEffect removes it from their
  [[Reactions]]. In that case [[Connected]] can also differ: in the specification the run is still
  in progress while HandleError destroys the effect, so RemoveReaction (step 2 of
  sec-removereaction) keeps connected the deriveds that the run read, while here no run is in
  progress and they may be disconnected (with the status of step 2.c). This is a static reading
  of the two orders, not a theorem (Annex D.1 lists it). -/
def commitAbrupt (e : Nat) (acc : List (Dep V)) (st : St V) : St V :=
  { st with ds := linkEff g e (sigs (st.effDeps e)) (sigs acc) st.ds,
            effDeps := fset st.effDeps e (commitVers g acc st) }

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
  invalidated itself (7.c) or if a dependency it recorded changed after it was read (7.d); if the
  function threw, commit the dependencies read before the exception (step 8), which keeps
  propagating (`exc`).
  The whole of RunEffect, with the children and the teardown, is `runEffect`
  (`Lifecycle.lean`). -/
def runEff (e : Nat) (st : St V) : St V :=
  let r : St V × List (Dep V) × List Nat := execEff g e (g.eff e) [] [] (runStart e st)
  if r.1.exc = true then
    let st4 := commitAbrupt g e r.2.1 r.1
    { st4 with log := st4.log ++ [e], failed := st4.failed ++ [e] }
  else
  let st4 := recheck e (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1))
  { st4 with log := st4.log ++ [e], failed := st4.failed.filter (· ≠ e) }

end ops

end SvelteReactivity
