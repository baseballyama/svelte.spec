/-
  Annex D.1: the effect tree and the lifecycle of effects. RunEffect with its children and its
  teardown, CreateEffect, DestroyEffect, DestroyEffectChildren, RunTeardown with the teardown
  view, PauseEffect, ResumeEffect, SuspendOwnedEffects, ResumeOwnedEffects, and the flush
  (ProcessBatch, TraverseEffectTree, RunUserEffects, FlushBatch, Flush).

  Clause references: sec-reactivity-effect-records, sec-reactivity-effect-kinds,
  sec-createeffect, sec-runeffect, sec-runteardown, sec-teardown-view, sec-teardownwrite,
  sec-teardownvalue, sec-recordpreviousvalue, sec-destroyeffect, sec-destroyeffectchildren,
  sec-pauseeffect, sec-resumeeffect, sec-suspendownedeffects, sec-resumeownedeffects,
  sec-processbatch, sec-traverseeffecttree, sec-runusereffects, sec-flushbatch, sec-flush.
-/
import SvelteReactivity.Effects

namespace SvelteReactivity

set_option linter.unusedSectionVars false

/-- The children of effect `e` (its [[Children]] once created), in tree order: the effects
  whose [[Parent]] is `e` (sec-reactivity-effect-records). A child has a greater number than its
  parent (the numbering is a pre-order); an effect that does not is never created. -/
def children {V : Type} (g : Graph V) (e : Nat) : List Nat :=
  (List.range g.nEff).filter (fun c => decide (e < c) && decide (g.parent c = some e))

theorem mem_children {V : Type} (g : Graph V) {e c : Nat} :
    c ∈ children g e ↔ c < g.nEff ∧ e < c ∧ g.parent c = some e := by
  simp [children, List.mem_filter, List.mem_range]

variable {V : Type} [Inhabited V] [DecidableEq V]

section ops
variable (g : Graph V)

/-- The children that a run of `e` destroys before it starts (step 3 of sec-runeffect): for a
  block effect, those that are not branch effects; otherwise those that DestroyEffectChildren
  destroys, which are not root effects (step 2.b of sec-destroyeffectchildren). -/
def destroyable (e c : Nat) : Bool :=
  if g.kind e = .block then decide (g.kind c ≠ .branch) else decide (g.kind c ≠ .root)

/-! ### Teardowns -/

/-- The value of source `i` that a teardown sees (step 2 of sec-teardownvalue): its entry in
  TeardownView if it has one, its current value otherwise. Outside a flush TeardownView is null
  (step 1 creates an empty one, reactivity.effect.teardown-current-values-outside-flush). During a
  flush, the entry of a source is the value it had before the first write to it of the batch that
  wrote it last (steps 1 and 3 of sec-recordpreviousvalue, step 1 of sec-flushbatch, step 12 of
  sec-processbatch); a source that a teardown wrote has no entry until it is written again
  (sec-teardownwrite). -/
def viewSrc (st : St V) (i : Nat) : V :=
  if st.flushing = false then st.src.val i
  else match st.tview i with
    | some e => e.1
    | none => st.src.val i

/-- The value of a signal that a teardown sees (sec-teardownvalue): for a derived, the meaning of
  the derived for the values of the sources that the teardown sees (step 3.c). -/
def viewVal (st : St V) (s : Sig) : V :=
  trueVal g ⟨viewSrc st, st.src.ver⟩ s

/-- Call(teardown) (step 4 of sec-runteardown): its reads record no dependency (ActiveReaction is
  null, reactivity.get.teardown-untracked) and see the teardown view; its writes are Set, and
  perform TeardownWrite (step 1.a and step 4 of sec-internalset, step 2 of
  sec-recordpreviousvalue), which removes the entry of the source from TeardownView. The writes
  mark every effect that depends on the source, also the effect that RunEffect is about to run again
  when its own teardown or that of a child writes, although it is ActiveEffect (step 1.a of
  sec-markreactions): step 5 of RunEffect (`runStart`) makes it clean before it runs, so what remains
  is an entry of the schedule that a round visits without running it (Annex D.1). An exception
  thrown by a teardown ends it; the model does not propagate it (step 6 of sec-runteardown is not
  modelled, Annex D.1). -/
def runTd : Eff V → St V → St V
  | .done, st => st
  | .read s k, st => runTd (k (viewVal g st s)) st
  | .readU s k, st => runTd (k (viewVal g st s)) st
  | .write i v next, st =>
    let st' := set g st i v
    runTd next { st' with tview := fset st'.tview i none }
  | .throw, st => st

/-- RunTeardown (sec-runteardown) of effect `e`, called by DestroyEffect (`d` true, step 5 of
  sec-destroyeffect) or by RunEffect (`d` false, step 4 of sec-runeffect); `d` is recorded in the
  event only. The model sets [[Teardown]] to null once the teardown has been called, which
  RunTeardown does not do. In the specification RunEffect replaces [[Teardown]] only when the run
  completes normally (step 8.c of sec-runeffect). When the run throws and HandleError rethrows
  (no error boundary handles the exception), step 8 is skipped and the effect keeps the teardown
  that step 4 has already called, which the next run or the destruction of the effect calls again;
  and when an error boundary handles the exception by destroying its content, the effect among
  it, DestroyEffect calls that teardown again before step 8.c. Both break
  reactivity.inv.teardown-once, and svelte 5.59.2 behaves as the algorithm (Annex D.1 lists the
  change and reports the defect). The model follows the requirement; Theorem I depends on it. -/
def runTeardown (d : Bool) (e : Nat) (st : St V) : St V :=
  match st.td e with
  | none => st
  | some p => runTd g p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }

/-! ### Destroying effects -/

/-- Steps 3 to 6 of DestroyEffect (sec-destroyeffect) of `e`, once its children are destroyed:
  RemoveReaction for each dependency (no run is in progress), [[Destroyed]], RunTeardown. The model
  sets [[Destroyed]] before it calls the teardown (steps 5 and 6 are swapped): a teardown cannot
  run an effect, so nothing observes the difference. The [[Children]] of `e` are now empty
  (step 2.b of sec-destroyeffectchildren gives its surviving root children a null [[Parent]]),
  which `kidsGen` records. -/
def destroyTail (e : Nat) (st : St V) : St V :=
  let st2 : St V := { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds,
                              dead := fset st.dead e true }
  let st3 := runTeardown g true e st2
  { st3 with ev := st3.ev ++ [.destroy e], kidsGen := fset st3.kidsGen e (st3.kidsGen e + 1) }

/-- DestroyEffect (sec-destroyeffect): DestroyEffectChildren (step 2: the children that are not
  root effects, in order, each with its descendants first), then `destroyTail`. -/
def destroy (e : Nat) (st : St V) : St V :=
  destroyTail g e ((children g e).attach.foldl (fun a ⟨c, _⟩ =>
    if a.dead c = false ∧ g.kind c ≠ .root then destroy c a else a) st)
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp (by assumption)
  omega

/-- Destroy the children of `e` that satisfy `P` and are not destroyed, in order
  (sec-destroyeffectchildren, step 3 of sec-runeffect). -/
def destroyKids (P : Nat → Bool) (e : Nat) (st : St V) : St V :=
  (children g e).foldl (fun a c => if a.dead c = false ∧ P c = true then destroy g c a else a) st

/-! ### Creating and running effects -/

/-- A new effect in place of `c` (step 2 of sec-createeffect): no dependencies, `dirty`, not
  destroyed, not inert (its parent is running), no teardown, a child of its parent (`born`), and
  no run that threw (`failed`). -/
def fresh (c : Nat) (st : St V) : St V :=
  { st with dead := fset st.dead c false, inert := fset st.inert c false,
            paused := fset st.paused c false, susp := fset st.susp c false,
            td := fset st.td c none, effDeps := fset st.effDeps c [],
            effStatus := fset st.effStatus c .dirty, effRan := fset st.effRan c false,
            ev := st.ev ++ [.create c], failed := st.failed.filter (· ≠ c),
            born := fset st.born c st.kidsGen }

/-- Steps 3 to 8 of RunEffect (sec-runeffect) of `e`: destroy its children (step 3), call its
  teardown (step 4), set it clean and run UpdateReaction (steps 5 and 6, `runEff`), store the
  teardown that the run returns (step 8; a run that threw returns none). Step 3 empties the
  [[Children]] of `e` (but the branch children of a block effect), which `kidsGen` records; the
  model records it at the end (nothing reads it in between). -/
def runBody (e : Nat) (st : St V) : St V :=
  let st1 := destroyKids g (destroyable g e) e st
  let st2 := runTeardown g false e st1
  let st3 := runEff g e st2
  let tdn := if st3.exc = true then none else g.teardown e (st3.effDeps e)
  { st3 with td := fset st3.td e tdn, ev := st3.ev ++ [.run e tdn.isSome],
             kidsGen := fset st3.kidsGen e (st3.kidsGen e + 1) }

/-- CreateEffect (sec-createeffect) of child `c` by a run of its parent, if `c` does not exist:
  a user effect is scheduled (step 4.b), another effect runs (step 5, `run`). -/
def createStep (run : St V → St V) (c : Nat) (st : St V) : St V :=
  if st.dead c = true then
    if g.kind c = .user then { fresh c st with sched := (fresh c st).sched ++ [c] }
    else run (fresh c st)
  else st

/-- The boundary search of InvokeErrorBoundary (step 2 of sec-invokeerrorboundary), from effect
  `a` up the tree: the first effect of an error boundary that is not destroyed handles the
  exception if it has completed its first run (step 2.a.i; otherwise the exception propagates),
  by destroying its content, its children that are not root effects (sec-svelte-boundary: the
  boundary destroys the effects of its content; the `failed` snippet that it renders afterwards,
  in a microtask, is not modelled). With no such boundary, the exception propagates (step 3). The
  recursion goes to the [[Parent]] (step 2.b): the parent in the tree, which has a smaller number,
  unless `a` is a root effect that DestroyEffectChildren of its parent has left in place since `a`
  was created, whose [[Parent]] is null (step 2.b of sec-destroyeffectchildren, `kidsGen`). A
  destroyed effect keeps its [[Parent]] (sec-destroyeffect), so the search goes on through it. -/
def boundaryUp (a : Nat) (st : St V) : St V :=
  if g.boundary a = true ∧ st.dead a = false then
    if st.effRan a = true then
      destroyKids g (fun c => decide (g.kind c ≠ .root)) a
        { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) }
    else st
  else match g.parent a with
    | none => st
    | some p =>
      if _hp : p < a then
        if g.kind a = .root ∧ st.born a p ≠ st.kidsGen p then st else boundaryUp p st
      else st
termination_by a

/-- InvokeErrorBoundary(error, a) (sec-invokeerrorboundary), with the exception propagating
  (`exc`): if `a` is destroyed, the exception is dropped (step 1); otherwise the boundary search. -/
def invokeBoundary (a : Nat) (st : St V) : St V :=
  if st.dead a = true then { st with exc := false } else boundaryUp g a st

/-- HandleError (sec-handleerror) for effect `e`, whose run threw (step 8.b of
  sec-updatereaction). If `e` has not completed its first run and is not a user effect, the
  exception propagates to the code that created `e` (step 3): CreateEffect destroys `e` (step 5.c
  of sec-createeffect), and the run of the parent of `e` handles it as an exception of its own
  run, that is with InvokeErrorBoundary from the parent (the model runs the children of an effect
  after its run, see `runEffect`); a top-level effect propagates it out of the flush. Otherwise
  InvokeErrorBoundary from `e` (step 4). -/
def handleError (e : Nat) (st : St V) : St V :=
  if st.effRan e = false ∧ g.kind e ≠ .user then
    let st1 := destroy g e { st with exc := false }
    match g.parent e with
    | none => { st1 with exc := true }
    | some p => invokeBoundary g p { st1 with exc := true }
  else invokeBoundary g e st

/-- RunEffect (sec-runeffect) of effect `e`, outside any run: `runBody`, then, if the run threw,
  HandleError (step 8.b of sec-updatereaction); otherwise the run creates the children of `e` that
  do not exist (sec-createeffect), in tree order, while `e` exists and no exception propagates. The
  model creates them when the run of `e` has committed its dependencies instead of while its
  function runs: their runs are not nested in the run of `e`, and a run that throws creates no
  child. -/
def runEffect (e : Nat) (st : St V) : St V :=
  if st.dead e = true then st else
  let st1 := runBody g e st
  if st1.exc = true then handleError g e st1 else
  (children g e).attach.foldl (fun a ⟨c, _⟩ =>
    if a.exc = false ∧ a.dead e = false then createStep g (runEffect c) c a else a) st1
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp (by assumption)
  omega

/-- Visiting an effect during a flush: step 2.e of TraverseEffectTree (sec-traverseeffecttree)
  and step 1.d of RunUserEffects (sec-runusereffects). A destroyed or inert effect is skipped
  (steps 2.b and 1.a). While an exception propagates, nothing is visited: the traversal and
  RunUserEffects have ended abruptly. -/
def visit (st : St V) (e : Nat) : St V :=
  if st.exc = true then st else
  if st.live e = true then
    let r := isDirtyEff g st e
    if r.1 = true then runEffect g e r.2 else r.2
  else st

/-- The effects that the traversal of a flush visits (sec-traverseeffecttree), in tree order:
  all but the user effects. The model enters every branch (see Annex D.1). -/
def travList : List Nat := (List.range g.nEff).filter (fun e => decide (g.kind e ≠ .user))

/-- The user effects, in tree order: those that the traversal collects (step 2.d of
  sec-traverseeffecttree) and RunUserEffects runs (sec-runusereffects). -/
def userList : List Nat := (List.range g.nEff).filter (fun e => decide (g.kind e = .user))

/-- The user effects that RunUserEffects of a batch runs (sec-runusereffects), given the state
  when the traversal ends: those that exist, are not inert and are not clean then, in tree order.
  A user effect that the writes of these user effects invalidate runs in the next batch
  (reactivity.effect.invalidated-during-user-effects). A user effect that they destroy and create
  again is not deferred: the list is taken from the static tree, so the model runs it in the same
  batch, whereas reactivity.effect.nested-user-order runs it in the next batch (a simplification,
  sec-annex-d-lean-rows-05-07-once). -/
def userRun (st : St V) : List Nat :=
  (userList g).filter (fun e => st.live e && decide (st.effStatus e ≠ .clean))

/-- One traversal of a batch: an iteration of step 5 of ProcessBatch (sec-processbatch). The
  traversal (sec-traverseeffecttree) visits the block, render, pre, branch and root effects in tree
  order, so an effect that a write of the traversal invalidates runs in the same traversal if the
  traversal has not visited it yet (reactivity.effect.invalidated-during-traversal); an effect
  that it invalidates and has visited stays scheduled, and runs in the next batch, after the user
  effects (step 7). The effects that ScheduleEffect schedules during the traversal (steps 7.c and
  7.d of sec-updatereaction) are in the batch being processed: `again` records them, and the batch
  is traversed again. Since the traversal visits every effect, the effects that the batch had
  scheduled are cleared from the schedule first (ResolveRoots, step 3 of sec-resolveroots). -/
def pass (st : St V) : St V :=
  (travList g).foldl (visit g) { st with sched := [], again := false }

/-- Step 12 of ProcessBatch: the entries of TeardownView that the next batch (whose [[Previous]] is
  `p`) has not recorded with the same version are removed. -/
def prune (t p : Nat → Option (V × Nat)) : Nat → Option (V × Nat) :=
  fun i => match t i, p i with
    | some e, some f => if e.2 = f.2 then some e else none
    | _, _ => none

/-- The end of a batch: steps 6 to 12 of ProcessBatch (sec-processbatch). CurrentBatch becomes
  null (step 6), so the writes from now on go to a new batch, whose [[Previous]] starts empty; the
  user effects of `userRun` run in tree order (step 9, sec-runusereffects); the entries of
  TeardownView that the new batch does not share are removed (step 12). Since the traversals
  visited every effect, the effects that an earlier flush dropped (`held`) have been visited. -/
def commit (st : St V) : St V :=
  let st2 := (userRun g st).foldl (visit g) { st with prev := fun _ => none }
  { st2 with tview := prune st2.tview st2.prev, held := [], mid := false }

/-- One step of a flush, which the round limit counts (step 5.a of sec-processbatch): a traversal
  of the batch, and, if it scheduled nothing in the batch, the end of the batch. Otherwise the
  next step traverses the same batch again (`mid`). -/
def step (st : St V) : St V :=
  let st1 := pass g st
  if st1.exc = true then st1 else
  if st1.again = true then { st1 with mid := true } else commit g st1

/-- Result of a flush. -/
inductive Outcome (V : Type) where
  | ok (st : St V)
  /-- `effect_update_depth_exceeded` (batch.depth-exceeded). -/
  | depthExceeded (st : St V)
  /-- An exception of an effect that no error boundary handled
    (reactivity.error.effect-no-boundary). -/
  | error (st : St V)

/-- The batches of a flush (step 3 of sec-flushbatch), with at most `limit` traversals (the round
  limit of batch.depth-limit). The flush ends when no batch has anything scheduled and no batch is
  being processed. -/
def flushLoop : Nat → St V → Outcome V
  | 0, st => if st.sched = [] ∧ st.mid = false then .ok st else .depthExceeded st
  | n + 1, st => if st.sched = [] ∧ st.mid = false then .ok st else
    let st1 := step g st
    if st1.exc = true then .error st1 else flushLoop n st1

/-- The effects that a flush that ends with an exception leaves pending: those that exist, are not
  inert and are not clean. -/
def pending (st : St V) : List Nat :=
  (List.range g.nEff).filter (fun e => st.live e && decide (st.effStatus e ≠ .clean))

/-- Flush (sec-flush, sec-flushbatch): TeardownView is created from the [[Previous]] of the pending
  batch (step 1 of sec-flushbatch), the batches are processed, and TeardownView is dropped and
  CurrentBatch is null (step 4). When the round limit is reached, `effect_update_depth_exceeded`
  propagates out of ProcessBatch (step 5.a of sec-processbatch, with no error boundary) and the
  flush ends (step 3.b of sec-flushbatch): the batch is dropped, so its scheduled effects keep
  their status but are no longer scheduled, and do not run in a later flush that has nothing new
  to flush (reactivity.error.effect-no-boundary-ends-flush). The instrumentation `held` records
  them. An exception of an effect that no error boundary handles ends the flush in the same way
  (reactivity.error.effect-no-boundary). No exception propagates when a flush starts (`exc` is
  instrumentation of the propagation within one operation). -/
def flush (n : Nat) (st : St V) : Outcome V :=
  match flushLoop g n { st with flushing := true, tview := st.prev, mid := false, exc := false } with
  | .ok st' => .ok { st' with flushing := false, prev := fun _ => none }
  | .depthExceeded st' =>
    .depthExceeded { st' with flushing := false, prev := fun _ => none, mid := false, sched := [],
                              held := st'.held ++ pending g st' }
  | .error st' =>
    .error { st' with flushing := false, prev := fun _ => none, mid := false, sched := [],
                      held := st'.held ++ pending g st', exc := false }

/-! ### Operations outside a flush -/

/-- DestroyEffect of effect `e` from outside a flush (an `$effect.root` cleanup function, `unmount`,
  or the end of the outros of a paused subtree, step 3 of sec-pauseeffect). -/
def destroyTop (e : Nat) (st : St V) : St V :=
  if st.dead e = true then st else destroy g e st

/-- CreateEffect (sec-createeffect) of a top-level effect `e` from outside a flush (`mount`,
  `$effect.root` in an event handler), if it does not exist (it was never created, or it was
  destroyed: the model gives the new effect the same number). As in `init`, the effect is
  scheduled and runs in the next flush; in the specification an effect that is not a user effect
  runs at once (step 5 of sec-createeffect, reactivity.effect.pre-during-init). -/
def createTop (e : Nat) (st : St V) : St V :=
  if st.dead e = true ∧ g.parent e = none ∧ e < g.nEff then
    { fresh e st with sched := (fresh e st).sched ++ [e] }
  else st

/-- Step 2 of PauseEffect (sec-pauseeffect): [[Inert]] on `e` and its descendants, stopping at
  root effects. -/
def pauseRec (e : Nat) (st : St V) : St V :=
  (children g e).attach.foldl (fun a ⟨c, _⟩ => if g.kind c = .root then a else pauseRec c a)
    { st with inert := fset st.inert e true }
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp (by assumption)
  omega

/-- PauseEffect (sec-pauseeffect), steps 1 and 2. Step 3 (the end of the outros) is
  `destroyTop`. -/
def pause (e : Nat) (st : St V) : St V :=
  if st.dead e = true then st else pauseRec g e { st with paused := fset st.paused e true }

/-- Step 2 of ResumeEffect (sec-resumeeffect) for the descendant `e` of `top`: unless `e` is the
  root of a subtree paused for its own reasons, an inert `e` becomes not inert and is scheduled
  (`maybe-dirty`) if it is not clean; then its children. -/
def resumeRec (top e : Nat) (st : St V) : St V :=
  if e ≠ top ∧ st.paused e = true then st else
  let st1 :=
    if st.inert e = true then
      let a : St V := { st with inert := fset st.inert e false }
      if a.effStatus e ≠ .clean ∧ a.dead e = false ∧ e < g.nEff then scheduleEffect a e .maybeDirty
      else a
    else st
  (children g e).attach.foldl (fun a ⟨c, _⟩ => resumeRec top c a) st1
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp (by assumption)
  omega

/-- ResumeEffect (sec-resumeeffect). -/
def resume (e : Nat) (st : St V) : St V :=
  resumeRec g e e { st with paused := fset st.paused e false }

/-- SuspendOwnedEffects (sec-suspendownedeffects) for one owned effect `e` of a derived that
  disconnects. The model has no owned effects (deriveds create no effects); it lets any effect be
  suspended, between flushes, so the theorems cover every time at which a derived can
  disconnect between flushes. An effect with no teardown is not suspended (step 1.a; abort
  signals are not modelled). The teardown is called directly and sees the current values
  (step 1.b); step 1.d sets [[Teardown]] to a function that does nothing, which the model
  represents by null: calling it does nothing, and a second suspension before the effect runs
  again, which the model skips, would only call it, the effect having no dependency and no child
  left but root effects (Annex D.1); the effect is removed from the [[Reactions]] of its
  dependencies and, in the specification, its [[Deps]] are emptied (step 1.e; the variant
  `keepDeps` keeps them); then its children are destroyed (step 1.f). -/
def suspend (e : Nat) (st : St V) : St V :=
  if st.dead e = true then st else
  match st.td e with
  | none => st
  | some p =>
    let st1 := runTd g p { st with td := fset st.td e none, ev := st.ev ++ [.suspend e] }
    let deps' := if g.variant = .keepDeps then st1.effDeps else fset st1.effDeps e []
    let st2 : St V := { st1 with
      ds := linkEff g e (sigs (st1.effDeps e)) [] st1.ds
      effDeps := deps'
      susp := fset st1.susp e true
      kidsGen := fset st1.kidsGen e (st1.kidsGen e + 1) }
    destroyKids g (fun c => decide (g.kind c ≠ .root)) e st2

/-- ResumeOwnedEffects (sec-resumeownedeffects) for a suspended effect `e`: it runs again
  (RunEffect), synchronously. The model unmarks it after the run instead of before (nothing
  reads the mark in between). The instrumentation `held` no longer lists `e`, which has run. An
  exception that no error boundary handles propagates, in the specification, out of
  ResumeOwnedEffects to the operation that reconnected the derived; the model drops it and the
  operation ends normally (Annex D.1 lists this). -/
def resumeOwned (e : Nat) (st : St V) : St V :=
  if st.susp e = true ∧ st.dead e = false ∧ e < g.nEff then
    let st' := runEffect g e st
    { st' with susp := fset st'.susp e false, held := st.held.filter (· ≠ e), exc := false }
  else st

/-- The initial state for given initial source values: no derived has run or is connected; the
  effects with no parent are created (`dirty`, sec-createeffect) and scheduled, and the others do
  not exist yet (their parents create them). -/
def init (vals : Nat → V) : St V where
  src := ⟨vals, fun _ => 0⟩
  ds := { val := fun _ => none, ver := fun _ => 0, deps := fun _ => [],
          status := fun _ => .dirty, runs := fun _ => 0, wv := 1,
          conn := fun _ => false, rx := fun _ => [] }
  effDeps := fun _ => []
  effStatus := fun e => if e < g.nEff ∧ g.parent e = none then .dirty else .clean
  effRan := fun _ => false
  sched := (List.range g.nEff).filter (fun e => decide (g.parent e = none))
  log := []
  dead := fun e => !(decide (e < g.nEff ∧ g.parent e = none))
  inert := fun _ => false
  paused := fun _ => false
  susp := fun _ => false
  td := fun _ => none
  flushing := false
  prev := fun _ => none
  tview := fun _ => none
  again := false
  mid := false
  exc := false
  failed := []
  ev := ((List.range g.nEff).filter (fun e => decide (g.parent e = none))).map .create
  held := []
  kidsGen := fun _ => 0
  born := fun _ _ => 0

end ops

end SvelteReactivity
