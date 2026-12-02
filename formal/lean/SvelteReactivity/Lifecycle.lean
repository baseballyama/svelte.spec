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
  TeardownView if it has one, its current value otherwise. Outside a flush TeardownView is empty
  (reactivity.effect.teardown-current-values-outside-flush). During a flush, the entry of a source
  is the value it had before the first write of the batch to it (sec-recordpreviousvalue, step 1
  of sec-flushbatch); while the user effects of a batch run, a source that they wrote has the
  value it had before their first write (step 3 of sec-recordpreviousvalue, step 12 of
  sec-processbatch); a source that a teardown wrote has no entry until it is written again
  (sec-teardownwrite). -/
def viewSrc (st : St V) (i : Nat) : V :=
  if st.flushing = false then st.src.val i
  else if st.tdrop i = some (st.src.ver i) then st.src.val i
  else
    let old := if st.src.ver i ≠ st.bsnap.ver i then st.bsnap.val i else st.src.val i
    match st.nsnap with
    | some n => if st.src.ver i ≠ n.ver i then n.val i else old
    | none => old

/-- The value of a signal that a teardown sees (sec-teardownvalue): for a derived, the meaning of
  the derived for the values of the sources that the teardown sees (step 3.c). -/
def viewVal (st : St V) (s : Sig) : V :=
  trueVal g ⟨viewSrc st, st.src.ver⟩ s

/-- Call(teardown) (step 4 of sec-runteardown): its reads record no dependency (ActiveReaction is
  null, reactivity.get.teardown-untracked) and see the teardown view; its writes are Set, and
  perform TeardownWrite (step 1.a and step 4 of sec-internalset, step 2 of
  sec-recordpreviousvalue). -/
def runTd : Eff V → St V → St V
  | .done, st => st
  | .read s k, st => runTd (k (viewVal g st s)) st
  | .readU s k, st => runTd (k (viewVal g st s)) st
  | .write i v next, st =>
    let st' := set g st i v
    runTd next { st' with tdrop := fset st'.tdrop i (some (st'.src.ver i)) }

/-- RunTeardown (sec-runteardown) of effect `e`, called by DestroyEffect (`d` true, step 5 of
  sec-destroyeffect) or by RunEffect (`d` false, step 4 of sec-runeffect); `d` is recorded in the
  event only. The model sets [[Teardown]] to null once the teardown has been called, which
  RunTeardown does not do: RunEffect replaces it after the run (step 8.c of sec-runeffect), and a
  destroyed effect never calls it again, so nothing observes the difference (Annex D.1 lists it). -/
def runTeardown (d : Bool) (e : Nat) (st : St V) : St V :=
  match st.td e with
  | none => st
  | some p => runTd g p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }

/-! ### Destroying effects -/

/-- Steps 3 to 6 of DestroyEffect (sec-destroyeffect) of `e`, once its children are destroyed:
  RemoveReaction for each dependency (no run is in progress), [[Destroyed]], RunTeardown. The model
  sets [[Destroyed]] before it calls the teardown (steps 5 and 6 are swapped): a teardown cannot
  run an effect, so nothing observes the difference. -/
def destroyTail (e : Nat) (st : St V) : St V :=
  let st2 : St V := { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds,
                              dead := fset st.dead e true }
  let st3 := runTeardown g true e st2
  { st3 with ev := st3.ev ++ [.destroy e] }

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
  destroyed, not inert (its parent is running), no teardown. -/
def fresh (c : Nat) (st : St V) : St V :=
  { st with dead := fset st.dead c false, inert := fset st.inert c false,
            paused := fset st.paused c false, susp := fset st.susp c false,
            td := fset st.td c none, effDeps := fset st.effDeps c [],
            effStatus := fset st.effStatus c .dirty, effRan := fset st.effRan c false,
            ev := st.ev ++ [.create c] }

/-- Steps 3 to 8 of RunEffect (sec-runeffect) of `e`: destroy its children (step 3), call its
  teardown (step 4), set it clean and run UpdateReaction (steps 5 and 6, `runEff`), store the
  teardown that the run returns (step 8). -/
def runBody (e : Nat) (st : St V) : St V :=
  let st1 := destroyKids g (destroyable g e) e st
  let st2 := runTeardown g false e st1
  let st3 := runEff g e st2
  let tdn := g.teardown e (st3.effDeps e)
  { st3 with td := fset st3.td e tdn, ev := st3.ev ++ [.run e tdn.isSome] }

/-- CreateEffect (sec-createeffect) of child `c` by a run of its parent, if `c` does not exist:
  a user effect is scheduled (step 4.b), another effect runs (step 5, `run`). -/
def createStep (run : St V → St V) (c : Nat) (st : St V) : St V :=
  if st.dead c = true then
    if g.kind c = .user then { fresh c st with sched := (fresh c st).sched ++ [c] }
    else run (fresh c st)
  else st

/-- RunEffect (sec-runeffect) of effect `e`, outside any run: `runBody`, then the run creates the
  children of `e` that do not exist (sec-createeffect), in tree order. The model creates them when
  the run of `e` has committed its dependencies instead of while its function runs: their runs are
  not nested in the run of `e`. -/
def runEffect (e : Nat) (st : St V) : St V :=
  if st.dead e = true then st else
  (children g e).attach.foldl (fun a ⟨c, _⟩ => createStep g (runEffect c) c a) (runBody g e st)
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp (by assumption)
  omega

/-- Visiting an effect during a flush: step 2.e of TraverseEffectTree (sec-traverseeffecttree)
  and step 1.d of RunUserEffects (sec-runusereffects). A destroyed or inert effect is skipped
  (steps 2.b and 1.a). -/
def visit (st : St V) (e : Nat) : St V :=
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
  A user effect that the writes of these user effects invalidate, or that they create, runs in the
  next batch (reactivity.effect.invalidated-during-user-effects,
  reactivity.effect.nested-user-order). -/
def userRun (st : St V) : List Nat :=
  (userList g).filter (fun e => st.live e && decide (st.effStatus e ≠ .clean))

/-- One batch: ProcessBatch (sec-processbatch). The traversal (step 5) visits the block, render,
  pre, branch and root effects in tree order, so an effect that a write of the traversal
  invalidates runs in the same traversal if the traversal has not visited it yet
  (reactivity.effect.invalidated-during-traversal); then the user effects of `userRun` run in
  tree order (step 9). Writes made from step 7 on go to the next batch, which starts when the user
  effects start (`nsnap`, `bsnap`). Since the round visits every effect, the effects that an
  earlier flush dropped (`held`) are visited too. -/
def round (st : St V) : St V :=
  let st1 := (travList g).foldl (visit g) { st with sched := [] }
  let st2 := (userRun g st1).foldl (visit g) { st1 with nsnap := some st1.src }
  { st2 with bsnap := st1.src, nsnap := none, held := [] }

/-- Result of a flush. -/
inductive Outcome (V : Type) where
  | ok (st : St V)
  /-- `effect_update_depth_exceeded` (batch.depth-exceeded). -/
  | depthExceeded (st : St V)

/-- The batches of a flush (step 3 of sec-flushbatch), with at most `limit` rounds (the round
  limit of batch.depth-limit). -/
def flushLoop : Nat → St V → Outcome V
  | 0, st => if st.sched = [] then .ok st else .depthExceeded st
  | n + 1, st => if st.sched = [] then .ok st else flushLoop n (round g st)

/-- Flush (sec-flush, sec-flushbatch): TeardownView is created from the pending batch (step 1 of
  sec-flushbatch: no source has been written by a teardown yet), the batches are processed, and
  TeardownView is dropped (step 4); the next batch starts with the current values. When the round
  limit is reached, `effect_update_depth_exceeded` propagates out of ProcessBatch (step 5.a of
  sec-processbatch, with no error boundary) and the flush ends (step 3.b of sec-flushbatch): the
  batch is dropped, so its scheduled effects keep their status but are no longer scheduled, and
  do not run in a later flush that has nothing new to flush
  (reactivity.error.effect-no-boundary-ends-flush). The instrumentation `held` records them. -/
def flush (n : Nat) (st : St V) : Outcome V :=
  match flushLoop g n { st with flushing := true, tdrop := fun _ => none } with
  | .ok st' => .ok { st' with flushing := false, bsnap := st'.src }
  | .depthExceeded st' =>
    .depthExceeded { st' with flushing := false, bsnap := st'.src, sched := [], held := st'.held ++ st'.sched }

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
      susp := fset st1.susp e true }
    destroyKids g (fun c => decide (g.kind c ≠ .root)) e st2

/-- ResumeOwnedEffects (sec-resumeownedeffects) for a suspended effect `e`: it runs again
  (RunEffect), synchronously. The model unmarks it after the run instead of before (nothing
  reads the mark in between). The instrumentation `held` no longer lists `e`, which has run. -/
def resumeOwned (e : Nat) (st : St V) : St V :=
  if st.susp e = true ∧ st.dead e = false ∧ e < g.nEff then
    let st' := runEffect g e st
    { st' with susp := fset st'.susp e false, held := st.held.filter (· ≠ e) }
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
  bsnap := ⟨vals, fun _ => 0⟩
  nsnap := none
  tdrop := fun _ => none
  ev := ((List.range g.nEff).filter (fun e => decide (g.parent e = none))).map .create
  held := []

end ops

end SvelteReactivity
