/-
  Annex D.1, rows 05 and 07 of sec-annex-d-coverage (sec-annex-d-lean-rows-05-07-once): `#guard`
  checks of the run-once bound on the base machine.

  * `treeEv`: a `user` effect (0) whose run creates a `pre` child (1), both reading source 0. After
    a write to source 0, the flush runs the child in the traversal (sec-traverseeffecttree), then
    the user effect (sec-runusereffects), whose run destroys the child (step 3 of sec-runeffect)
    and creates it again, and the new child runs (step 5 of sec-createeffect). The number 1 runs
    twice, as two effects of the specification; the once automaton accepts the events. This is
    why Theorem D of Annex D.1 is stated for top-level effects only, and why `flush_runs_once`
    states the bound between creations.
  * `blockEv`: a block effect (0) with a branch child (1) and a render child (2) of the branch:
    when only the block depends on the source, its run keeps the branch (step 3 of sec-runeffect),
    and the branch and its child do not run.
  * `boundaryEv`: an error boundary (0, a block effect reading source 0) whose content (1, a
    render effect) throws when source 0 is 1: the run of the block destroys the content (step 3
    of sec-runeffect) and creates it again; the new content throws in its first run, HandleError
    destroys it (step 3 of sec-handleerror) and the boundary takes the exception
    (sec-invokeerrorboundary). No effect runs twice.
  * `selfEv`: a `user` effect that increments the source it reads while it is below 2 runs four
    times in one flush after a write of -1 (reactivity.set.self-invalidation): without the
    hypothesis `NoSets` the bound is false, and the automaton rejects the events.

  Clause references: reactivity.inv.termination, sec-createeffect, sec-runeffect,
  sec-traverseeffecttree, sec-runusereffects, sec-invokeerrorboundary,
  reactivity.set.self-invalidation.
-/
import SvelteReactivity.Rows0507OnceFlush

namespace SvelteReactivity.Once.Examples

open SvelteReactivity SvelteReactivity.Once

/-- The events of the second flush of a program (sec-flushbatch, `St.ev`): a first flush (the
  mount), a write of `v` to source 0 (sec-set), and a second flush (sec-flush). -/
def secondFlush (g : Graph Int) (v : Int) : Option (List Event) :=
  match flush g 100 (init g (fun _ => 0)) with
  | .ok st1 =>
    match flush g 100 (set g st1 0 v) with
    | .ok st2 => some (st2.ev.drop st1.ev.length)
    | .depthExceeded st2 => some (st2.ev.drop st1.ev.length)
    | .error st2 => some (st2.ev.drop st1.ev.length)
  | _ => none

/-- A `user` effect (0) whose run creates a `pre` child (1); both read source 0
  (sec-createeffect, effect.nested.rerun, sec-reactivity-effect-kinds). -/
def treeG : Graph Int :=
  { fn := fun _ => .pure 0,
    eff := fun _ => .read (.src 0) (fun _ => .done),
    nEff := 2,
    parent := fun e => if e = 1 then some 0 else none,
    kind := fun e => if e = 1 then .pre else .user }

/-- The events of the second flush of `treeG` after a write of 1 (reactivity.inv.termination,
  step 3 of sec-runeffect, step 5 of sec-createeffect). -/
def treeEv : Option (List Event) := secondFlush treeG 1

#guard treeEv == some [.run 1 false, .destroy 1, .run 0 false, .create 1, .run 1 false]
#guard (treeEv.bind (onceRun (fun _ => false))).isSome

/-- A block effect (0) reading source 0, its branch child (1) and a render effect (2) in the
  branch, reading source 1 (sec-reactivity-effect-kinds, sec-reactivity-effect-records). -/
def blockG : Graph Int :=
  { fn := fun _ => .pure 0,
    eff := fun e => if e = 0 then .read (.src 0) (fun _ => .done) else .read (.src 1) (fun _ => .done),
    nEff := 3,
    parent := fun e => if e = 1 then some 0 else if e = 2 then some 1 else none,
    kind := fun e => if e = 0 then .block else if e = 1 then .branch else .render }

/-- The events of the second flush of `blockG` after a write of 1: the block keeps its branch
  (step 3 of sec-runeffect). -/
def blockEv : Option (List Event) := secondFlush blockG 1

#guard blockEv == some [.run 0 false]
#guard (blockEv.bind (onceRun (fun _ => false))).isSome

/-- An error boundary (0, a block effect reading source 0) whose content (1, a render effect)
  throws when source 0 is 1 (sec-invokeerrorboundary, sec-handleerror). -/
def boundaryG : Graph Int :=
  { fn := fun _ => .pure 0,
    eff := fun e => if e = 0 then .read (.src 0) (fun _ => .done)
      else .read (.src 0) (fun v => if v = 1 then .throw else .done),
    nEff := 2,
    parent := fun e => if e = 1 then some 0 else none,
    kind := fun e => if e = 0 then .block else .render,
    boundary := fun e => e = 0 }

/-- The events of the second flush of `boundaryG` after a write of 1 (step 3 of sec-runeffect,
  step 3 of sec-handleerror, sec-invokeerrorboundary). -/
def boundaryEv : Option (List Event) := secondFlush boundaryG 1

#guard boundaryEv == some [.destroy 1, .run 0 false, .create 1, .run 1 false, .destroy 1]
#guard (boundaryEv.bind (onceRun (fun _ => false))).isSome

/-- A `user` effect that increments source 0 while it is below 2
  (reactivity.set.self-invalidation, step 7.c of sec-updatereaction). -/
def selfG : Graph Int :=
  { fn := fun _ => .pure 0,
    eff := fun _ => .read (.src 0) (fun v => if v < 2 then .write 0 (v + 1) .done else .done),
    nEff := 1 }

/-- The events of the second flush of `selfG` after a write of -1: four runs of the same effect
  (reactivity.set.self-invalidation; a counterexample to the bound of reactivity.inv.termination
  when a function sets a source). -/
def selfEv : Option (List Event) := secondFlush selfG (-1)

#guard selfEv == some [.run 0 false, .run 0 false, .run 0 false, .run 0 false]
#guard (selfEv.bind (onceRun (fun _ => false))).isNone

end SvelteReactivity.Once.Examples
