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

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Reachability over the [[Reactions]] edges -/

/-- Whether derived `k` is reached by MarkReactions from signal `s` through the
  [[Reactions]] lists. The edges are enumerated from the reaction's side: an edge from `t`
  to `k` is a dependency `t` of `k` such that `k` is in `t.[[Reactions]]`. An element of a
  [[Reactions]] list that is not also a recorded dependency is not followed (see
  `rx_sound` for why there is none in the reachable states). -/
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

/-- Call(effect.[[Fn]]) inside UpdateReaction (sec-updatereaction) for effect `e`:
  reads perform Get and AddDependency (the run in progress has read the signals of `acc`
  and the signal being read); writes perform Set, and a write that changes a source while
  the effect is still `clean` is appended to the run's [[Writes]] (step 8 of
  sec-internalset). -/
def execEff (e : Nat) : Eff V → List (Dep V) → List Nat → St V → St V × List (Dep V) × List Nat
  | .done, acc, ws, st => (st, acc, ws)
  | .read s k, acc, ws, st =>
    let r := getEff g st.src [sigs acc ++ [s]] s st.ds
    execEff e (k r.2) (record acc s (curVer st.src r.1 s) r.2) ws { st with ds := r.1 }
  | .write i v next, acc, ws, st =>
    let ws' := if v ≠ st.src.val i ∧ st.effStatus e = .clean then ws ++ [i] else ws
    execEff e next acc ws' (set g st i v)

/-- ScheduleEffect(effect, status) (sec-scheduleeffect), steps 5-6. -/
def scheduleEffect (st : St V) (e : Nat) (status : Status) : St V :=
  { st with
    effStatus := fset st.effStatus e (if st.effStatus e = .dirty then .dirty else status)
    sched := st.sched ++ [e] }

/-- ScheduleSelfInvalidation (sec-scheduleselfinvalidation) with ReachSelfInvalidation
  (sec-reachselfinvalidation) in closed form. -/
def selfInval (e : Nat) (ws : List Nat) (st : St V) : St V :=
  ws.foldl (fun st i =>
    if directEff st (.src i) e then scheduleEffect st e .dirty
    else if affEff st (.src i) e then scheduleEffect st e .maybeDirty
    else st) st

/-- Step 4 of CommitDependencies (sec-commitdependencies) for effect `e`, which read `new`
  and had read `old`: `e` is added to the [[Reactions]] of the new dependencies and removed
  from those of the dropped ones (RemoveReaction, while the run of `e` is in progress). -/
def linkEff (e : Nat) (old new : List Sig) (ds : DSt V) : DSt V :=
  let ds := new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds
  old.foldl (fun a s => if s ∈ new then a else removeR g.removal [new] s (.eff e) a) ds

/-- RunEffect (sec-runeffect) for effect `e`: set it clean, run its function, commit its
  dependencies with their versions at the end of the run (sec-commitdependencies), and
  schedule it again if it invalidated itself. -/
def runEff (e : Nat) (st : St V) : St V :=
  let st0 := { st with effStatus := fset st.effStatus e .clean }
  let r : St V × List (Dep V) × List Nat := execEff g e (g.eff e) [] [] st0
  let st1 : St V := r.1
  let acc : List (Dep V) := r.2.1
  let ws : List Nat := r.2.2
  let deps := acc.map (fun d => ({ sig := d.sig, ver := curVer st1.src st1.ds d.sig,
                                   val := curVal st1.src st1.ds d.sig } : Dep V))
  let st2 : St V := { st1 with ds := linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds,
                               effDeps := fset st1.effDeps e deps, effRan := fset st1.effRan e true }
  let st3 := if st2.effStatus e = .clean ∧ acc.isEmpty = false ∧ ws.isEmpty = false then selfInval e ws st2 else st2
  { st3 with log := st3.log ++ [e] }

/-- Visiting a scheduled effect during a flush: step 2.e of TraverseEffectTree
  (sec-traverseeffecttree) and step 1.d of RunUserEffects (sec-runusereffects). -/
def visit (st : St V) (e : Nat) : St V :=
  let r := isDirtyEff g st e
  if r.1 then runEff g e r.2 else r.2

/-- The effects to visit in a round: the scheduled ones, once each, in tree order. -/
def todo (st : St V) : List Nat :=
  (List.range g.nEff).filter (fun e => st.sched.contains e)

/-- One round of step 5 of ProcessBatch (sec-processbatch). -/
def round (st : St V) : St V :=
  (todo g st).foldl (visit g) { st with sched := [] }

/-- Result of a flush. -/
inductive Outcome (V : Type) where
  | ok (st : St V)
  /-- `effect_update_depth_exceeded` (batch.depth-exceeded). -/
  | depthExceeded (st : St V)

/-- Flush (sec-flush, sec-flushbatch): process rounds until nothing is scheduled, with at
  most `limit` rounds (the round limit of batch.depth-limit). -/
def flush : Nat → St V → Outcome V
  | 0, st => if st.sched = [] then .ok st else .depthExceeded st
  | n + 1, st => if st.sched = [] then .ok st else flush n (round g st)

/-- The initial state for given initial source values: no derived has run or is connected,
  every effect has been created and is scheduled (effects are created `dirty`,
  sec-createeffect). -/
def init (vals : Nat → V) : St V where
  src := ⟨vals, fun _ => 0⟩
  ds := { val := fun _ => none, ver := fun _ => 0, deps := fun _ => [],
          status := fun _ => .dirty, runs := fun _ => 0, wv := 1,
          conn := fun _ => false, rx := fun _ => [] }
  effDeps := fun _ => []
  effStatus := fun e => if e < g.nEff then .dirty else .clean
  effRan := fun _ => false
  sched := List.range g.nEff
  log := []

end ops

end SvelteReactivity
