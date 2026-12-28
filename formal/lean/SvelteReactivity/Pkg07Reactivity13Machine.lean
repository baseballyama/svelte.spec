/-
  Annex D.1, package 07-reactivity-13: the algorithms of batches, statuses and traversals on a dynamic effect
  tree with paused subtrees and root effects inside it.

  `Pkg07Reactivity03Machine.lean` decides by versions which effects a flush runs. This machine has what decides it in
  the algorithms: the [[Status]] of every effect, also of branch and root effects; the current batch with [[Scheduled]]
  and [[Unprocessed]]; MarkReactions through the edges of the last run that ended, and WeakenPreviousMarks;
  ResolveRoots; TraverseEffectTree, which skips clean and inert parts of the tree; RunUserEffects; TraversalUpdates; and
  PauseEffect and ResumeEffect. A run can create effects of every kind (also with another parent than ActiveEffect, as the
  evaluation of a derived does), write, assign deriveds, call `flushSync()`, and destroy, pause or resume any effect.
  The sources and deriveds are those of `MachineDerived.lean`.

  Six steps follow the corrections that this package proposed (each was a defect of the text or of svelte 5.59.2):
  a root effect is never created inert (step 2 of sec-createeffect); a re-run of a block effect detaches its root
  children (step 3 of sec-runeffect); step 6.b of sec-createeffect makes the branch effects below the new effect clean before
  it schedules the effects below it; a run that throws performs WeakenPreviousMarks too (step 8 of sec-updatereaction);
  step 7.e of sec-updatereaction also finds a derived that is not up to date; an exception that ends a flush makes every
  branch and root effect clean (step 3.b of sec-flushbatch).

  Clause references: sec-createeffect, sec-runeffect, sec-updatereaction, sec-weakenpreviousmarks, sec-commitdependencies,
  sec-runteardown, sec-destroyeffect, sec-destroyeffectchildren, sec-pauseeffect, sec-resumeeffect, sec-internalset,
  sec-markreactions, sec-scheduleeffect, sec-flushbatch, sec-processbatch, sec-resolveroots, sec-traverseeffecttree,
  sec-runusereffects, sec-flush, sec-isdirty.
-/
import SvelteReactivity.MachineEffectProofs

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX)

/-- [[Kind]] of an effect (sec-reactivity-effect-kinds); `sync` stands for `pre` and `render`. -/
inductive EK where
  | user | sync | block | branch | root
  deriving DecidableEq, Repr

/-- [[Status]] (sec-reactivity-reactions). -/
inductive St where
  | clean | maybe | dirty
  deriving DecidableEq, Repr

/-- Branch and root effects: their [[Status]] is the mark of ResolveRoots, and they run with ActiveReaction null. -/
def EK.br : EK → Bool
  | .branch | .root => true
  | _ => false

/-- The function of an effect:
  * `ret td`: it returns, with a teardown (the writes it makes) or none; `throw`: it throws;
  * `read`, `readU`: Get, tracked or in `untrack`; `write`: Set of a source; `assign`: AssignDerived;
  * `spawn t k`: CreateEffect of template `t` with ActiveEffect as the parent; `k` receives the effect;
  * `spawnAt p t k`: the same with parent `p`, as for an effect that the evaluation of a derived with owner `p` creates;
  * `flush`: `flushSync()`; `destroy e`, `pause e`, `resume e`: DestroyEffect, steps 1 and 2 of PauseEffect, ResumeEffect;
  * `kids k`: `k` receives the [[Children]] of ActiveEffect (a block effect knows its branches);
  * `out v`: `console.log(v)`. -/
inductive P (V X : Type) where
  | ret (td : Option (List (Nat × V)))
  | throw
  | read (s : Sig) (k : Except X V → P V X)
  | readU (s : Sig) (k : Except X V → P V X)
  | write (i : Nat) (v : V) (next : P V X)
  | assign (d : Nat) (v : V) (next : P V X)
  | spawn (t : Nat) (k : Nat → P V X)
  | spawnAt (p t : Nat) (k : Nat → P V X)
  | flush (next : P V X)
  | destroy (e : Nat) (next : P V X)
  | pause (e : Nat) (next : P V X)
  | resume (e : Nat) (next : P V X)
  | kids (k : List Nat → P V X)
  | out (v : V) (next : P V X)

/-- An effect record (sec-reactivity-effect-records): `own` marks the root of a paused subtree (step 1 of
  sec-pauseeffect), `ran` says that a run has ended, `runs` counts the runs that started. `st` is the status that the
  batches have given the effect; `left` is the status with which an exception that ended an operation left it, and counts
  while `st` is `clean` (`Ef.status`). -/
structure Ef (V X : Type) where
  k : EK
  t : Nat
  parent : Option Nat
  kids : List Nat
  deps : List (Dep (Except X V))
  st : St
  inert : Bool
  own : Bool
  dead : Bool
  ran : Bool
  td : Option (List (Nat × V))
  runs : Nat
  left : Option St

/-- [[Status]] (sec-reactivity-effect-records). -/
def Ef.status {V X : Type} (r : Ef V X) : St := if r.k.br || decide (r.st ≠ .clean) then r.st else r.left.getD .clean

/-- A run record in progress (sec-updatereaction): [[Reads]] with their versions, [[Writes]], [[Start]], and the saved
  ActiveEffect and ActiveReaction. -/
structure Fr (V X : Type) where
  e : Nat
  acc : List (Dep (Except X V))
  ws : List Sig
  start : Nat
  sact : Option Nat
  sar : Option Nat

/-- A ProcessBatch in progress (sec-processbatch): the batch; `effs`: the collected user effects not visited yet;
  `ups`: TraversalUpdates; `roots`, `nested`: what ResolveRoots returned and step 5.c has not visited yet; `todo`: the
  position of the traversal, innermost first: for each effect that was entered, the children visited so far. -/
structure Pf where
  b : Nat
  effs : List Nat
  ups : List Nat
  roots : List Nat
  nested : List Nat
  todo : List (Nat × List Nat)

/-- Events (instrumentation): an effect is created, a run starts, a run ends (with the signals it read outside
  `untrack`), a teardown is called, an effect is destroyed, user code asks for a destruction,
  an effect is paused, a value is logged. -/
inductive Ev (V : Type) where
  | create (e t : Nat)
  | start (e : Nat)
  | stop (e : Nat) (reads : List Sig)
  | teardown (e : Nat)
  | destroy (e : Nat)
  | ask (e : Nat)
  | pause (e : Nat)
  | log (v : V)

/-- The state:
  * `cur`, `sched`, `unproc`: CurrentBatch with [[Scheduled]] and [[Unprocessed]]; `bn`: the number of the next batch;
  * `view`, `proc`: ViewBatch and ProcessingBatch; `coll`: CollectedEffects and TraversalUpdates are not null;
  * `frames`: the ProcessBatch operations in progress, `stk`: the runs in progress, innermost first;
  * `fresh`: the effects whose first run is in progress and that are not in [[Children]] yet, with FlushCount at their
    creation (step 5.a of sec-createeffect); `nfl`: FlushCount; `count`: the flush round counter;
  * `act`, `ar`: ActiveEffect and ActiveReaction;
  * `exc`: an exception propagates; `lost`: the number of operations that an exception ended; `dry`: the machine ran out of
    fuel, so that the state stands for no state of an implementation; `ev`: the events. -/
structure TS (V X R : Type) where
  d : DS V X R
  effs : Nat → Option (Ef V X)
  next : Nat
  cur : Option Nat
  bn : Nat
  sched : List Nat
  unproc : List (Nat × St)
  view : Option Nat
  proc : Option Nat
  coll : Bool
  frames : List Pf
  stk : List (Fr V X)
  fresh : List (Nat × Nat)
  nfl : Nat
  count : Nat
  act : Option Nat
  ar : Option Nat
  exc : Bool
  lost : Nat
  dry : Bool
  ev : List (Ev V)

/-- The static part: the graph of sources and deriveds; the kind of each template of effect; the function `prog t n` of
  the run number `n` of an effect of template `t` (plain variables can make runs differ); the round limit; and `evals`, the
  effects that deriveds create while the IsDirty that comes next in the state evaluates them (sec-isdirty), each with the
  owner of the derived as the parent and its template. `evals` is any function: the theorems hold for all
  choices, also for some that sec-executederived excludes. -/
structure G (V X R : Type) where
  x : XGraph V X R
  kind : Nat → EK
  prog : Nat → Nat → P V X
  limit : Nat
  evals : TS V X R → List (Option Nat × Nat) := fun _ => []

variable {V X R : Type}

/-- The initial state. -/
def TS.init (vals : Nat → V) : TS V X R :=
  { d := DS.init vals, effs := fun _ => none, next := 0, cur := none, bn := 0, sched := [], unproc := [], view := none,
    proc := none, coll := false, frames := [], stk := [], fresh := [], nfl := 0, count := 0, act := none, ar := none,
    exc := false, lost := 0, dry := false, ev := [] }

/-- Whether effect `e` exists and is not destroyed. -/
def TS.live (st : TS V X R) (e : Nat) : Bool := (st.effs e).any (fun r => !r.dead)

/-- [[Kind]] is `branch` or `root`. -/
def TS.brB (st : TS V X R) (e : Nat) : Bool := (st.effs e).any (·.k.br)

/-- [[Status]] is not `clean`. -/
def TS.nc (st : TS V X R) (e : Nat) : Bool := (st.effs e).any (fun r => r.status ≠ .clean)

/-- Whether a run of `e` is in progress. -/
def TS.running (st : TS V X R) (e : Nat) : Bool := st.stk.any (fun f => decide (f.e = e))

/-- Changes the record of effect `e`. -/
def upE (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) : TS V X R :=
  match st.effs e with
  | some r => { st with effs := oset st.effs e (f r) }
  | none => st

/-- Appends an event. -/
def emit (x : Ev V) (st : TS V X R) : TS V X R := { st with ev := st.ev ++ [x] }

/-- An exception propagates. -/
def raise (st : TS V X R) : TS V X R := { st with exc := true }

/-- Changes the ProcessBatch in progress. -/
def upF (f : Pf → Pf) (st : TS V X R) : TS V X R :=
  match st.frames with
  | [] => st
  | a :: fs => { st with frames := f a :: fs }

/-! ### Scheduling -/

/-- EnsureBatch (sec-ensurebatch). -/
def ensure (st : TS V X R) : TS V X R :=
  if st.cur.isSome then st else { st with cur := some st.bn, bn := st.bn + 1 }

/-- "If [[Status]] is not dirty, set it to `s`" (step 5 of sec-scheduleeffect). -/
def Ef.raiseTo (s : St) (r : Ef V X) : Ef V X := { r with st := if r.status = .dirty then .dirty else s, left := none }

/-- Step 3.b of ScheduleEffect (sec-scheduleeffect). -/
def addPair : List (Nat × St) → Nat → St → List (Nat × St)
  | [], e, p => [(e, p)]
  | (a, s) :: l, e, p => if a = e then (a, if s = .dirty then .dirty else p) :: l else (a, s) :: addPair l e p

/-- ScheduleEffect (sec-scheduleeffect). -/
def scheduleE (e : Nat) (s : St) (st0 : TS V X R) : TS V X R :=
  let st := ensure st0
  if st.view.isSome && decide (st.view ≠ st.cur) && decide (st.ar ≠ some e) then
    { st with unproc := addPair st.unproc e (if st.running e then s else .maybe) }
  else
    let s' := if decide (st.proc ≠ st.cur) && st.ar.isNone then .maybe else s
    { upE e (Ef.raiseTo s') st with sched := st.sched ++ [e] }

/-- Step 1 of MarkReactions (sec-markreactions) for an effect `e`: step 1.a passes over ActiveEffect while a run of it is in
  progress; step 1.d.ii collects `e` in TraversalUpdates, step 1.d.iii schedules it. An effect that an exception left `dirty`
  has never run (step 3.b of sec-flushbatch), so it has no dependency and is not marked: the test of `st` is enough. -/
def markOne (e : Nat) (s : St) (st : TS V X R) : TS V X R :=
  if st.running e && decide (st.act = some e) then st
  else if (st.effs e).any (fun r => r.st = .dirty) then st
  else match st.coll, st.frames with
    | true, f :: fs => { upE e (Ef.raiseTo s) st with frames := { f with ups := f.ups ++ [e] } :: fs }
    | _, _ => scheduleE e s st

/-- The effects in [[Reactions]] of `x`, or of a derived that depends on it, with the status that MarkReactions gives them:
  the edges are the dependencies of the last run of each effect that ended (sec-commitdependencies), so of its previous
  run while a run is in progress. -/
def affected (st : TS V X R) (x : Sig) : List (Nat × St) :=
  (List.range st.next).filterMap (fun e => match st.effs e with
    | some r =>
      if !r.dead && r.deps.any (fun dp => XM.reachB st.d x dp.sig) then
        some (e, if r.deps.any (fun dp => decide (dp.sig = x)) then .dirty else .maybe)
      else none
    | none => none)

/-- MarkReactions (sec-markreactions) of a change of `x`. -/
def markAll (x : Sig) (st : TS V X R) : TS V X R :=
  (affected st x).foldl (fun st p => markOne p.1 p.2 st) st

/-- Step 8 of InternalSet (sec-internalset): the write is recorded in the innermost run if ActiveEffect is a clean effect
  that is neither a branch nor a root effect. -/
def addW (x : Sig) (st : TS V X R) : TS V X R :=
  match st.stk, st.act with
  | f :: fs, some a =>
    if (st.effs a).any (fun r => !r.k.br && decide (r.status = .clean)) then { st with stk := { f with ws := f.ws ++ [x] } :: fs } else st
  | _, _ => st

section ops
variable [Inhabited V] [DecidableEq V] (g : G V X R)

/-- Set (sec-set, sec-internalset) of source `i`. -/
def wr (i : Nat) (v : V) (st : TS V X R) : TS V X R :=
  if g.x.srcEquals i v (st.d.sval i) then st else
  addW (.src i) (markAll (.src i) { ensure st with d := XM.setS g.x i v st.d })

/-- The writes of a teardown function, made with ActiveReaction null (step 4 of sec-runteardown). -/
def wrL (ws : List (Nat × V)) (st : TS V X R) : TS V X R :=
  { ws.foldl (fun st p => wr g p.1 p.2 st) { st with ar := none } with ar := st.ar }

/-- AssignDerived (sec-assignderived). -/
def asg (j : Nat) (v : V) (st : TS V X R) : TS V X R :=
  let d1 := XM.upd g.x j st.d
  let d2 := XM.assignStep g.x d1 j v
  if d2.dver j = d1.dver j then { st with d := d2 }
  else addW (.der j) (markAll (.der j) { ensure { st with d := d1 } with d := d2 })

/-- Records a read in the run in progress (step 4 of sec-get). -/
def record (s : Sig) (ver : Nat) (x : Except X V) (st : TS V X R) : TS V X R :=
  match st.stk with
  | [] => st
  | f :: fs => { st with stk := { f with acc := recordX f.acc s ver x } :: fs }

/-- Get (sec-get): the read is recorded if `tracked`. -/
def rd (tracked : Bool) (s : Sig) (st : TS V X R) : TS V X R × Except X V :=
  let r := XM.get g.x s st.d
  (if tracked then record s (r.1.curVer s) r.2 { st with d := r.1 } else { st with d := r.1 }, r.2)

/-- The graph as an argument of `XM.checkDepsE`, which reads only the sources and deriveds. -/
def G.mg : XM.MG V X R := { x := g.x, kind := fun _ => .root, prog := fun _ => .done none, limit := g.limit }

/-- IsDirty (sec-isdirty) of an effect. -/
def isDirty (e : Nat) (st : TS V X R) : Bool × TS V X R :=
  match st.effs e with
  | none => (false, st)
  | some r =>
    match r.status with
    | .clean => (false, st)
    | .dirty => (true, st)
    | .maybe =>
      let c := XM.checkDepsE g.mg r.deps st.d
      if c.1 then (true, { st with d := c.2 }) else (false, upE e (fun r => { r with st := .clean, left := none }) { st with d := c.2 })

/-! ### Runs -/

/-- RunTeardown (sec-runteardown). -/
def tear (e : Nat) (st : TS V X R) : TS V X R :=
  match st.effs e with
  | some r =>
    match r.td with
    | some ws => wrL g ws (emit (.teardown e) { st with effs := oset st.effs e { r with td := none } })
    | none => st
  | none => st

/-- Steps 5 and 6 of RunEffect (sec-runeffect) and steps 1 to 4 of UpdateReaction (sec-updatereaction); `a0` is the ActiveEffect
  saved by step 2 of RunEffect. -/
def startRun (e : Nat) (a0 : Option Nat) (st : TS V X R) : TS V X R :=
  match st.effs e with
  | some r =>
    { st with effs := oset st.effs e { r with st := .clean, left := none, runs := r.runs + 1 },
              stk := ⟨e, [], [], st.d.wv, a0, st.ar⟩ :: st.stk, act := some e,
              ar := if r.k.br then none else some e, ev := st.ev ++ [.start e] }
  | none => st

/-- WeakenPreviousMarks (sec-weakenpreviousmarks) for a run `f`. -/
def weaken (f : Fr V X) (st : TS V X R) : TS V X R :=
  if f.acc.any (fun dp => (match dp.sig with
      | .src _ => true
      | .der j => st.d.asg j) && decide (f.start < st.d.curVer dp.sig)) then st
  else { upE f.e (fun r => { r with st := if r.st = .dirty then .maybe else r.st }) st with
           unproc := st.unproc.map (fun p => if p.1 = f.e ∧ p.2 = .dirty then (p.1, .maybe) else p) }

/-- Steps 7.c to 7.e of UpdateReaction (sec-updatereaction), for an effect that is clean when its run `f` ends: `dirty` if
  the run wrote a source that it read or a signal that it read directly has another version than the run saw; `maybe` if a
  derived that it read is not up to date. -/
def selfInv (f : Fr V X) (st : TS V X R) : TS V X R :=
  if (st.effs f.e).any (fun r => r.st = .clean) then
    if f.ws.any (fun s => f.acc.any (fun dp => decide (dp.sig = s))) || f.acc.any (fun dp => decide (st.d.curVer dp.sig ≠ dp.ver)) then
      scheduleE f.e .dirty st
    else if f.acc.any (fun dp => !XM.freshB st.d dp.sig) then scheduleE f.e .maybe st
    else st
  else st

/-- Steps 7.f and 9 of UpdateReaction and step 7 of RunEffect: the run `f` is popped, its writes are passed to the enclosing
  run, and ActiveEffect and ActiveReaction are restored. -/
def popRun (f : Fr V X) (fs : List (Fr V X)) (pass : Bool) (st : TS V X R) : TS V X R :=
  { st with
    stk := match fs with
      | [] => []
      | f' :: fs' => if pass && f.sar.isSome && decide (f.sar ≠ some f.e) then { f' with ws := f'.ws ++ f.ws } :: fs' else f' :: fs',
    act := f.sact, ar := f.sar, ev := st.ev ++ [.stop f.e (f.acc.map (·.sig))] }

/-- The end of a run that returns with teardown `td` (step 7 of sec-updatereaction, steps 7 and 8 of sec-runeffect). -/
def commit (td : Option (List (Nat × V))) (st : TS V X R) : TS V X R :=
  match st.stk with
  | [] => st
  | f :: fs =>
    match st.effs f.e with
    | none => popRun f fs true st
    | some r =>
      if r.dead then
        match td with
        | some ws => wrL g ws (emit (.teardown f.e) (popRun f fs true st))
        | none => popRun f fs true st
      else popRun f fs true (selfInv f (weaken f (upE f.e (fun r => { r with deps := f.acc, ran := true, td := td }) st)))

/-- The end of a run that throws (step 8 of sec-updatereaction): the dependencies are committed, no re-run is scheduled,
  and the exception propagates. -/
def abrupt (st : TS V X R) : TS V X R :=
  match st.stk with
  | [] => raise st
  | f :: fs => raise (popRun f fs false (if st.live f.e then weaken f (upE f.e (fun r => { r with deps := f.acc, ran := true }) st) else st))

/-! ### The effect tree -/

/-- Steps 1 and 2 of CreateEffect (sec-createeffect): a new effect with [[Parent]] `par`. A root effect is not inert, also
  if its parent is. -/
def create (par : Option Nat) (t : Nat) (st : TS V X R) : TS V X R :=
  { st with
    effs := oset st.effs st.next
      { k := g.kind t, t := t, parent := par, kids := [], deps := [], st := .dirty,
        inert := decide (g.kind t ≠ .root) && par.any (fun p => (st.effs p).any (·.inert)), own := false, dead := false, ran := false,
        td := none, runs := 0, left := none },
    next := st.next + 1, ev := st.ev ++ [.create st.next t] }

/-- Step 6.a of CreateEffect (sec-createeffect). -/
def attach (par : Option Nat) (c : Nat) (st : TS V X R) : TS V X R :=
  match par with
  | some p => upE p (fun r => { r with kids := r.kids ++ [c] }) st
  | none => st

/-- Whether following [[Parent]] from `x`, at most `n` times, leads to `c` without passing an effect for which `stop` holds
  (`c` itself is not tested). -/
def climbs (stop : Ef V X → Bool) (st : TS V X R) (c : Nat) : Nat → Nat → Bool
  | 0, x => decide (x = c)
  | n + 1, x => decide (x = c) || match st.effs x with
    | some r => !stop r && match r.parent with
      | some p => climbs stop st c n p
      | none => false
    | none => false

/-- `c` and its descendants that no root effect separates from it. -/
def region (st : TS V X R) (c x : Nat) : Bool := climbs (fun r => decide (r.k = .root)) st c x x

/-- Step 6.b of CreateEffect (sec-createeffect) for a new effect `c` whose first run performed a flush: the branch effects of its
  region become clean, and its descendants that are not clean are scheduled. -/
def resched (c : Nat) (st : TS V X R) : TS V X R :=
  let l := (List.range st.next).filter (fun x => decide (x ≠ c) && climbs (fun _ => false) st c x x)
  let st1 := { st with effs := fun x => (st.effs x).map (fun r =>
    if r.k = .branch && region st c x then { r with st := .clean, left := none } else r) }
  l.foldl (fun s x => match s.effs x with
    | some r => if !r.k.br && !r.dead && decide (r.status ≠ .clean) then scheduleE x r.status s else s
    | none => s) st1

/-- Step 6 of CreateEffect (sec-createeffect) for an effect `c` that ran when it was created; `n0` is `flushes` (step 5.a). -/
def attachS (par : Option Nat) (c n0 : Nat) (st : TS V X R) : TS V X R :=
  let st1 := attach par c { st with fresh := st.fresh.tail }
  if st1.nfl ≠ n0 && st1.live c then resched c st1 else st1

/-- Step 2.b of DestroyEffectChildren (sec-destroyeffectchildren): a root child becomes independent. -/
def detach (c : Nat) (st : TS V X R) : TS V X R := upE c (fun r => { r with parent := none }) st

/-- Step 6 of DestroyEffect (sec-destroyeffect). -/
def markDead (e : Nat) (st : TS V X R) : TS V X R :=
  match st.effs e with
  | some r =>
    if r.dead then st else
    let st1 := match r.parent with
      | some p => upE p (fun r => { r with kids := r.kids.filter (fun x => x ≠ e) }) st
      | none => st
    emit (.destroy e) (upE e (fun r => { r with dead := true }) st1)
  | none => st

/-- Steps 1 and 2 of PauseEffect (sec-pauseeffect). Blocks pause branch effects; root effects are not paused. -/
def pauseE (e : Nat) (st : TS V X R) : TS V X R :=
  if (st.effs e).any (·.k = .root) then st else
  emit (.pause e) { st with effs := fun x => (st.effs x).map (fun r =>
      if region st e x then { r with inert := true, own := r.own || decide (x = e) } else r) }

/-- ResumeEffect (sec-resumeeffect): the subtrees that were paused for their own reasons stay paused. -/
def resumeE (e : Nat) (st : TS V X R) : TS V X R :=
  if (st.effs e).any (·.k = .root) then st else
  let inR := fun x => climbs (fun r => decide (r.k = .root) || r.own) st e x x
  let st1 := { st with effs := fun x => (st.effs x).map (fun r =>
      if inR x then { r with inert := false, own := r.own && decide (x ≠ e) } else r) }
  ((List.range st.next).filter inR).foldl (fun s x => if s.nc x then scheduleE x .maybe s else s) st1

/-! ### ResolveRoots -/

/-- Step 2.c and 2.d of ResolveRoots (sec-resolveroots), from `a`: the marks, the root effects that have a parent (`nested`)
  and the top of the tree if no ancestor was marked before (`roots`). -/
def climb : Nat → Nat → TS V X R → TS V X R
  | 0, _, st => st
  | n + 1, a, st =>
    match (st.effs a).bind (·.parent) with
    | none => upF (fun f => { f with roots := f.roots ++ [a] }) st
    | some p =>
      match st.effs p with
      | none => st
      | some r =>
        if r.k.br then
          if r.st ≠ .clean then st else
          let st1 := upE p (fun r => { r with st := .dirty }) st
          climb n p (if r.k = .root ∧ r.parent.isSome then upF (fun f => { f with nested := f.nested ++ [p] }) st1 else st1)
        else climb n p st

/-- Step 2 of ResolveRoots (sec-resolveroots); `sched` holds the effects not looked at yet. -/
def resolveL : List Nat → TS V X R → TS V X R
  | [], st => st
  | e :: es, st0 =>
    let st := { st0 with sched := es }
    resolveL es (if st.live e && st.nc e then climb (e + 1) e st else st)

/-! ### ProcessBatch -/

/-- Steps 1 to 4 of ProcessBatch (sec-processbatch). -/
def openB (b : Nat) (st : TS V X R) : TS V X R :=
  let st1 := st.unproc.foldl (fun s p => { upE p.1 (Ef.raiseTo p.2) s with sched := s.sched ++ [p.1] }) st
  { st1 with view := some b, proc := some b, coll := true, unproc := [], frames := ⟨b, [], [], [], [], []⟩ :: st.frames }

/-- Step 5.d of ProcessBatch (sec-processbatch). -/
def recollect (st : TS V X R) : TS V X R :=
  match st.frames with
  | [] => st
  | f :: fs => if st.cur = some f.b ∧ st.sched ≠ [] then
      { st with sched := st.sched ++ f.effs, frames := { f with effs := [] } :: fs } else st

/-- Steps 6 and 7 of ProcessBatch (sec-processbatch). -/
def commitB (st : TS V X R) : TS V X R :=
  match st.frames with
  | [] => st
  | f :: fs =>
    let st1 := { st with cur := if st.cur = some f.b then none else st.cur, coll := false, frames := { f with ups := [] } :: fs }
    if f.ups = [] then st1 else
    f.ups.foldl (fun s e => if s.nc e then scheduleE e .maybe s else s) (ensure st1)

/-- The tasks of the machine: RunEffect; the rest of a function; CreateEffect; DestroyEffect; step 2 of
  DestroyEffectChildren; Flush (sec-flush); the loop of FlushBatch; the loop of step 5 of ProcessBatch; step 5.c; the visit
  of an effect by TraverseEffectTree; RunUserEffects; the creations by the deriveds that the next IsDirty evaluates
  (`evals`), which come before each step of the traversal (`trav1`) and before each user effect (`users1`). -/
inductive T (V X : Type) where
  | runE (e : Nat)
  | exec (p : P V X)
  | spawn (par : Option Nat) (t : Nat)
  | destroyE (e : Nat)
  | kill (cs : List Nat)
  | fsync
  | flush
  | loop
  | trav
  | visit (c : Nat)
  | users
  | evals (l : List (Option Nat × Nat))
  | trav1
  | users1

/-- The position of the traversal after child `c` of the effect entered last has been reached. -/
def see (c : Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (p, seen) :: rest => (p, c :: seen) :: rest

/-- The traversal reaches the child `c`, and passes over its subtree. -/
def pass (c : Nat) (st : TS V X R) : TS V X R := upF (fun f => { f with todo := see c f.todo }) st

/-- The traversal reaches the child `c`, and its children are next (after `c` itself has been dealt with, which cannot
  change this position). -/
def enter (c : Nat) (st : TS V X R) : TS V X R := upF (fun f => { f with todo := (c, []) :: see c f.todo }) st

/-- The machine. Every step uses one unit of fuel; without fuel the machine gives up (`dry`). -/
def go : Nat → T V X → TS V X R → TS V X R
  | 0, _, st => { raise st with dry := true }
  | n + 1, .runE e, st =>
    match st.effs e with
    | none => st
    | some r =>
      if r.dead then st else
      let ks := if r.k = .block then r.kids.filter (fun c => !(st.effs c).any (·.k = .branch)) else r.kids
      let st1 := go n (.kill ks) { upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e }
      let st2 := tear g e st1
      if st2.exc || !st2.live e then { st2 with act := st.act } else
      go n (.exec (g.prog r.t r.runs)) (startRun e st.act st2)
  | n + 1, .exec p, st =>
    match p with
    | .ret td => commit g td st
    | .throw => abrupt st
    | .read s k => let r := rd g st.ar.isSome s st; go n (.exec (k r.2)) r.1
    | .readU s k => let r := rd g false s st; go n (.exec (k r.2)) r.1
    | .write i v next => go n (.exec next) (wr g i v st)
    | .assign j v next => go n (.exec next) (asg g j v st)
    | .spawn t k =>
      let st1 := go n (.spawn st.act t) st
      if st1.exc then abrupt st1 else go n (.exec (k st.next)) st1
    | .spawnAt p t k =>
      if st.live p then
        let st1 := go n (.spawn (some p) t) st
        if st1.exc then abrupt st1 else go n (.exec (k st.next)) st1
      else abrupt st
    | .flush next =>
      let st1 := go n .fsync st
      if st1.exc then abrupt st1 else go n (.exec next) st1
    | .destroy e next =>
      let st1 := go n (.destroyE e) (emit (.ask e) st)
      if st1.exc then abrupt st1 else go n (.exec next) st1
    | .pause e next => go n (.exec next) (pauseE e st)
    | .resume e next => go n (.exec next) (resumeE e st)
    | .kids k => go n (.exec (k ((st.act.bind st.effs).elim [] (·.kids)))) st
    | .out v next => go n (.exec next) (emit (.log v) st)
  | n + 1, .spawn par t, st =>
    let c := st.next
    if par.isNone && decide (g.kind t ≠ .root) then raise st else
    match g.kind t with
    | .user =>
      let st1 := create g par t st
      attach par c (match st1.coll, st1.frames with
        | true, f :: fs => { st1 with frames := { f with effs := f.effs ++ [c] } :: fs }
        | _, _ => scheduleE c .dirty st1)
    | .root =>
      let st2 := go n (.exec (g.prog t 0)) (startRun c st.act (create g par t (ensure st)))
      if st2.exc then go n (.destroyE c) st2 else attach par c st2
    | _ =>
      let st1 := create g par t st
      let st2 := go n (.exec (g.prog t 0)) (startRun c st.act { st1 with fresh := (c, st.nfl) :: st.fresh })
      if st2.exc then go n (.destroyE c) { st2 with fresh := st.fresh } else attachS par c st.nfl st2
  | n + 1, .destroyE e, st =>
    match st.effs e with
    | none => st
    | some r =>
      if r.dead then st else
      markDead e (tear g e (go n (.kill r.kids) (upE e (fun r => { r with kids := [] }) st)))
  | _ + 1, .kill [], st => st
  | n + 1, .kill (c :: cs), st =>
    go n (.kill cs) (if (st.effs c).any (·.k = .root) then detach c st else go n (.destroyE c) st)
  | n + 1, .fsync, st =>
    if st.cur = none then st else
    let st1 := go n .flush { st with nfl := st.nfl + 1 }
    if st1.exc then st1 else
    { st1 with view := if st.view = st.cur then none else st.view, proc := none, coll := false }
  | n + 1, .flush, st =>
    match st.cur with
    | none => st
    | some b =>
      let st1 := go n .loop (openB b st)
      if st1.exc then st1 else
      let st2 := go n .users (commitB st1)
      if st2.exc then st2 else go n .flush { st2 with frames := st2.frames.tail }
  | n + 1, .loop, st =>
    match st.frames with
    | [] => st
    | f :: _ =>
      if st.cur = some f.b ∧ st.sched ≠ [] then
        if g.limit < st.count then raise st else
        let st1 := go n .trav (resolveL st.sched { st with count := st.count + 1 })
        if st1.exc then st1 else go n .loop (recollect st1)
      else st
  | _ + 1, .evals [], st => st
  | n + 1, .evals (q :: l), st =>
    if q.1.any (fun p => !st.live p) then go n (.evals l) st else
    let st1 := go n (.spawn q.1 q.2) st
    if st1.exc then st1 else go n (.evals l) st1
  | n + 1, .trav, st =>
    let st1 := go n (.evals (g.evals st)) st
    if st1.exc then st1 else go n .trav1 st1
  | n + 1, .users, st =>
    let st1 := go n (.evals (g.evals st)) st
    if st1.exc then st1 else go n .users1 st1
  | n + 1, .trav1, st =>
    match st.frames with
    | [] => st
    | f :: fs =>
      match f.todo with
      | (p, seen) :: rest =>
        match ((st.effs p).elim [] (·.kids)).find? (fun c => !seen.contains c) with
        | none => go n .trav { st with frames := { f with todo := rest } :: fs }
        | some c =>
          let st1 := go n (.visit c) st
          if st1.exc then st1 else go n .trav st1
      | [] =>
        match f.roots, f.nested with
        | r :: rs, _ =>
          go n .trav (upE r (fun q => { q with st := .clean, left := none }) { st with frames := { f with roots := rs, todo := [(r, [])] } :: fs })
        | [], r :: rs =>
          if st.live r && st.nc r then
            go n .trav (upE r (fun q => { q with st := .clean, left := none }) { st with frames := { f with nested := rs, todo := [(r, [])] } :: fs })
          else go n .trav { st with frames := { f with nested := rs } :: fs }
        | [], [] => st
  | n + 1, .visit c, st =>
    match st.effs c with
    | none => pass c st
    | some r =>
      if r.k.br && decide (r.st = .clean) then pass c st
      else if r.inert then pass c st
      else if r.k.br then upE c (fun q => { q with st := .clean, left := none }) (enter c st)
      else if r.k = .user then upF (fun f => if f.effs.contains c then f else { f with effs := f.effs ++ [c] }) (enter c st)
      else
        let d := isDirty g c (enter c st)
        if d.1 then go n (.runE c) d.2 else d.2
  | n + 1, .users1, st =>
    match st.frames with
    | [] => st
    | f :: fs =>
      match f.effs with
      | [] => st
      | e :: es =>
        let st1 := { st with frames := { f with effs := es } :: fs }
        if st.live e && !(st.effs e).any (·.inert) then
          let d := isDirty g e st1
          if d.1 then
            let st2 := go n (.runE e) d.2
            if st2.exc then st2 else go n .users st2
          else go n .users d.2
        else go n .users st1

/-! ### Operations from outside -/

/-- An operation from outside any reaction: Set, AssignDerived, Get, `flushSync()`, the creation of a root effect
  (`mount`, `$effect.root`), the creation of an effect by a derived with the owner `p` that is evaluated outside (`mountAt`),
  the destruction of an effect (`unmount`, the function that `$effect.root` returns, the end of an outro),
  and the pause and the resumption of an effect. -/
inductive Op (V : Type) where
  | set (i : Nat) (v : V)
  | assign (j : Nat) (v : V)
  | get (s : Sig)
  | flush
  | mount (t : Nat)
  | mountAt (p t : Nat)
  | destroy (e : Nat)
  | pause (e : Nat)
  | resume (e : Nat)

/-- Step 3.b of FlushBatch (sec-flushbatch) for the effect records: every branch and root effect is clean, so that no mark of
  ResolveRoots is left; an effect that is `dirty` becomes `maybe-dirty`, so that MarkReactions does not pass over it, unless it
  has never run; the others keep their status. The batches have given no status since (`left`). -/
def Ef.leave (r : Ef V X) : Ef V X :=
  let s := if r.ran && decide (r.status = .dirty) then .maybe else r.status
  { r with st := .clean, left := if r.k.br then none else some s }

def unmark (effs : Nat → Option (Ef V X)) : Nat → Option (Ef V X) := fun e => (effs e).map Ef.leave

/-- The end of an operation: an exception that reached the top level drops the batches and the runs in progress
  (step 3.b of sec-flushbatch) and changes the statuses (`unmark`); otherwise the round counter is reset. -/
def settle (st : TS V X R) : TS V X R :=
  if st.exc then
    { st with effs := unmark st.effs, cur := none, sched := [], unproc := [], view := none, proc := none, coll := false, frames := [], stk := [],
              fresh := [], count := 0, act := none, ar := none, exc := false, lost := st.lost + 1 }
  else { st with count := 0 }

/-- What an operation does before `settle`; `n` is the fuel. -/
def opGo (n : Nat) : Op V → TS V X R → TS V X R
  | .set i v, st => wr g i v st
  | .assign j v, st => asg g j v st
  | .get s, st => (rd g false s st).1
  | .flush, st => go g n .fsync st
  | .mount t, st => if g.kind t = .root then go g n (.spawn none t) st else st
  | .mountAt p t, st => if st.live p then go g n (.spawn (some p) t) st else st
  | .destroy e, st => go g n (.destroyE e) (emit (.ask e) st)
  | .pause e, st => pauseE e st
  | .resume e, st => resumeE e st

/-- An operation from outside. -/
def step (n : Nat) (o : Op V) (st : TS V X R) : TS V X R := settle (opGo g n o st)

/-- A sequence of operations, each with its fuel. -/
def runs (ops : List (Nat × Op V)) (st : TS V X R) : TS V X R := ops.foldl (fun s o => step g o.1 o.2 s) st

/-- The states between the operations of a program. -/
inductive Reach : TS V X R → Prop where
  | init (vals : Nat → V) : Reach (TS.init vals)
  | step {st : TS V X R} (n : Nat) (o : Op V) : Reach st → Reach (step g n o st)

end ops

end SvelteReactivity.Pkg07Reactivity13
