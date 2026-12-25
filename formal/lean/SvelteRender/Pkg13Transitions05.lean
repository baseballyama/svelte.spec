/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: what one transition run does, and when
  (sec-transition-run, sec-transition-events).

  The machine `St` extends the transition machine of `MotionUnits.lean`. It keeps its state (`UState`:
  elements, transition managers, transition runs, pending removals, the tree of removable units) and its
  functions for instantiation, GetTransitionConfiguration, the effect of StartRun and FinishRun on runs and
  managers, and destruction. It adds

  * a log in which every entry carries the number of its transition run, the clock time and the number of the
    step (the flush or the animation frame) that wrote it: the request of the run, the call of [[OnBegin]] with
    the start event, every call of `tick` and of `css` with both arguments, and the call of [[OnFinish]] with
    the end event;
  * the microtask queue of a flush: the call of a deferred configuration (sec-runtransition step 2.b) and the
    beginning of a delay (step 6.a) are tasks, which the flush drains after all its requests, so that only a
    run without delay and duration starts inside its request;
  * the calls of `css` (sec-startrun steps 5.a and 6, sec-runtransition step 6.a.ii), for any number of
    keyframes (sec-transitionkeyframes step 1);
  * configurations with optional properties (`Raw`), read with the defaults of sec-transition-configuration.

  An animation frame processes the due runs at the clock time of the frame, as `Rows091321Frame.lean`.

  `Reach` are the states after `mount` and any flushes and animation frames; the theorems of
  `Pkg13Transitions05Reqs.lean` are about the log of every such state, for every template, all
  configurations and every easing function.

  Simplifications: `<svelte:element>` keeps its tag and `later` content is not shown (both are in
  `MotionUnits.lean`); user code that `tick`, `css` and event handlers run does not change the state,
  and no effect writes state, so a flush never selects content again that it has begun to remove.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Rows091321TimingReach
import SvelteRender.Pkg13Transitions03

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg13Transitions05

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming keyframeProgress)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend UFn truthy)
open SvelteRender.MotionU.Rows091321 (tgt progR)
open SvelteRender.Pkg13Transitions03 (Raw mansOf)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## The log of the runs -/

/-- The transition events (sec-transition-events). -/
inductive EvName where
  | introstart | introend | outrostart | outroend
  deriving Repr, DecidableEq

/-- Why `tick` is called: at the beginning of the delay of an intro (sec-runtransition step 6.a.ii.1), on an
    animation frame (sec-startrun step 9), by FinishRun (sec-finishrun step 2), or by ResetRun (sec-resetrun). -/
inductive TickKind where
  | init | frame | final | reset
  deriving Repr, DecidableEq

/-- Why `css` is called: at the beginning of the delay of an intro (sec-runtransition step 6.a.ii.2), for a
    keyframe (sec-transitionkeyframes), or for an outro of duration 0 (sec-startrun step 5.a). -/
inductive CssKind where
  | init | key | still
  deriving Repr, DecidableEq

/-- What a run does.
    * `request el intro cfg deferred`: RunTransition is performed for the element `el`, with the configuration of index
      `cfg`, which a deferred configuration returns when `deferred` is true;
    * `begin ev`: StartRun calls [[OnBegin]], which dispatches the event `ev` (an animation has none);
    * `tick k t u`, `css k t u`: a call of the function with the arguments `t` and `u`;
    * `finish ev`: FinishRun calls the [[OnFinish]] of a run that has not been deactivated, which dispatches `ev`. -/
inductive Act (F : Type) where
  | request (el : Nat) (intro : Bool) (cfg : Nat) (deferred : Bool)
  | begin (ev : Option EvName)
  | tick (k : TickKind) (t u : F)
  | css (k : CssKind) (t u : F)
  | finish (ev : Option EvName)

/-- An entry of the log: the number of the run, the clock time, the number of the step, and what happens. -/
structure Ent (F : Type) where
  run : Nat
  time : F
  step : Nat
  act : Act F

/-- A task of the microtask queue (sec-runtransition): the call of the deferred configuration of a run
    (step 2.b), or the beginning of its delay (step 6.a). -/
inductive Task where
  | deferred (r : Nat)
  | delay (r : Nat)
  deriving Repr, DecidableEq

/-- The run of a task. -/
def Task.run : Task → Nat
  | .deferred r => r
  | .delay r => r

/-- The state of the client: the state of `MotionUnits.lean`, the log (oldest entry first), the number of the
    current step, the scheduled intros and the microtask queue. -/
structure St (F : Type) where
  u : UState F
  log : List (Ent F)
  step : Nat
  effs : List Nat
  tasks : List Task

/-- The fixed part: the template, the configurations (`none`: undefined or null), the transition functions, and
    for a run of duration `d` the number of keyframes: the integer n of sec-transitionkeyframes is `kf d + 1`
    (implementation-defined, at least 1). -/
structure Ctx (F : Type) where
  prog : List UNode
  raws : List (Option (Raw F))
  fns : List UFn
  kf : F → Nat

/-- The fixed part of the machine of `MotionUnits.lean`: the configurations with their defaults
    (sec-transition-configuration). -/
def Ctx.u (C : Ctx F) : UCtx F :=
  { prog := C.prog, cfgs := C.raws.map Config.ofRaw, fns := C.fns, restoreAfterNested := true }

/-- The configuration of index `i` with its defaults (sec-transition-configuration). -/
abbrev Ctx.cfg (C : Ctx F) (i : Nat) : Config F := C.u.cfg i

variable (C : Ctx F)

namespace St

/-- Adds what run `r` does now to the log. -/
def add (S : St F) (r : Nat) (as : List (Act F)) : St F :=
  { S with log := S.log ++ as.map (fun a => ⟨r, S.u.now, S.step, a⟩) }

/-- The entries of run `r`, in order. -/
def sub (S : St F) (r : Nat) : List (Ent F) := S.log.filter (fun e => e.run == r)

end St

/-! ## Transition runs (sec-transition-run) -/

/-- The event that [[OnBegin]] dispatches (sec-transitionin step 6.a, sec-transitionout step 4.a). -/
def startEv (x : URun F) : Option EvName :=
  if x.mgr.isSome then some (if x.intro then .introstart else .outrostart) else none

/-- The event that [[OnFinish]] dispatches (sec-transitionin step 6.b, sec-transitionout step 4.b). -/
def endEv (x : URun F) : Option EvName :=
  if x.mgr.isSome then some (if x.intro then .introend else .outroend) else none

/-- What FinishRun does (sec-finishrun): the final `tick`, then [[OnFinish]], which does nothing once the run
    has been deactivated (`active` false). -/
def finActs (x : URun F) (active : Bool) : List (Act F) :=
  (if (C.cfg x.cfg).tick then [.tick .final (tgt x) (1 - tgt x)] else []) ++
    (if active then [.finish (endEv x)] else [])

/-- The beginning of the delay of an intro without counterpart (sec-runtransition step 6.a.ii). -/
def initActs (x : URun F) : List (Act F) :=
  (if (C.cfg x.cfg).tick then [.tick .init 0 1] else []) ++ (if (C.cfg x.cfg).css then [.css .init 0 1] else [])

/-- The calls of `css` when a run with a duration starts (sec-startrun step 6, sec-transitionkeyframes). -/
def keyActs (x : URun F) (tm : Timing F) : List (Act F) :=
  if (C.cfg x.cfg).css then (keyframeProgress tm (C.kf tm.dur + 1)).map (fun t => .css .key t (1 - t)) else []

/-- The call of `css` for an outro of duration 0 (sec-startrun step 5.a). -/
def stillActs (x : URun F) : List (Act F) :=
  if (C.cfg x.cfg).css && !x.intro then [.css .still 0 1] else []

/-- FinishRun (sec-finishrun). -/
def finishRun (S : St F) (r : Nat) : St F :=
  match S.u.run? r with
  | none => S
  | some x => { S.add r (finActs C x x.active) with u := MotionU.finishRun C.u S.u r }

/-- The timing that StartRun gives to run `x` (sec-startrun steps 3 and 4): it starts at the progress of its
    counterpart, or at 1 - target without one. -/
def timing (u : UState F) (x : URun F) : Timing F :=
  startTiming (C.cfg x.cfg) (tgt x)
    (match x.cp with | some c => MotionU.progressOf u c u.now | none => 1 - tgt x) u.now

/-- StartRun (sec-startrun): [[OnBegin]], then FinishRun at once when the duration is 0 (step 5), or the
    keyframes (step 6). -/
def startRun (S : St F) (r : Nat) : St F :=
  match S.u.run? r with
  | none => S
  | some x =>
    let tm := timing C S.u x
    { S.add r (.begin (startEv x) ::
        (if tm.dur = 0 then stillActs C x ++ finActs C x x.active else keyActs C x tm)) with
      u := MotionU.startRun C.u S.u r }

/-- DeactivateRun of a counterpart, if any (sec-runtransition step 3, sec-deactivaterun). -/
def deactCp (u : UState F) : Option Nat → UState F
  | some q => u.setRun q (fun x => { x with active := false })
  | none => u

/-- The new run of RunTransition (steps 1 to 4), which deactivates its counterpart. A deferred configuration does
    this in the microtask that calls it (step 2.b.iv, `doTask`), so that a counterpart requested in the same
    flush can finish before. -/
def pushRun (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (deferred intro : Bool) (cp pend : Option Nat) :
    St F :=
  let r := S.u.runs.length
  let nr : URun F := ⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩
  let u := { S.u with runs := S.u.runs ++ [nr] }
  { S.add r [.request el intro c deferred] with u := if deferred then u else deactCp u cp }

/-- Steps 5 and 6 of RunTransition (sec-runtransition): a run without duration and delay starts at once; for
    another one, a task begins the delay. -/
def launch (S : St F) (r : Nat) : St F :=
  match S.u.run? r with
  | none => S
  | some x => if (C.cfg x.cfg).immediate then startRun C S r else { S with tasks := S.tasks ++ [.delay r] }

/-- RunTransition (sec-runtransition): a deferred configuration is called by a task (step 2). -/
def runTransition (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (deferred intro : Bool)
    (cp pend : Option Nat) : St F :=
  let r := S.u.runs.length
  let S := pushRun C S el m c deferred intro cp pend
  if deferred then { S with tasks := S.tasks ++ [.deferred r] } else launch C S r

/-- Runs a task (sec-runtransition steps 2.b and 6.a): nothing for an aborted run. The configuration that a
    deferred one returns is that of a RunTransition, which first deactivates the counterpart (step 3). -/
def doTask (S : St F) (t : Task) : St F :=
  match S.u.run? t.run with
  | none => S
  | some x =>
    if x.aborted then S else
    match t with
    | .deferred r => launch C { S with u := deactCp S.u x.cp } r
    | .delay r =>
      if x.intro && x.cp.isNone then
        { S.add r (initActs C x) with u := S.u.setRun r (fun y => { y with styled := (C.cfg x.cfg).css }) }
      else S

/-- Runs the tasks that are in the queue now. -/
def drain1 (S : St F) : St F := S.tasks.foldl (doTask C) { S with tasks := [] }

/-- Drains the microtask queue (sec-flush): the deferred configurations add the delays of their runs, which
    add nothing. -/
def drain (S : St F) : St F := drain1 C (drain1 C S)

/-! ## TransitionIn, TransitionOut and ApplyAnimation -/

/-- ResetRun of an outro (sec-resetrun). -/
def resetRun (S : St F) (r : Nat) : St F :=
  match S.u.run? r with
  | some y => if !y.intro && (C.cfg y.cfg).tick then S.add r [.tick .reset 1 0] else S
  | none => S

/-- TransitionIn (sec-transitionin). After an exception of a transition function nothing else happens in the
    flush. -/
def transitionIn (S : St F) (m : Nat) : St F :=
  if S.u.failed then S else
  match S.u.mgr? m with
  | none => S
  | some x =>
    let S := { S with u := { S.u with inert := S.u.inert.filter (· != x.el) } }
    if !x.dir.isIn then
      match x.outroRun with
      | some r => resetRun C { S with u := MotionU.abortRun S.u r } r
      | none => S
    else
      let S := { S with u := if !x.dir.isOut then MotionU.abortOpt S.u x.introRun else S.u }
      let g := MotionU.getConfig C.u S.u m
      match g.2 with
      | none => { S with u := { g.1 with failed := true } }
      | some cd =>
        let r := S.u.runs.length
        let S := runTransition C { S with u := g.1 } x.el (some m) cd.1 cd.2 true x.outroRun none
        { S with u := S.u.setMgr m (fun y => { y with introRun := some r }) }

/-- TransitionOut (sec-transitionout) reporting to the pending removal `p`. -/
def transitionOut (p : Nat) (S : St F) (m : Nat) : St F :=
  if S.u.failed then S else
  match S.u.mgr? m with
  | none => S
  | some x =>
    if !x.dir.isOut then
      { S with u := (MotionU.decr S.u p).setMgr m (fun y => { y with cfg := none }) }
    else
      let S := { S with u := { S.u with inert := x.el :: S.u.inert.filter (· != x.el) } }
      let g := MotionU.getConfig C.u S.u m
      match g.2 with
      | none => { S with u := { g.1 with failed := true } }
      | some cd =>
        let r := S.u.runs.length
        let S := runTransition C { S with u := g.1 } x.el (some m) cd.1 cd.2 false x.introRun (some p)
        { S with u := S.u.setMgr m (fun y => { y with outroRun := some r }) }

/-- The run of the animation of an element, if any, is aborted (sec-applyanimation step 1). -/
def stopAnim (u : UState F) (iid : Nat) : UState F :=
  match u.anims.lookup iid with
  | some r => { MotionU.abortRun u r with anims := u.anims.filter (·.1 != iid) }
  | none => u

/-- ApplyAnimation (sec-applyanimation) with the configuration of index `a`, for an element that moved from row
    `fromTop` to row `toTop`. -/
def applyAnimation (S : St F) (iid a fromTop toTop : Nat) : St F :=
  let S := { S with u := stopAnim S.u iid }
  if fromTop == toTop then S
  else
    let r := S.u.runs.length
    let S := runTransition C S iid none a false true none none
    { S with u := { S.u with anims := S.u.anims.filter (·.1 != iid) ++ [(iid, r)] } }

/-! ## Creating, removing and resuming units -/

/-- Creates content (sec-instantiatefragment); the intros that MaybeScheduleIntro schedules (step 3) are effects
    of the flush. -/
def create (S : St F) (inn : Option Bool) (path : List Nat) (kids : List UNode) : St F × List INode :=
  let r := MotionU.instL C.u S.u inn path kids
  ({ S with u := r.1, effs := S.effs ++ r.2.2 }, r.2.1)

/-- PauseTransitions of a unit (sec-pausetransitions), as `MotionU.pauseUnit`. -/
def pauseUnit (grp : Option Nat) (S : St F) : IUnit → St F × IUnit
  | .mk k _ _ kids =>
    let ms := MotionU.tOfL S.u true kids
    let p := S.u.pends.length
    let S := { S with u := { S.u with pends := S.u.pends ++ [⟨ms.length, true, ms.isEmpty, S.u.view⟩] } }
    (ms.foldl (transitionOut C p) S, .mk k (.leaving p) grp kids)

/-- A unit selected again while it is being removed (sec-resumetransitions), as `MotionU.resumeUnit`. -/
def resumeUnit (S : St F) : IUnit → St F × IUnit
  | .mk k (.leaving p) _ kids =>
    let ms := MotionU.tOfL S.u true kids
    let S := { S with u := S.u.setPend p (fun x => { x with live := false }) }
    (ms.foldl (transitionIn C) S, .mk k .on none kids)
  | u => (S, u)

/-- Processes the units of a block in order. -/
def mapU (f : St F → IUnit → St F × IUnit) : St F → List IUnit → St F × List IUnit
  | S, [] => (S, [])
  | S, u :: us =>
    let r := f S u
    let r' := mapU f r.1 us
    (r'.1, r.2 :: r'.2)

/-- Creates a unit for each key of `ks` that no unit has. -/
def addU (create : St F → Val → St F × List INode) : St F → List IUnit → List Val → St F × List IUnit
  | S, us, [] => (S, us)
  | S, us, k :: ks =>
    if us.any (fun u => u.key == k) then addU create S us ks
    else
      let r := create S k
      addU create r.1 (us ++ [.mk k .on none r.2]) ks

/-- The update of a block (sec-updatebranchslot, sec-createeachblock) that wants the units with the keys
    `want`: units that are being removed and wanted are resumed, shown units that are not wanted are paused
    (in the outro group `grp`), the content of the wanted ones is updated, and units are created for new
    keys. -/
def blockUpd (S : St F) (want : List Val) (grp : Option Nat)
    (create : St F → Val → St F × List INode)
    (upd : St F → Val → List INode → St F × List INode) (us : List IUnit) : St F × List IUnit :=
  let r := mapU (fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) S us
  let r := mapU (fun S u => if want.contains u.key then (S, u) else match u.st with
    | .on => pauseUnit C grp S u
    | .leaving _ => (S, u)) r.1 r.2
  let r := mapU (fun S u => if want.contains u.key then
      let q := upd S u.key u.kids
      (q.1, u.withKids q.2)
    else (S, u)) r.1 r.2
  addU create r.1 r.2 want

/-- AnimateEachUpdate (sec-animateeachupdate) for the items `us` that an update of an each block leaves, when the
    items with the keys `old` were shown before it, in this order, and `ks` are the new keys. -/
def animateItems (S : St F) (a : Nat) (old ks : List Nat) (us : List IUnit) : St F :=
  ks.foldl (fun S k =>
    if old.contains k then
      match us.find? (fun u => u.key == [k]) with
      | some u => match MotionU.itemEl u.kids with
        | some iid => applyAnimation C S iid a (MotionU.rowTop old k) (MotionU.rowTop ks k)
        | none => S
      | none => S
    else S) S

/-- The index of the configuration of the `animate:` directive of the body of an each block. -/
def animOf : List UNode → Option Nat
  | [.el _ _ (some a) _ _] => some a
  | _ => none

/-- The update of content after a flush wrote variables, in document order; the content of units that are being
    removed is not updated. -/
def updL (S : St F) (path : List Nat) : List UNode → List INode → St F × List INode
  | [], is => (S, is)
  | .el _ _ _ _ kidsT :: restT, .el iid ms kids :: rest =>
    let a := updL S path kidsT kids
    let b := updL a.1 path restT rest
    (b.1, .el iid ms a.2 :: b.2)
  | .ifb _ v kidsT :: restT, .slot sc us :: rest =>
    let a := blockUpd C S (if truthy (S.u.var v) then [[1]] else []) none
      (fun S _ => create C S (some true) path kidsT) (fun S _ ks => updL S path kidsT ks) us
    let b := updL a.1 path restT rest
    (b.1, .slot sc a.2 :: b.2)
  | .keyb _ v kidsT :: restT, .slot sc us :: rest =>
    let a := blockUpd C S [S.u.var v] none
      (fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
      (fun S k ks => updL S (path ++ [k.headD 0]) kidsT ks) us
    let b := updL a.1 path restT rest
    (b.1, .slot sc a.2 :: b.2)
  | .each _ v kidsT :: restT, .slot sc us :: rest =>
    let g := S.u.ngroups
    let ks := S.u.var v
    let old := ((S.u.view.lookup v).getD ks).filter (fun k => us.any (fun u => u.st == .on && u.key == [k]))
    let a := blockUpd C { S with u := { S.u with ngroups := g + 1 } } (ks.map (fun k => [k])) (some g)
      (fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
      (fun S k ks => updL S (path ++ [k.headD 0]) kidsT ks) us
    let S := match animOf kidsT with
      | some an => animateItems C a.1 an old ks a.2
      | none => a.1
    let b := updL S path restT rest
    (b.1, .slot sc a.2 :: b.2)
  | _ :: restT, i :: rest =>
    let b := updL S path restT rest
    (b.1, i :: b.2)
  | _ :: _, [] => (S, [])

/-! ## Flushes and the fake clock -/

/-- Runs the scheduled intros (sec-maybescheduleintro step 3), in document order. -/
def runEffs (S : St F) : St F :=
  ((mansOf S.u.tree).filter S.effs.contains).foldl (transitionIn C) { S with effs := [] }

/-- StartRun of a run whose delay has ended, FinishRun of one whose animation has ended
    (sec-runtransition step 6.a.iii, sec-startrun step 10). -/
def stepAt (S : St F) (r : Nat) : St F :=
  match S.u.run? r with
  | some x => match x.phase with
    | .wait _ => startRun C S r
    | _ => finishRun C S r
  | none => S

/-- The runs that are due at or before `T` start or finish, in the order of the times at which they are due,
    with the clock at `T`, as `Rows091321.settleF`. -/
def settle (S : St F) (T : F) : Nat → St F
  | 0 => S
  | fuel + 1 =>
    match MotionU.nextDue S.u T with
    | none => S
    | some (r, _) =>
      let S1 := stepAt C { S with u := { S.u with
        now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } r
      settle { S1 with u := MotionU.sweep S1.u } T fuel

/-- The end of a flush: the scheduled intros, a failed boundary, the units whose removal is finished already, which are
    destroyed before the microtasks run, the microtasks, the units that these finished and the runs without
    delay. -/
def finish (S : St F) : St F :=
  let S := runEffs C S
  let S := { S with u := MotionU.failCheck S.u }
  let S := { S with u := MotionU.sweep S.u }
  let S := drain C S
  let S := { S with u := MotionU.sweep S.u }
  settle C S S.u.now (MotionU.fuelOf S.u)

/-- A flush that writes variables (sec-flush), as `MotionU.flush`: a new step. -/
def flush (S : St F) (writes : List (Nat × Val)) : St F :=
  let view := writes.foldl (fun (acc : List (Nat × Val)) w =>
    if acc.any (·.1 == w.1) then acc else acc ++ [(w.1, S.u.var w.1)]) []
  let S := { S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } }
  if S.u.failed then S else
  let r := updL C S [] C.prog S.u.tree
  finish C { r.1 with u := { r.1.u with tree := r.2 } }

/-- The call of `tick` for run `r` on an animation frame at `T` (sec-startrun step 9): for a run that plays. -/
def tickRun (T : F) (S : St F) (r : Nat) : St F :=
  match S.u.run? r with
  | some x => match x.phase with
    | .play tm =>
      if !x.aborted && (C.cfg x.cfg).tick && !(T < tm.start) then
        S.add r [.tick .frame (tm.progress T) (1 - tm.progress T)]
      else S
    | _ => S
  | none => S

/-- An animation frame at clock time `T`: a new step in which the runs that are due start or finish, and then
    `tick` is called for the runs that play. -/
def frame (S : St F) (T : F) : St F :=
  let S := settle C { S with step := S.step + 1, u := { S.u with now := T } } T (MotionU.fuelOf S.u)
  (List.range S.u.runs.length).foldl (tickRun C T) S

/-- The state before `mount`. -/
def init (env0 : List (Nat × Val)) (intro : Bool) : St F :=
  { u := ⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩,
    log := [], step := 0, effs := [], tasks := [] }

/-- `mount` (sec-term-mount) with the initial values `env0` of the variables and its intro option. -/
def mount (env0 : List (Nat × Val)) (intro : Bool) : St F :=
  let r := create C (init env0 intro) none [] C.prog
  finish C { r.1 with u := { r.1.u with tree := r.2, ie := true } }

/-- The states of the client: after `mount`, and after any flushes and animation frames, whose clock times do
    not decrease. -/
inductive Reach : St F → Prop where
  | mount (env0 : List (Nat × Val)) (intro : Bool) : Reach (mount C env0 intro)
  | flush {S : St F} (h : Reach S) (writes : List (Nat × Val)) : Reach (flush C S writes)
  | frame {S : St F} (h : Reach S) (T : F) (hT : S.u.now ≤ T) : Reach (frame C S T)

end SvelteRender.Pkg13Transitions05
