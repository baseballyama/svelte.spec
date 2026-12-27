/-
  Annex D.6 (SvelteRender), area render-motion: which transitions an update starts and how they
  play on the fake clock, for templates of elements with transition directives inside nested
  `#if` blocks (sec-intros-outros, sec-transition-manager, sec-transition-run).

  * `TNode` is the template: elements with their transition directives (`TDir`: `transition:`,
    `in:`, `out:`, local or global, with the index of its configuration) and `#if` blocks, which
    are scoping blocks (sec-transition-scopes).
  * `MSt` is the state of the client: the instantiated blocks and elements, the transition managers
    (sec-transition-manager), the transition runs (sec-transition-run-record), the pending removals
    of PauseTransitions (sec-pausetransitions), the `inert` elements, and the observable log of
    each element (calls of the transition function, transition events, `tick` calls).
  * `setVar` is the update of a flush that changes the condition of `#if` blocks (sec-if-block
    with sec-outros: PauseTransitions, ResumeTransitions, MaybeScheduleIntro); `frame T` is an
    animation frame at clock time `T` (`raf.tick(T)` of the conformance harness): the runs whose
    delay ends or whose animation finishes at or before `T` start or finish in the order of their
    times, then `tick` is called for the runs that play.

  Microtasks are not modelled: what RunTransition defers to a microtask (the initial styles of an
  intro, the start of a run with a zero delay) happens in the flush that requested the run, which
  is when the reference does it, before `flushSync()` returns. Deferred configurations
  (sec-transition-deferred) and each blocks are not part of this machine.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion.
-/
import SvelteRender.MotionRun

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Motion

open Lean.Grind

/-! ## The template (sec-transition-scopes) -/

/-- A transition directive (sec-transition-directive-static-semantics): `isIn`/`isOut` are the
    [[Intro]] and [[Outro]] fields of its manager (`transition:` both, `in:` intro only, `out:`
    outro only, transition.direction), `global` its scope (transition.modifier.global), `cfg` the
    index of the configuration that its transition function returns. -/
structure TDir where
  isIn : Bool
  isOut : Bool
  global : Bool
  cfg : Nat
  deriving Repr, BEq, DecidableEq

/-- The template: elements (with an identifier, their transition directives and their children)
    and `#if` blocks without `:else` (a scoping block, sec-transition-scopes) on the condition
    variable `var`. -/
inductive TNode where
  | el (id : Nat) (dirs : List TDir) (kids : List TNode)
  | ifb (id : Nat) (var : Nat) (kids : List TNode)
  deriving Repr, Inhabited

/-- The state of an instantiated `#if` block: its branch is shown (`on`), not rendered (`off`),
    or being removed by the PauseTransitions numbered `p` (`leaving p`, sec-outros). -/
inductive BSt where
  | on
  | off
  | leaving (p : Nat)
  deriving Repr, DecidableEq

/-! ## Runs, managers and the state of the client -/

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The phase of a transition run (sec-transition-run-record): waiting for its delay to end
    (step 6 of RunTransition, until the clock time `at`), playing with the timing of StartRun, or
    finished (FinishRun). -/
inductive Phase (F : Type) where
  | wait (due : F)
  | play (tm : Timing F)
  | fin

/-- A transition run (sec-transition-run-record): its manager, its direction (`intro`: target 1),
    its [[Counterpart]], its phase, whether its [[OnFinish]] is still active (DeactivateRun sets
    it to a closure that does nothing), [[Aborted]], whether its Web Animation applies styles to
    the element (the styles of `css` from the start of an intro's delay, or of a playing or
    finished run with `fill: "forwards"`, until AbortRun cancels it), and for an outro the
    PauseTransitions to which it reports. -/
structure MRun (F : Type) where
  mgr : Nat
  intro : Bool
  cp : Option Nat
  phase : Phase F
  active : Bool
  aborted : Bool
  styled : Bool
  pend : Option Nat

/-- A transition manager (sec-transition-manager): its element, its directive, whether its
    element still exists, whether [[Config]] is set, and [[IntroRun]] and [[OutroRun]]. -/
structure MMgr where
  el : Nat
  dir : TDir
  alive : Bool
  cached : Bool
  introRun : Option Nat
  outroRun : Option Nat

/-- A pending removal of PauseTransitions (sec-pausetransitions): the block whose branch it
    removes, the count `remaining`, and whether it has not been cancelled by ResumeTransitions
    or by the destruction of an enclosing branch. -/
structure MPend where
  blk : Nat
  remaining : Nat
  live : Bool

/-- An entry of the observable log of an element: a call of its transition function
    (GetTransitionConfiguration), a transition event (sec-transition-events), or a call of `tick`
    with a progress. -/
inductive LogE (F : Type) where
  | call
  | event (name : String)
  | tick (t : F)

/-- The state of the client (sec-reactivity-agent-state with the records of sec-transition-manager,
    sec-transition-run-record and sec-pausetransitions). -/
structure MSt (F : Type) where
  now : F
  env : List (Nat × Bool)
  runs : List (MRun F)
  mgrs : List MMgr
  pends : List MPend
  blks : List (Nat × BSt)
  els : List Nat
  inert : List Nat
  log : List (Nat × F × LogE F)
  /-- The runs that started or finished in `settle`, with the clock time and whether the run
      started from a counterpart that was playing (for the generator of tests). -/
  dues : List (Nat × F × Bool)
  /-- The element and clock time of each outro of an `out:` directive that reuses the
      configuration of an earlier outro of the same manager, which was aborted
      (sec-transition-config-reuse; whether the transition function is called again is
      implementation-defined, Annex E, sec-annex-e-transitions-list; for the generator of tests). -/
  reuses : List (Nat × F)

/-- The fixed part: the template and the configurations of the transition functions
    (sec-transition-scopes, sec-transition-configuration). -/
structure MCtx (F : Type) where
  prog : List TNode
  cfgs : List (Config F)

variable (C : MCtx F)

/-- The configuration of index `i` (sec-gettransitionconfiguration), `Config.none` if there is none. -/
def MCtx.cfg (i : Nat) : Config F := C.cfgs.getD i Config.none

namespace MSt

/-- The transition run `r` (sec-transition-run-record). -/
def run? (S : MSt F) (r : Nat) : Option (MRun F) := S.runs[r]?
/-- The transition manager `m` (sec-transition-manager). -/
def mgr? (S : MSt F) (m : Nat) : Option MMgr := S.mgrs[m]?
/-- The state of block `b` (sec-if-block), `none` when it is not instantiated. -/
def blk (S : MSt F) (b : Nat) : Option BSt := S.blks.lookup b
/-- The value of the condition variable `v` (sec-if-block); false initially. -/
def var (S : MSt F) (v : Nat) : Bool := (S.env.lookup v).getD false

/-- Updates the run `r` (sec-transition-run-record). -/
def setRun (S : MSt F) (r : Nat) (f : MRun F → MRun F) : MSt F :=
  { S with runs := S.runs.modify r f }
/-- Updates the manager `m` (sec-transition-manager). -/
def setMgr (S : MSt F) (m : Nat) (f : MMgr → MMgr) : MSt F :=
  { S with mgrs := S.mgrs.modify m f }
/-- Updates the pending removal `p` (sec-pausetransitions). -/
def setPend (S : MSt F) (p : Nat) (f : MPend → MPend) : MSt F :=
  { S with pends := S.pends.modify p f }
/-- Sets the state of block `b` (sec-if-block, sec-outros). -/
def setBlk (S : MSt F) (b : Nat) (st : BSt) : MSt F :=
  { S with blks := (b, st) :: S.blks.filter (·.1 != b) }
/-- Forgets block `b`, whose enclosing branch is destroyed (sec-destroyeffect). -/
def dropBlk (S : MSt F) (b : Nat) : MSt F :=
  { S with blks := S.blks.filter (·.1 != b) }
/-- Appends an entry to the log of element `el` at the current clock time (sec-transition-events, transition.run.tick). -/
def addLog (S : MSt F) (el : Nat) (e : LogE F) : MSt F :=
  { S with log := S.log ++ [(el, S.now, e)] }

end MSt

/-- The managers of the element `el` that exist, in the order of its directives
    (sec-transition-manager: one manager per transition directive of the element). -/
def mgrsOf (S : MSt F) (el : Nat) : List Nat :=
  (List.range S.mgrs.length).filter (fun m => match S.mgr? m with
    | some x => x.alive && x.el == el
    | none => false)

/-! ## TransitionsOf (sec-transitionsof) -/

/-- TransitionsOf of the content `ts` of a branch (sec-transitionsof): the managers of the
    elements of the content, in document order, whose directive is global or whose element is
    directly in the branch (`direct`: no scoping block of the content encloses it), excluding the
    content of nested blocks whose branch is not shown (already being removed, or not
    rendered). -/
def tOf (S : MSt F) (direct : Bool) : List TNode → List Nat
  | [] => []
  | .el id _ kids :: rest =>
    (mgrsOf S id).filter (fun m => match S.mgr? m with
      | some x => x.dir.global || direct
      | none => false) ++ tOf S direct kids ++ tOf S direct rest
  | .ifb b _ kids :: rest =>
    (if S.blk b = some .on then tOf S false kids else []) ++ tOf S direct rest

/-! ## Runs (sec-transition-run) -/

/-- RunProgress (sec-runprogress) at clock time `T`. -/
def progressOf (S : MSt F) (r : Nat) (T : F) : F :=
  match S.run? r with
  | none => 0
  | some x => match x.phase with
    | .wait _ => if x.intro then 0 else 1
    | .play tm => tm.progress T
    | .fin => if x.intro then 1 else 0

/-- AbortRun (sec-abortrun): the run is aborted and its Web Animation is cancelled. -/
def abortRun (S : MSt F) (r : Nat) : MSt F := S.setRun r (fun x => { x with aborted := true, styled := false })

/-- AbortRun (sec-abortrun) of the run, if any. -/
def abortOpt (S : MSt F) : Option Nat → MSt F
  | some r => abortRun S r
  | none => S

/-- The configuration of the manager of a run (sec-gettransitionconfiguration). -/
def cfgOfRun (S : MSt F) (x : MRun F) : Config F :=
  match S.mgr? x.mgr with
  | some m => C.cfg m.dir.cfg
  | none => Config.none

/-- The element of the manager `m` (its [[Element]], sec-transition-manager). -/
def elOf (S : MSt F) (m : Nat) : Nat := match S.mgr? m with | some x => x.el | none => 0

/-- StopTransitions (sec-stoptransitions): AbortRun for each run that TransitionIn or TransitionOut has created for
    manager `m` (transition.stop), not only for [[IntroRun]] and [[OutroRun]]. -/
def stopRuns (S : MSt F) (m : Nat) : MSt F :=
  (List.range S.runs.length).foldl (fun S r => match S.run? r with
    | some x => if x.mgr = m then abortRun S r else S
    | none => S) S

/-- Removes the elements of the content `ts` (sec-destroyeffect with StopTransitions,
    sec-stoptransitions): every run of the managers of a removed element is aborted and they cease to exist,
    nested blocks cease to exist and their pending removals are cancelled. -/
def destroyList (S : MSt F) : List TNode → MSt F
  | [] => S
  | .el id _ kids :: rest =>
    let S := (mgrsOf S id).foldl (fun S m => (stopRuns S m).setMgr m (fun x => { x with alive := false })) S
    let S := { S with els := S.els.filter (· != id), inert := S.inert.filter (· != id) }
    destroyList (destroyList S kids) rest
  | .ifb b _ kids :: rest =>
    let S := match S.blk b with
      | some (.leaving p) => S.setPend p (fun x => { x with live := false })
      | _ => S
    let S := (destroyList S kids).dropBlk b
    destroyList S rest

/-- The children of the block `b` in the template: the content of its branch (sec-if-block,
    sec-transition-scopes). -/
def blkKids : List TNode → Nat → Option (List TNode)
  | [], _ => none
  | .el _ _ kids :: rest, b => (blkKids kids b).or (blkKids rest b)
  | .ifb b' _ kids :: rest, b => if b' == b then some kids else (blkKids kids b).or (blkKids rest b)

/-- The `done` of PauseTransitions (sec-outros): the branch of the block is destroyed and its
    nodes are removed; the block shows nothing. -/
def removeBranch (S : MSt F) (b : Nat) : MSt F :=
  (destroyList S ((blkKids C.prog b).getD [])).setBlk b .off

/-- The closure of step 4.a of PauseTransitions (sec-pausetransitions): decrements `remaining`
    and calls `done` when it reaches 0. A cancelled removal does nothing. -/
def decr (S : MSt F) (p : Nat) : MSt F :=
  match S.pends[p]? with
  | some x =>
    if x.live then
      if x.remaining ≤ 1 then removeBranch C (S.setPend p (fun x => { x with remaining := 0, live := false })) x.blk
      else S.setPend p (fun x => { x with remaining := x.remaining - 1 })
    else S
  | none => S

/-- FinishRun (sec-finishrun) with the [[OnFinish]] of TransitionIn (step 6.b, sec-transitionin)
    or of TransitionOut (step 4.b, sec-transitionout) when the run is still active. -/
def finishRun (S : MSt F) (r : Nat) : MSt F :=
  match S.run? r with
  | none => S
  | some x =>
    let c := cfgOfRun C S x
    let el := elOf S x.mgr
    let S := S.setRun r (fun x => { x with phase := .fin })
    let S := if c.tick then S.addLog el (.tick (if x.intro then 1 else 0)) else S
    if !x.active then S
    else if x.intro then
      let S := S.addLog el (.event "introend")
      let S := match S.mgr? x.mgr with
        | some m => abortOpt S m.introRun
        | none => S
      S.setMgr x.mgr (fun m => { m with introRun := none, cached := false })
    else
      let S := S.addLog el (.event "outroend")
      match x.pend with
      | some p => decr C S p
      | none => S

/-- StartRun (sec-startrun) at the current clock time: the start event, the progress `t1` of the
    counterpart (which is aborted) or 1 − target, and the timing; a run of duration 0 finishes at
    once (step 5, with the styles of `css(0, 1)` for an outro). -/
def startRun (S : MSt F) (r : Nat) : MSt F :=
  match S.run? r with
  | none => S
  | some x =>
    let c := cfgOfRun C S x
    let el := elOf S x.mgr
    let S := S.addLog el (.event (if x.intro then "introstart" else "outrostart"))
    let target : F := if x.intro then 1 else 0
    let t1 : F := match x.cp with
      | some cp => progressOf S cp S.now
      | none => 1 - target
    let S := abortOpt S x.cp
    let tm := startTiming c target t1 S.now
    if tm.dur = 0 then
      let S := S.setRun r (fun x => { x with styled := c.css && !x.intro })
      finishRun C S r
    else S.setRun r (fun x => { x with phase := .play tm, styled := c.css })

/-- GetTransitionConfiguration (sec-gettransitionconfiguration): the transition function is
    called (and logged) when [[Config]] is empty. -/
def getConfig (S : MSt F) (m : Nat) : MSt F :=
  match S.mgr? m with
  | some x => if x.cached then S else (S.addLog x.el .call).setMgr m (fun x => { x with cached := true })
  | none => S

/-- RunTransition (sec-runtransition) for the manager `m` with its configuration (not deferred),
    returning the new run: the counterpart is deactivated; a run without delay and duration
    starts at once; otherwise it waits for its delay, and an intro without counterpart calls
    `tick(0, 1)` and applies the styles of `css(0, 1)` (transition.run.intro-initial-state). -/
def runTransition (S : MSt F) (m : Nat) (intro : Bool) (cp : Option Nat) (pend : Option Nat) :
    MSt F × Nat :=
  let c := match S.mgr? m with | some x => C.cfg x.dir.cfg | none => Config.none
  let el := elOf S m
  let r := S.runs.length
  let nr : MRun F := ⟨m, intro, cp, .wait (S.now + c.delay), true, false, false, pend⟩
  let S := { S with runs := S.runs ++ [nr] }
  let S := match cp with
    | some c => S.setRun c (fun x => { x with active := false })
    | none => S
  if c.immediate then (startRun C S r, r)
  else if intro && cp.isNone then
    let S := if c.tick then S.addLog el (.tick 0) else S
    (S.setRun r (fun x => { x with styled := c.css }), r)
  else (S, r)

/-- TransitionIn (sec-transitionin). -/
def transitionIn (S : MSt F) (m : Nat) : MSt F :=
  match S.mgr? m with
  | none => S
  | some x =>
    let S := { S with inert := S.inert.filter (· != x.el) }
    if !x.dir.isIn then
      match x.outroRun with
      | some r =>
        let S := abortRun S r
        -- ResetRun (sec-resetrun)
        match S.run? r with
        | some y => if !y.intro && (C.cfg x.dir.cfg).tick then S.addLog x.el (.tick 1) else S
        | none => S
      | none => S
    else
      let S := if !x.dir.isOut then abortOpt S x.introRun else S
      let S := getConfig S m
      let cp := match S.mgr? m with | some y => y.outroRun | none => none
      let (S, r) := runTransition C S m true cp none
      S.setMgr m (fun y => { y with introRun := some r })

/-- TransitionOut (sec-transitionout) reporting to the pending removal `p`. -/
def transitionOut (S : MSt F) (m : Nat) (p : Nat) : MSt F :=
  match S.mgr? m with
  | none => S
  | some x =>
    if !x.dir.isOut then
      let S := decr C S p
      S.setMgr m (fun y => { y with cached := false })
    else
      let S := { S with inert := x.el :: S.inert.filter (· != x.el) }
      let S := if !x.dir.isIn && x.cached then { S with reuses := S.reuses ++ [(x.el, S.now)] } else S
      let S := getConfig S m
      let cp := match S.mgr? m with | some y => y.introRun | none => none
      let (S, r) := runTransition C S m false cp (some p)
      S.setMgr m (fun y => { y with outroRun := some r })

/-! ## Instantiation and updates of the branches (sec-intros, sec-outros) -/

/-- The decision of MaybeScheduleIntro (sec-maybescheduleintro) for a directive, given whether
    intros are enabled (IntrosEnabled, sec-transition-intro-option) and the innermost scoping block
    that encloses the element: `none` when there is none (step 2.a), `some ran` with whether it has
    completed its first run (step 2.b). -/
def schedulesIntro (introsEnabled : Bool) (d : TDir) (innermost : Option Bool) : Bool :=
  introsEnabled && d.isIn && (d.global || innermost.getD true)

/-- Creates the elements of the content `ts` and their managers, and the nested blocks, which run
    for the first time (sec-transition-scopes). Returns the managers whose intro MaybeScheduleIntro
    schedules (sec-maybescheduleintro, `schedulesIntro`) with IntrosEnabled `ie`: `inn` describes
    the innermost scoping block of the elements directly in `ts` (`none` at the top level of the
    component, `some true` for a branch that its block adds because of a change of state,
    transition.intro.local); the content of a nested block that runs for the first time is
    created with `some false`. -/
def instList (S : MSt F) (ie : Bool) (inn : Option Bool) : List TNode → MSt F × List Nat
  | [] => (S, [])
  | .el id dirs kids :: rest =>
    let base := S.mgrs.length
    let nm : List MMgr := dirs.map (fun d => ⟨id, d, true, false, none, none⟩)
    let S := { S with els := S.els ++ [id], mgrs := S.mgrs ++ nm }
    let mine := ((List.range dirs.length).filter (fun i => match dirs[i]? with
      | some d => schedulesIntro ie d inn
      | none => false)).map (· + base)
    let (S, a) := instList S ie inn kids
    let (S, b) := instList S ie inn rest
    (S, mine ++ a ++ b)
  | .ifb b v kids :: rest =>
    let (S, a) := if S.var v then instList (S.setBlk b .on) ie (some false) kids else (S.setBlk b .off, [])
    let (S, c) := instList S ie inn rest
    (S, a ++ c)

/-- The branch of block `b` is added by an update (sec-intros): its content is created and the
    scheduled intros play (TransitionIn, in the flush that inserts the content). -/
def addBranch (S : MSt F) (b : Nat) (kids : List TNode) : MSt F :=
  let (S, ms) := instList (S.setBlk b .on) true (some true) kids
  ms.foldl (transitionIn C) S

/-- The branch of block `b` is removed by an update: PauseTransitions (sec-pausetransitions) with
    the `done` of `removeBranch`; without transitions it is removed at once
    (transition.outro.immediate). -/
def pauseBranch (S : MSt F) (b : Nat) (kids : List TNode) : MSt F :=
  let ms := tOf S true kids
  if ms.isEmpty then removeBranch C S b
  else
    let p := S.pends.length
    let np : MPend := ⟨b, ms.length, true⟩
    let S := { S with pends := S.pends ++ [np] }
    let S := S.setBlk b (.leaving p)
    ms.foldl (fun S m => transitionOut C S m p) S

/-- The branch of block `b` is selected again while it is being removed: the removal `p` is
    cancelled and ResumeTransitions (sec-resumetransitions) performs TransitionIn for the managers
    of TransitionsOf the branch (transition.outro.resume). -/
def resumeBranch (S : MSt F) (b p : Nat) (kids : List TNode) : MSt F :=
  let S := (S.setPend p (fun x => { x with live := false })).setBlk b .on
  (tOf S true kids).foldl (transitionIn C) S

/-- The update of the `#if` blocks after a change of their conditions (sec-if-block), in document
    order. The content of a branch that is being removed is inert and is not updated. -/
def updList (S : MSt F) : List TNode → MSt F
  | [] => S
  | .el _ _ kids :: rest => updList (updList S kids) rest
  | .ifb b v kids :: rest =>
    let S := match S.blk b with
      | some .on => if S.var v then updList S kids else pauseBranch C S b kids
      | some .off => if S.var v then addBranch C S b kids else S
      | some (.leaving p) => if S.var v then resumeBranch C S b p kids else S
      | none => S
    updList S rest

/-! ## The fake clock -/

/-- The next run that is due at or before `T` (its delay ends, sec-runtransition step 6 and
    transition.run.delay, or its animation finishes, sec-startrun step 10), with its time: the
    earliest, and the first created among those due at the same time (the order of runs due at
    the same time is that of the host's Web Animations, sec-annex-e-transitions-list). -/
def nextDue (S : MSt F) (T : F) : Option (Nat × F) :=
  (List.range S.runs.length).foldl (fun acc r =>
    match S.run? r with
    | some x =>
      if x.aborted then acc else
      let due : Option F := match x.phase with
        | .wait a => some a
        | .play tm => some tm.endsAt
        | .fin => none
      match due with
      | some d =>
        if T < d then acc else
        match acc with
        | some (_, d') => if d < d' then some (r, d) else acc
        | none => some (r, d)
      | none => acc
    | none => acc) none

/-- Processes the runs that are due at or before `T`, at their times, in order (at most `fuel`):
    StartRun when a delay ends (sec-runtransition step 6, sec-startrun), FinishRun when an
    animation finishes (sec-startrun step 10, sec-finishrun). -/
def settle (S : MSt F) (T : F) : Nat → MSt F
  | 0 => S
  | fuel + 1 =>
    match nextDue S T with
    | none => S
    | some (r, d) =>
      let cpPlays : Bool := match S.run? r with
        | some x => match x.phase, x.cp with
          | .wait _, some c => match S.run? c with
            | some y => match y.phase with | .play _ => true | _ => false
            | none => false
          | _, _ => false
        | none => false
      let S := { S with now := d, dues := S.dues ++ [(r, d, cpPlays)] }
      let S := match S.run? r with
        | some x => match x.phase with
          | .wait _ => startRun C S r
          | _ => finishRun C S r
        | none => S
      settle S T fuel

/-- The fuel of `settle`: each run starts and finishes at most once (sec-startrun,
    sec-finishrun). -/
def fuelOf (S : MSt F) : Nat := 2 * S.runs.length + 2

/-- An animation frame at clock time `T` (`raf.tick(T)`): runs due by `T` start or finish, then
    `tick` is called with the current progress for each run that plays and started before `T`
    (transition.run.tick); whether `tick` is called in a frame at the clock time at which a run
    starts is not modelled. -/
def frame (S : MSt F) (T : F) : MSt F :=
  let S := settle C S T (fuelOf S)
  let S := { S with now := T }
  (List.range S.runs.length).foldl (fun S r =>
    match S.run? r with
    | some x =>
      match x.phase with
      | .play tm =>
        if !x.aborted && (cfgOfRun C S x).tick && tm.start < T then
          S.addLog (elOf S x.mgr) (.tick (tm.progress T))
        else S
      | _ => S
    | none => S) S

/-- A flush that sets the condition variable `v` to `val` at the current clock time
    (sec-if-block; sec-runtransition step 5 and transition.run.delay: the runs without delay
    start in the flush). -/
def setVar (S : MSt F) (v : Nat) (val : Bool) : MSt F :=
  let S := { S with env := (v, val) :: S.env.filter (·.1 != v) }
  let S := updList C S C.prog
  settle C S S.now (fuelOf S)

/-- The state after `mount` or `hydrate` (sec-mount) with every condition false, so that the
    blocks run for the first time and show nothing: IntrosEnabled is the intro option `intro`
    (transition.intro.mount-option, transition.intro.hydrate-option); the elements at the top
    level of the component have no enclosing scoping block (sec-maybescheduleintro step 2.b), so
    their local and global intros play when `intro` is true; runs without delay start in the
    flush of the mount. -/
def mount (intro : Bool := true) : MSt F :=
  let S0 : MSt F := ⟨0, [], [], [], [], [], [], [], [], [], []⟩
  let (S, ms) := instList S0 intro none C.prog
  let S := ms.foldl (transitionIn C) S
  settle C S 0 (fuelOf S)

/-- The elements whose inline style has styles of a transition (the Web Animation of a run that
    has not been cancelled applies them: transition.run.css, transition.run.fill, sec-abortrun). -/
def styledEls (S : MSt F) : List Nat :=
  S.els.filter (fun e => S.runs.any (fun x => x.styled && !x.aborted && elOf S x.mgr == e &&
    match S.mgr? x.mgr with | some m => m.alive | none => false))

/-- The clock times at which runs of an element started (StartRun, sec-startrun: its start
    event, sec-transition-events), from the log. -/
def startTimes (S : MSt F) (el : Nat) : List F :=
  (S.log.filter (fun (e, _, l) => e == el && match l with
    | .event n => n == "introstart" || n == "outrostart"
    | _ => false)).map (·.2.1)

end Motion
end SvelteRender
