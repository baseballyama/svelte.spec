/-
  Annex D.6 (SvelteRender), area render-motion-units: the transition machine of removable units
  (sec-transition-scopes) on the fake clock. It extends the machine of `MotionMachine.lean`, which
  has `#if` blocks only, to every block that UpdateBranchSlot (sec-updatebranchslot) and
  CreateEachBlock (sec-createeachblock) update:

  * the template `UNode` has elements with transition directives, an optional `animate:`
    directive and an optional teardown that reads a variable, and the blocks `#if` (without
    `:else`), keyed `#each` (whose items are removable units removed in outro groups,
    transition.outro.each-group), `#key` and `<svelte:element>` (a removable unit that is not a
    scoping block, sec-transition-svelte-element), content that `mount` shows after it has
    returned (`later`, transition.intro.async) and a nested call of `mount` (`nested`,
    sec-transition-intro-option);
  * the instantiated content is a tree (`INode`, `IUnit`): each block is a list of units, each
    shown (`on`) or being removed by the PauseTransitions numbered `p` (`leaving p`), with its own
    content;
  * a transition directive names the variable that holds its function reference and the
    variable that its parameters expression reads (transition.name.lazy, transition.params.lazy):
    GetTransitionConfiguration (sec-gettransitionconfiguration) reads them when it calls the
    function; a function may throw (transition.fn.error) or return a deferred configuration
    (sec-transition-deferred);
  * `flush` writes variables and updates the blocks in document order (PauseTransitions,
    ResumeTransitions, MaybeScheduleIntro, AnimateEachUpdate); `frame T` is an animation frame at
    clock time `T`; the `done` of a removal marks its unit finished, and `sweep` destroys the
    finished units, at once for `#if`, `#key` and `<svelte:element>`, and the items of an outro
    group when all of them are finished (sec-outros); destroyed content runs its teardowns with
    the teardown view of the removal (transition.outro.teardown-view).

  Numbers are elements of an ordered field `F` (the executable uses `Rat`); the configurations,
  easing, `css` and `tick` functions and the layout of the items are parameters. Microtasks are
  not modelled: what RunTransition and AnimateEachUpdate defer to a microtask happens in the flush
  that requested it, before `flushSync()` returns, as in the reference.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-units.
-/
import SvelteRender.MotionRun

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace MotionU

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming)

/-! ## Values, directives and the template (sec-transition-scopes) -/

/-- A value of a variable of the template: a list of natural numbers. `[]` is falsy (the
    condition of an `#if` block, a nullish tag of `<svelte:element>`, sec-createifblock,
    sec-createsvelteelement); the value of the collection of an `#each` block is its list of
    keys (sec-createeachblock); the value of a `#key` block is its key (sec-createkeyblock); a
    function reference or a parameter is the first element. -/
abbrev Val := List Nat

/-- ToBoolean of a value (if.truthiness, svelte-element.falsy). -/
def truthy (v : Val) : Bool := !v.isEmpty

/-- A transition directive (sec-transition-directive-static-semantics): [[Intro]] and [[Outro]]
    (transition.direction), [[Global]] (transition.modifier.global), the variable that holds its
    function reference (transition.name.lazy) and the variable that its parameters expression
    reads, if it has one (transition.params.lazy, transition.fn.params-default). -/
structure UDir where
  isIn : Bool
  isOut : Bool
  global : Bool
  fnVar : Nat
  parVar : Option Nat
  deriving Repr, DecidableEq

/-- A transition function (sec-transition-functions): whether it throws (transition.fn.error),
    whether the configuration it returns is callable (a deferred configuration,
    sec-transition-deferred), and the index of the configuration that it returns (or that its
    deferred configuration returns) for each value of its parameter (the first one for a value
    without an entry). -/
structure UFn where
  throws : Bool
  deferred : Bool
  cfgs : List Nat
  deriving Repr

/-- The template. `el id dirs anim td kids` is an element with its transition directives, its
    `animate:` directive (the index of the configuration of its animation function,
    sec-animate-directive) and a teardown that reads the variable `td` (transition.outro.teardown-view);
    `ifb`, `each` and `keyb` are the scoping blocks `#if`, keyed `#each` and `#key`
    (sec-transition-scopes) on the variable `var`; `dyn id var dirs td kids` is a
    `<svelte:element>` whose tag is the variable `var` (sec-transition-svelte-element); `later` is
    content that `mount` shows only after it has returned (a top-level `await` of the script or an
    `await` expression with `experimental.async`, transition.intro.async); `nested` is a
    synchronous call of `mount` during the instantiation (sec-transition-intro-option). -/
inductive UNode where
  | el (id : Nat) (dirs : List UDir) (anim : Option Nat) (td : Option Nat) (kids : List UNode)
  | ifb (id : Nat) (var : Nat) (kids : List UNode)
  | each (id : Nat) (var : Nat) (body : List UNode)
  | keyb (id : Nat) (var : Nat) (kids : List UNode)
  | dyn (id : Nat) (var : Nat) (dirs : List UDir) (td : Option Nat) (kids : List UNode)
  | later (kids : List UNode)
  | nested
  deriving Repr, Inhabited

/-! ## The instantiated content (sec-blocks, sec-transition-scopes) -/

/-- The state of a removable unit: shown, or being removed by the PauseTransitions numbered `p`
    (sec-outros, the [[Outroing]] of a branch of sec-updatebranchslot). -/
inductive USt where
  | on
  | leaving (p : Nat)
  deriving Repr, DecidableEq

mutual
/-- An instantiated node: an element instance `iid` with the transition managers of its
    directives (sec-transition-manager) and its content, or a block (`slot`, the branches of
    sec-createbranchslot or the items of sec-createeachblock) with whether it is a scoping block
    (sec-transition-scopes) and its units. -/
inductive INode where
  | el (iid : Nat) (ms : List Nat) (kids : List INode)
  | slot (scoping : Bool) (units : List IUnit)
/-- A removable unit (sec-transition-scopes): its key (sec-updatebranchslot step 1, the item key
    of sec-eachitemkey), its state, the outro group it belongs to (transition.outro.each-group)
    and its content. -/
inductive IUnit where
  | mk (key : Val) (st : USt) (grp : Option Nat) (kids : List INode)
end

/-! ## Runs, managers, removals and the state of the client -/

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The phase of a transition run (sec-transition-run-record): waiting for its delay to end
    (RunTransition step 6), playing with the timing of StartRun, or finished (FinishRun). -/
inductive Phase (F : Type) where
  | wait (due : F)
  | play (tm : Timing F)
  | fin

/-- A transition run (sec-transition-run-record): its element, its manager (`none` for the run
    of an animation, sec-applyanimation step 7), its direction (`intro`: target 1), the index of
    its configuration, [[Counterpart]], its phase, whether [[OnFinish]] is still active
    (sec-deactivaterun), [[Aborted]], whether its Web Animation applies styles to the element,
    and for an outro the PauseTransitions to which it reports. -/
structure URun (F : Type) where
  el : Nat
  mgr : Option Nat
  intro : Bool
  cfg : Nat
  cp : Option Nat
  phase : Phase F
  active : Bool
  aborted : Bool
  styled : Bool
  pend : Option Nat

/-- A transition manager (sec-transition-manager): its element, its directive, whether it exists,
    [[Config]] (the index of the configuration and whether it is deferred), [[IntroRun]] and
    [[OutroRun]]. -/
structure UMgr where
  el : Nat
  dir : UDir
  alive : Bool
  cfg : Option (Nat × Bool)
  introRun : Option Nat
  outroRun : Option Nat

/-- A pending removal of PauseTransitions (sec-pausetransitions): the count `remaining`, whether
    it has not been cancelled (by ResumeTransitions or the destruction of an enclosing unit),
    whether `done` has been called, and the teardown view of the flush that started it
    (transition.outro.teardown-view: the values that the sources written by that flush had
    before it). -/
structure UPend where
  remaining : Nat
  live : Bool
  done : Bool
  view : List (Nat × Val)

/-- An entry of the observable log of an element: a call of its transition function `f`
    (GetTransitionConfiguration) with the value of its parameters expression (`none` when the
    directive has none) and the `direction` of its third argument (`isIn`, `isOut` of the
    directive: `"both"`, `"in"` or `"out"`, transition.fn.arguments), a call of a deferred configuration with its direction
    (transition.fn.deferred), a transition event (sec-transition-events), a `tick` call, a call of
    the animation function with the tops of `from` and `to` (animate.run), the value that a
    teardown reads (transition.outro.teardown-view). -/
inductive ULog (F : Type) where
  | call (f : Nat) (par : Option Nat) (isIn isOut : Bool)
  | deferred (intro : Bool)
  | event (name : String)
  | tick (t : F)
  | anim (fromTop toTop : Nat)
  | teardown (v : Val)

/-- The state of the client (sec-reactivity-agent-state with the records of
    sec-transition-manager, sec-transition-run-record and sec-pausetransitions). `info` gives, for
    each element instance, its template id, the keys of the each items and key blocks that
    enclose it (its label), and the variable its teardown reads. -/
structure UState (F : Type) where
  now : F
  env : List (Nat × Val)
  view : List (Nat × Val)
  ie : Bool
  mountIntro : Bool
  tree : List INode
  runs : List (URun F)
  mgrs : List UMgr
  pends : List UPend
  info : List (Nat × List Nat × Option Nat)
  els : List Nat
  inert : List Nat
  fixed : List Nat
  anims : List (Nat × Nat)
  log : List (Nat × F × ULog F)
  failed : Bool
  ngroups : Nat
  /-- The runs that started or finished in `settle`, with the clock time and whether the run
      started from a counterpart that was playing (for the generator of tests). -/
  dues : List (Nat × F × Bool)
  /-- The element and clock time of each outro of an `out:` directive that reuses the
      configuration of an earlier, aborted outro (sec-transition-config-reuse; whether the
      function is called again is implementation-defined, Annex E; for the generator of tests). -/
  reuses : List (Nat × F)
  /-- The elements of removed items of animated each blocks that were not fixed because they had
      an animation that `getAnimations()` returns (animate.fix; for the generator of tests). -/
  unfixed : List Nat
  /-- The element and clock time of each StartRun (sec-startrun; for the generator of tests). -/
  starts : List (Nat × F)

/-- The fixed part (sec-transition-configuration, sec-transition-functions): the template, the
    configurations, the transition functions, and the implementation-defined value of
    IntrosEnabled after a nested call of `mount` (Annex E, sec-transition-intro-option): `true`
    restores the value it had, `false` sets it to true (the reference). -/
structure UCtx (F : Type) where
  prog : List UNode
  cfgs : List (Config F)
  fns : List UFn
  restoreAfterNested : Bool

variable (C : UCtx F)

/-- The configuration of index `i` (sec-gettransitionconfiguration). -/
def UCtx.cfg (i : Nat) : Config F := C.cfgs.getD i Motion.Config.none

/-- The transition function `f` (sec-transition-functions); an unknown one returns configuration 0. -/
def UCtx.fn (f : Nat) : UFn := C.fns.getD f ⟨false, false, []⟩

namespace UState

/-- The value of variable `v` (`[]` when it has none). -/
def var (S : UState F) (v : Nat) : Val := (S.env.lookup v).getD []
/-- The run `r` (sec-transition-run-record). -/
def run? (S : UState F) (r : Nat) : Option (URun F) := S.runs[r]?
/-- The manager `m` (sec-transition-manager). -/
def mgr? (S : UState F) (m : Nat) : Option UMgr := S.mgrs[m]?
/-- Updates the run `r`. -/
def setRun (S : UState F) (r : Nat) (f : URun F → URun F) : UState F :=
  { S with runs := S.runs.modify r f }
/-- Updates the manager `m`. -/
def setMgr (S : UState F) (m : Nat) (f : UMgr → UMgr) : UState F :=
  { S with mgrs := S.mgrs.modify m f }
/-- Updates the pending removal `p` (sec-pausetransitions). -/
def setPend (S : UState F) (p : Nat) (f : UPend → UPend) : UState F :=
  { S with pends := S.pends.modify p f }
/-- Appends an entry to the log of element `el` at the current clock time. -/
def addLog (S : UState F) (el : Nat) (e : ULog F) : UState F :=
  { S with log := S.log ++ [(el, S.now, e)] }

end UState

/-! ## TransitionsOf (sec-transitionsof) -/

mutual
/-- TransitionsOf of content (sec-transitionsof): the managers of the elements of the content, in
    document order, whose directive is global or whose element is directly in the unit
    (`direct`: no scoping block of the content encloses it), excluding the content of units that
    are being removed. -/
def tOfL (S : UState F) (direct : Bool) : List INode → List Nat
  | [] => []
  | .el _ ms kids :: rest =>
    ms.filter (fun m => match S.mgr? m with
      | some x => x.dir.global || direct
      | none => false) ++ tOfL S direct kids ++ tOfL S direct rest
  | .slot sc us :: rest => tOfU S (direct && !sc) us ++ tOfL S direct rest
/-- TransitionsOf of the units of a block that are shown (sec-transitionsof). -/
def tOfU (S : UState F) (direct : Bool) : List IUnit → List Nat
  | [] => []
  | .mk _ st _ kids :: rest => (if st = .on then tOfL S direct kids else []) ++ tOfU S direct rest
end

/-! ## Runs (sec-transition-run) -/

/-- RunProgress (sec-runprogress) at clock time `T`. -/
def progressOf (S : UState F) (r : Nat) (T : F) : F :=
  match S.run? r with
  | none => 0
  | some x => match x.phase with
    | .wait _ => if x.intro then 0 else 1
    | .play tm => tm.progress T
    | .fin => if x.intro then 1 else 0

/-- AbortRun (sec-abortrun). -/
def abortRun (S : UState F) (r : Nat) : UState F :=
  S.setRun r (fun x => { x with aborted := true, styled := false })

/-- AbortRun of a run, if any (sec-abortrun). -/
def abortOpt (S : UState F) : Option Nat → UState F
  | some r => abortRun S r
  | none => S

/-- The closure of step 4.a of PauseTransitions (sec-pausetransitions): decrements `remaining`
    and calls `done` when it reaches 0; `done` marks the unit finished (sec-outros). A cancelled
    removal, or one whose `done` has been called, does nothing. -/
def decr (S : UState F) (p : Nat) : UState F :=
  match S.pends[p]? with
  | some x =>
    if x.live && !x.done then
      if x.remaining ≤ 1 then S.setPend p (fun x => { x with remaining := 0, done := true })
      else S.setPend p (fun x => { x with remaining := x.remaining - 1 })
    else S
  | none => S

/-- FinishRun (sec-finishrun): the final `tick`, then the [[OnFinish]] of the run when it is still
    active: for an intro (TransitionIn step 6.b) `introend`, AbortRun and the reset of
    [[IntroRun]] and [[Config]]; for an outro (TransitionOut step 4.b) `outroend` and the closure
    of PauseTransitions; for an animation (ApplyAnimation step 7) AbortRun, without events
    (animate.no-events). -/
def finishRun (S : UState F) (r : Nat) : UState F :=
  match S.run? r with
  | none => S
  | some x =>
    let c := C.cfg x.cfg
    let S := S.setRun r (fun x => { x with phase := .fin })
    let S := if c.tick then S.addLog x.el (.tick (if x.intro then 1 else 0)) else S
    if !x.active then S
    else match x.mgr with
      | none => { abortRun S r with anims := S.anims.filter (·.1 != x.el) }
      | some m =>
        if x.intro then
          let S := S.addLog x.el (.event "introend")
          let S := match S.mgr? m with
            | some y => abortOpt S y.introRun
            | none => S
          S.setMgr m (fun y => { y with introRun := none, cfg := none })
        else
          let S := S.addLog x.el (.event "outroend")
          match x.pend with
          | some p => decr S p
          | none => S

/-- StartRun (sec-startrun) at the current clock time: the start event (not for an animation),
    the progress `t1` of the counterpart (which is aborted) or 1 − target, and the timing; a run
    of duration 0 finishes at once (step 5). -/
def startRun (S : UState F) (r : Nat) : UState F :=
  match S.run? r with
  | none => S
  | some x =>
    let c := C.cfg x.cfg
    let S := { S with starts := S.starts ++ [(x.el, S.now)] }
    let S := if x.mgr.isSome then
      S.addLog x.el (.event (if x.intro then "introstart" else "outrostart")) else S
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

/-- GetTransitionConfiguration (sec-gettransitionconfiguration): when [[Config]] is empty, the
    function reference and the parameters expression are evaluated now (transition.name.lazy,
    transition.params.lazy) and the function is called (and logged); the result is `none` when
    the call throws (transition.fn.error). -/
def getConfig (S : UState F) (m : Nat) : UState F × Option (Nat × Bool) :=
  match S.mgr? m with
  | none => (S, some (0, false))
  | some x =>
    match x.cfg with
    | some cd => (S, some cd)
    | none =>
      let f := (S.var x.dir.fnVar).headD 0
      let p := match x.dir.parVar with
        | some v => (S.var v).headD 0
        | none => 0
      let fn := C.fn f
      let S := S.addLog x.el (.call f (x.dir.parVar.map (fun _ => p)) x.dir.isIn x.dir.isOut)
      if fn.throws then (S, none)
      else
        let c := fn.cfgs.getD p (fn.cfgs.headD 0)
        (S.setMgr m (fun y => { y with cfg := some (c, fn.deferred) }), some (c, fn.deferred))

/-- RunTransition (sec-runtransition) of the configuration `c` for element `el`, returning the new
    run: a deferred configuration is called once for the run with its direction
    (transition.fn.deferred, transition.fn.deferred-each-run); the counterpart is deactivated; a
    run without delay and duration starts at once; otherwise it waits for its delay, and an intro
    without counterpart calls `tick(0, 1)` and applies the styles of `css(0, 1)`
    (transition.run.intro-initial-state). -/
def runTransition (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (deferred : Bool)
    (intro : Bool) (cp : Option Nat) (pend : Option Nat) : UState F × Nat :=
  let cf := C.cfg c
  let S := if deferred then S.addLog el (.deferred intro) else S
  let r := S.runs.length
  let nr : URun F := ⟨el, m, intro, c, cp, .wait (S.now + cf.delay), true, false, false, pend⟩
  let S := { S with runs := S.runs ++ [nr] }
  let S := match cp with
    | some q => S.setRun q (fun x => { x with active := false })
    | none => S
  if cf.immediate then (startRun C S r, r)
  else if intro && cp.isNone then
    let S := if cf.tick then S.addLog el (.tick 0) else S
    (S.setRun r (fun x => { x with styled := cf.css }), r)
  else (S, r)

/-- TransitionIn (sec-transitionin); an exception of GetTransitionConfiguration fails the boundary
    (transition.fn.error), after which nothing else happens in the flush. -/
def transitionIn (S : UState F) (m : Nat) : UState F :=
  if S.failed then S else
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
        | some y => if !y.intro && (C.cfg y.cfg).tick then S.addLog x.el (.tick 1) else S
        | none => S
      | none => S
    else
      let S := if !x.dir.isOut then abortOpt S x.introRun else S
      match getConfig C S m with
      | (S, none) => { S with failed := true }
      | (S, some (c, d)) =>
        let cp := match S.mgr? m with | some y => y.outroRun | none => none
        let (S, r) := runTransition C S x.el (some m) c d true cp none
        S.setMgr m (fun y => { y with introRun := some r })

/-- TransitionOut (sec-transitionout) reporting to the pending removal `p`. -/
def transitionOut (S : UState F) (m : Nat) (p : Nat) : UState F :=
  if S.failed then S else
  match S.mgr? m with
  | none => S
  | some x =>
    if !x.dir.isOut then
      let S := decr S p
      S.setMgr m (fun y => { y with cfg := none })
    else
      let S := { S with inert := x.el :: S.inert.filter (· != x.el) }
      let S := if !x.dir.isIn && x.cfg.isSome then { S with reuses := S.reuses ++ [(x.el, S.now)] }
        else S
      match getConfig C S m with
      | (S, none) => { S with failed := true }
      | (S, some (c, d)) =>
        let cp := match S.mgr? m with | some y => y.introRun | none => none
        let (S, r) := runTransition C S x.el (some m) c d false cp (some p)
        S.setMgr m (fun y => { y with outroRun := some r })

/-! ## Creating, removing and destroying units (sec-intros, sec-outros) -/

/-- The decision of MaybeScheduleIntro (sec-maybescheduleintro) for a directive, given
    IntrosEnabled and the innermost scoping block that encloses the element: `none` when there is
    none (step 2.a), `some ran` with whether it has completed its first run (step 2.b). -/
def schedulesIntro (introsEnabled : Bool) (d : UDir) (innermost : Option Bool) : Bool :=
  introsEnabled && d.isIn && (d.global || innermost.getD true)

/-- The managers of a new element instance and the indices of those whose intro
    MaybeScheduleIntro schedules (sec-createtransitionmanager, sec-maybescheduleintro). -/
def newMgrs (S : UState F) (iid : Nat) (dirs : List UDir) (inn : Option Bool) :
    UState F × List Nat × List Nat :=
  let base := S.mgrs.length
  let ms := (List.range dirs.length).map (· + base)
  let S' := { S with mgrs := S.mgrs ++ dirs.map (fun d => (⟨iid, d, true, none, none, none⟩ : UMgr)) }
  let mine := ((List.range dirs.length).filter (fun i => match dirs[i]? with
    | some d => schedulesIntro S.ie d inn
    | none => false)).map (· + base)
  (S', ms, mine)

/-- A new element instance with its label and teardown (sec-instantiateregularelement). -/
def newEl (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) : UState F × Nat :=
  let iid := S.info.length
  ({ S with info := S.info ++ [(id, path, td)], els := S.els ++ [iid] }, iid)

mutual
/-- Instantiates content (sec-instantiatefragment) and returns the managers whose intro
    MaybeScheduleIntro schedules: `inn` describes the innermost scoping block of the elements
    directly in the content (`none` at the top level of the component, `some true` for content
    that its block adds because of a change of state, transition.intro.local); the content of a
    block that runs for the first time is created with `some false`; `path` is the label of the
    enclosing each items and key blocks. -/
def instL (S : UState F) (inn : Option Bool) (path : List Nat) :
    List UNode → UState F × List INode × List Nat
  | [] => (S, [], [])
  | .el id dirs _ td kids :: rest =>
    let (S, iid) := newEl S id path td
    let (S, ms, mine) := newMgrs S iid dirs inn
    let (S, a, xs) := instL S inn path kids
    let (S, b, ys) := instL S inn path rest
    (S, .el iid ms a :: b, mine ++ xs ++ ys)
  | .ifb _ v kids :: rest =>
    let (S, us, xs) :=
      if truthy (S.var v) then
        let (S, a, xs) := instL S (some false) path kids
        (S, [IUnit.mk [1] .on none a], xs)
      else (S, [], [])
    let (S, b, ys) := instL S inn path rest
    (S, .slot true us :: b, xs ++ ys)
  | .keyb _ v kids :: rest =>
    let k := S.var v
    let (S, a, xs) := instL S (some false) (path ++ [k.headD 0]) kids
    let (S, b, ys) := instL S inn path rest
    (S, .slot true [IUnit.mk k .on none a] :: b, xs ++ ys)
  | .each _ v body :: rest =>
    let (S, us, xs) := (S.var v).foldl (fun (acc : UState F × List IUnit × List Nat) k =>
      let (S, us, xs) := acc
      let (S, a, ys) := instL S (some false) (path ++ [k]) body
      (S, us ++ [IUnit.mk [k] .on none a], xs ++ ys)) (S, [], [])
    let (S, b, ys) := instL S inn path rest
    (S, .slot true us :: b, xs ++ ys)
  | .dyn id v dirs td kids :: rest =>
    let tag := S.var v
    let (S, us, xs) :=
      if truthy tag then
        let (S, iid) := newEl S id (path ++ [tag.headD 0]) td
        let (S, ms, mine) := newMgrs S iid dirs inn
        let (S, a, xs) := instL S inn (path ++ [tag.headD 0]) kids
        (S, [IUnit.mk tag .on none [.el iid ms a]], mine ++ xs)
      else (S, [], [])
    let (S, b, ys) := instL S inn path rest
    (S, .slot false us :: b, xs ++ ys)
  | .later _ :: rest =>
    let (S, b, ys) := instL S inn path rest
    (S, .slot false [] :: b, ys)
  | .nested :: rest =>
    -- a nested call of `mount` returns: IntrosEnabled is restored or set to true (Annex E)
    let S := { S with ie := if C.restoreAfterNested then S.ie else true }
    let (S, b, ys) := instL S inn path rest
    (S, .slot false [] :: b, ys)
end

/-- The value that a teardown sees for variable `w` (transition.outro.teardown-view,
    sec-teardown-view): the value from before the flush that started the removal if that flush
    wrote it, its current value otherwise. -/
def seen (S : UState F) (view : List (Nat × Val)) (w : Nat) : Val :=
  match view.lookup w with
  | some v => v
  | none => S.var w

/-- The template id, label and teardown of an element instance. -/
def infoOf (S : UState F) (iid : Nat) : Nat × List Nat × Option Nat := S.info.getD iid (0, [], none)

/-- StopTransitions (sec-stoptransitions): AbortRun for each run that TransitionIn or TransitionOut has created for
    manager `m` (transition.stop). These are not only [[IntroRun]] and [[OutroRun]]: when both of them wait, a run that
    one of them is to replace can still play. -/
def stopRuns (S : UState F) (m : Nat) : UState F :=
  (List.range S.runs.length).foldl (fun S r => match S.run? r with
    | some x => if x.mgr = some m then abortRun S r else S
    | none => S) S

/-- StopTransitions is a sequence of AbortRun: a relation that AbortRun gives holds for it (sec-stoptransitions). -/
theorem stopRuns_rel {P : UState F → UState F → Prop} (refl : ∀ S, P S S) (trans : ∀ {S1 S2 S3}, P S1 S2 → P S2 S3 → P S1 S3)
    (h : ∀ S r, P S (abortRun S r)) (S : UState F) (m : Nat) : P S (stopRuns S m) := by
  unfold stopRuns
  generalize List.range S.runs.length = l
  induction l generalizing S with
  | nil => exact refl S
  | cons r l ih =>
    rw [List.foldl_cons]
    refine trans ?_ (ih _)
    split
    · split
      · exact h _ _
      · exact refl _
    · exact refl _

/-- StopTransitions changes only the runs (sec-stoptransitions). -/
theorem stopRuns_eq (S : UState F) (m : Nat) : stopRuns S m = { S with runs := (stopRuns S m).runs } :=
  stopRuns_rel (P := fun S S' => S' = { S with runs := S'.runs }) (fun _ => rfl) (fun h1 h2 => by rw [h2, h1]) (fun _ _ => rfl) S m

theorem stopRuns_len (S : UState F) (m : Nat) : (stopRuns S m).runs.length = S.runs.length :=
  stopRuns_rel (P := fun S S' => S'.runs.length = S.runs.length) (fun _ => rfl) (fun h1 h2 => h2.trans h1)
    (fun _ _ => by simp [abortRun, UState.setRun]) S m

/-- The runs after StopTransitions: exactly the runs of the manager are aborted and lose their styles
    (sec-stoptransitions, sec-abortrun). -/
theorem stopRuns_get (S : UState F) (m i : Nat) : (stopRuns S m).runs[i]? =
    (S.runs[i]?).map (fun x => if x.mgr = some m then { x with aborted := true, styled := false } else x) := by
  have key : ∀ (l : List Nat) (S : UState F), (l.foldl (fun S r => match S.run? r with
      | some x => if x.mgr = some m then abortRun S r else S
      | none => S) S).runs[i]? = if i ∈ l then
        (S.runs[i]?).map (fun x => if x.mgr = some m then { x with aborted := true, styled := false } else x) else S.runs[i]? := by
    intro l
    induction l with
    | nil => intro S; simp
    | cons r l ih =>
      intro S
      rw [List.foldl_cons, ih]
      simp only [UState.run?]
      cases hr : S.runs[r]? with
      | none =>
        dsimp only
        by_cases e : i = r
        · subst e; simp [hr]
        · simp [e]
      | some x =>
        dsimp only
        by_cases e : i = r
        · subst e
          by_cases hm : x.mgr = some m <;> simp [hm, hr, abortRun, UState.setRun]
        · by_cases hm : x.mgr = some m
          · simp [hm, abortRun, UState.setRun, e, Ne.symm e]
          · simp [hm, e]
  unfold stopRuns
  rw [key]
  split
  · rfl
  · rename_i h
    have : S.runs[i]? = none := by simpa using h
    simp [this]

/-- The destruction of an element instance (sec-destroyeffect with StopTransitions,
    sec-stoptransitions, and transition.stop): every run of its managers is aborted, and the managers cease to exist,
    a running animation is aborted, its teardown runs with the teardown view `view`, and it
    leaves the document. -/
def destroyEl (S : UState F) (view : List (Nat × Val)) (iid : Nat) (ms : List Nat) : UState F :=
  let S := ms.foldl (fun S m =>
    (stopRuns S m).setMgr m (fun x => { x with alive := false })) S
  let S := match S.anims.lookup iid with
    | some r => { abortRun S r with anims := S.anims.filter (·.1 != iid) }
    | none => S
  let S := match (infoOf S iid).2.2 with
    | some w => S.addLog iid (.teardown (seen S view w))
    | none => S
  { S with els := S.els.filter (· != iid), inert := S.inert.filter (· != iid),
           fixed := S.fixed.filter (· != iid) }

mutual
/-- Destroys content (sec-destroyeffect): its elements, and the units of its blocks, whose
    pending removals are cancelled (they are removed together with the enclosing unit without
    waiting for their outros, transition.outro.local). -/
def destroyL (S : UState F) (view : List (Nat × Val)) : List INode → UState F
  | [] => S
  | .el iid ms kids :: rest => destroyL (destroyL (destroyEl S view iid ms) view kids) view rest
  | .slot _ us :: rest => destroyL (destroyU S view us) view rest
/-- Destroys units (sec-destroyeffect). -/
def destroyU (S : UState F) (view : List (Nat × Val)) : List IUnit → UState F
  | [] => S
  | .mk _ st _ kids :: rest =>
    let S := match st with
      | .leaving p => S.setPend p (fun x => { x with live := false })
      | .on => S
    destroyU (destroyL S view kids) view rest
end

/-- PauseTransitions of a unit (sec-pausetransitions) whose `done` marks it finished (sec-outros):
    a pending removal counts the managers of TransitionsOf, each of which performs TransitionOut;
    without managers `done` is called at once (transition.outro.immediate). -/
def pauseUnit (S : UState F) (grp : Option Nat) : IUnit → UState F × IUnit
  | .mk k _ _ kids =>
    let ms := tOfL S true kids
    let p := S.pends.length
    let S := { S with pends := S.pends ++ [⟨ms.length, true, ms.isEmpty, S.view⟩] }
    let S := ms.foldl (fun S m => transitionOut C S m p) S
    (S, .mk k (.leaving p) grp kids)

/-- A unit selected again while it is being removed (sec-resumetransitions,
    transition.outro.resume): its removal is cancelled, it leaves its outro group
    (transition.outro.each-group-resume), and TransitionIn is performed for the managers of
    TransitionsOf the unit. -/
def resumeUnit (S : UState F) : IUnit → UState F × IUnit
  | .mk k (.leaving p) _ kids =>
    let S := S.setPend p (fun x => { x with live := false })
    let ms := tOfL S true kids
    (ms.foldl (transitionIn C) S, .mk k .on none kids)
  | u => (S, u)

/-- The key of a unit. -/
def IUnit.key : IUnit → Val
  | .mk k _ _ _ => k
/-- The state of a unit. -/
def IUnit.st : IUnit → USt
  | .mk _ s _ _ => s
/-- The content of a unit. -/
def IUnit.kids : IUnit → List INode
  | .mk _ _ _ ks => ks
/-- Replaces the content of a unit. -/
def IUnit.withKids : IUnit → List INode → IUnit
  | .mk k s g _, ks => .mk k s g ks

/-- UpdateBranchSlot (sec-updatebranchslot) for the key `want` (`none`: the block renders
    nothing): the unit with that key is resumed if it is being removed (step 2), or created if
    there is none (step 3, by `create`, which performs the intros), and every other shown unit is
    paused (step 4); the content of the selected unit is updated by `upd`. -/
def slotUpd (S : UState F) (want : Option Val)
    (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode)
    (us : List IUnit) : UState F × List IUnit :=
  -- steps 2 and 3
  let (S, us) := match want with
    | none => (S, us)
    | some k =>
      if us.any (fun u => u.key == k) then
        us.foldl (fun (acc : UState F × List IUnit) (u : IUnit) =>
          let (S, out) := acc
          if u.key == k then
            match u.st with
            | .leaving _ =>
              let (S, u) := resumeUnit C S u
              (S, out ++ [u])
            | .on => (S, out ++ [u])
          else (S, out ++ [u])) (S, [])
      else
        let (S, a) := create S k
        (S, us ++ [IUnit.mk k .on none a])
  -- step 4, then the update of the selected content
  us.foldl (fun (acc : UState F × List IUnit) (u : IUnit) =>
    let (S, out) := acc
    if some u.key == want then
      match u.st with
      | .on =>
        let (S, a) := upd S u.kids
        (S, out ++ [u.withKids a])
      | .leaving _ => (S, out ++ [u])
    else
      match u.st with
      | .on =>
        let (S, u) := pauseUnit C S none u
        (S, out ++ [u])
      | .leaving _ => (S, out ++ [u])) (S, [])

/-- The rectangle top of an item in a list layout: the layout that the generated tests install
    (rows of height 10 in the order of the shown items of the block, `keys`). It is a fixed
    definition of the model, not a parameter: measuring (sec-applyanimation steps 2 and 4) is not
    modelled otherwise, and AnimateEachUpdate (sec-animateeachupdate) compares these rows. -/
def rowTop (keys : List Nat) (k : Nat) : Nat := 10 * keys.idxOf k

/-- Whether `getAnimations()` of element `iid` returns an animation (animate.fix): a run that is not
    aborted and plays or applies styles. Animations that the model does not create, such as CSS
    animations and those of user code, are not covered. -/
def hasAnimation (S : UState F) (iid : Nat) : Bool :=
  S.runs.any (fun x => x.el == iid && !x.aborted && (x.styled || match x.phase with
    | .play _ => true
    | _ => false))

/-- The element of the content of an item of an animated each block (its body is one element,
    animate.placement). -/
def itemEl : List INode → Option Nat
  | .el iid _ _ :: _ => some iid
  | _ => none

/-- ApplyAnimation (sec-applyanimation) for the element of an item that moved from row `fromTop`
    to row `toTop`: the running animation is aborted (step 1, animate.abort), and when the
    rectangle changed (step 3, animate.run.unchanged) the animation function is called (logged)
    and its configuration `a` plays as an intro without counterpart (step 7, animate.play). -/
def applyAnimation (S : UState F) (iid : Nat) (a : Nat) (fromTop toTop : Nat) : UState F :=
  let S := match S.anims.lookup iid with
    | some r => { abortRun S r with anims := S.anims.filter (·.1 != iid) }
    | none => S
  if fromTop == toTop then S
  else
    let S := S.addLog iid (.anim fromTop toTop)
    let (S, r) := runTransition C S iid none a false true none none
    { S with anims := S.anims.filter (·.1 != iid) ++ [(iid, r)] }

/-- Whether the key of a unit is one of the keys `ks` (sec-createeachblock step 3.d.v). -/
def selected (ks : List Nat) (u : IUnit) : Bool := ks.any (fun k => u.key == [k])

/-- The update of a keyed `#each` block (sec-createeachblock step 3, with AnimateEachUpdate,
    sec-animateeachupdate, when its body element has an `animate:` directive with configuration
    `anim`; `oldKs` are the keys of the previous run of the block, whose shown items are in that
    order in the document). The shown items whose keys are not in `ks` are fixed (animate.fix, step 5 of
    AnimateEachUpdate); then, in the order of the items, an item whose key is in `ks` is resumed
    (step 3.d.v.2, leaving its outro group, transition.outro.each-group-resume) or kept and
    updated, and a shown item whose key is not in `ks` is paused in the outro group of this
    update (step 3.f, transition.outro.each-group); then the items of the new keys are created
    with their intros (step 3.d.vi); then the items that existed, stay and were not resumed are
    animated (step 7 of AnimateEachUpdate, animate.run). The order in which the reference
    resumes, updates and pauses different items is not observable in the model (each element has
    its own log) and the order of the units in the list is not the order of the DOM nodes, which
    the model does not observe (Annex E, sec-each-block-keyed-updates). -/
def eachUpd (S : UState F) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode)
    (us : List IUnit) : UState F × List IUnit :=
  let oldOn := oldKs.filter (fun k => us.any (fun u => u.st == .on && u.key == [k]))
  let g := S.ngroups
  let removed := us.filter (fun u => u.st == .on && !selected ks u)
  let S := if removed.isEmpty then S else { S with ngroups := S.ngroups + 1 }
  let S := match anim with
    | some _ => removed.foldl (fun S u => match itemEl u.kids with
      | some iid => if hasAnimation S iid then { S with unfixed := S.unfixed ++ [iid] }
        else { S with fixed := S.fixed ++ [iid] }
      | none => S) S
    | none => S
  let (S, out, resumed) := us.foldl (fun (acc : UState F × List IUnit × List Val) (u : IUnit) =>
    let (S, out, res) := acc
    if selected ks u then
      match u.st with
      | .leaving _ =>
        let S := match itemEl u.kids with
          | some iid => { S with fixed := S.fixed.filter (· != iid) }
          | none => S
        let (S, u') := resumeUnit C S u
        (S, out ++ [u'], res ++ [u.key])
      | .on =>
        let (S, a) := upd S (u.key.headD 0) u.kids
        (S, out ++ [u.withKids a], res)
    else
      match u.st with
      | .on =>
        let (S, u') := pauseUnit C S (some g) u
        (S, out ++ [u'], res)
      | .leaving _ => (S, out ++ [u], res)) (S, [], [])
  let (S, out) := ks.foldl (fun (acc : UState F × List IUnit) k =>
    let (S, out) := acc
    if out.any (fun u => u.key == [k]) then (S, out)
    else
      let (S, a) := create S k
      (S, out ++ [IUnit.mk [k] .on none a])) (S, out)
  let S := match anim with
    | some a => ks.foldl (fun S k => match out.find? (fun u => u.key == [k]) with
      | some u => match itemEl u.kids with
        | some iid =>
          if oldOn.contains k && !resumed.contains [k] then
            applyAnimation C S iid a (rowTop oldOn k) (rowTop ks k)
          else S
        | none => S
      | none => S) S
    | none => S
  (S, out)

/-- The first element of a list (the element of a `<svelte:element>` unit). -/
def firstEl : List INode → Option (Nat × List Nat × List INode)
  | .el iid ms kids :: _ => some (iid, ms, kids)
  | _ => none

/-- Performs TransitionIn for each manager (MaybeScheduleIntro step 3, sec-maybescheduleintro). -/
def intros (S : UState F) (ms : List Nat) : UState F := ms.foldl (transitionIn C) S

mutual
/-- The update of content after a flush wrote variables (sec-createifblock, sec-createkeyblock,
    sec-createsvelteelement, sec-createeachblock), in document order. The content of units that
    are being removed is not updated. -/
def updL (S : UState F) (path : List Nat) : List UNode → List INode → UState F × List INode
  | [], is => (S, is)
  | .el _ _ _ _ kidsT :: restT, .el iid ms kids :: rest =>
    let (S, a) := updL S path kidsT kids
    let (S, b) := updL S path restT rest
    (S, .el iid ms a :: b)
  | .ifb _ v kidsT :: restT, .slot sc us :: rest =>
    let want := if truthy (S.var v) then some [1] else none
    let (S, us) := slotUpd C S want
      (fun S _ => let (S, a, ms) := instL C S (some true) path kidsT; (intros C S ms, a))
      (fun S ks => updL S path kidsT ks) us
    let (S, b) := updL S path restT rest
    (S, .slot sc us :: b)
  | .keyb _ v kidsT :: restT, .slot sc us :: rest =>
    let want := S.var v
    let (S, us) := slotUpd C S (some want)
      (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k.headD 0]) kidsT; (intros C S ms, a))
      (fun S ks => updL S (path ++ [want.headD 0]) kidsT ks) us
    let (S, b) := updL S path restT rest
    (S, .slot sc us :: b)
  | .dyn id v dirs td kidsT :: restT, .slot sc us :: rest =>
    let tag := S.var v
    let want := if truthy tag then some tag else none
    let create := fun (S : UState F) (k : Val) =>
      let (S, iid) := newEl S id (path ++ [k.headD 0]) td
      let (S, ms, mine) := newMgrs S iid dirs (some true)
      let (S, a, xs) := instL C S (some true) (path ++ [k.headD 0]) kidsT
      (intros C S (mine ++ xs), [INode.el iid ms a])
    -- transition.svelte-element.replace: a change from one tag name to another destroys the
    -- element at once and creates the new one with IntrosEnabled false
    let replace := us.any (fun u => u.st == .on && truthy u.key && want.isSome && some u.key != want)
    let (S, us) := if replace then
      let S := us.foldl (fun S u => if u.st == .on then destroyL S S.view u.kids else S) S
      let us := us.filter (fun u => u.st != .on)
      let ie := S.ie
      let (S, us) := slotUpd C { S with ie := false } want create
        (fun S ks => match firstEl ks with
          | some (iid, ms, kids) =>
            let (S, a) := updL S (path ++ [tag.headD 0]) kidsT kids
            (S, [INode.el iid ms a])
          | none => (S, ks)) us
      ({ S with ie := ie }, us)
    else slotUpd C S want create
      (fun S ks => match firstEl ks with
        | some (iid, ms, kids) =>
          let (S, a) := updL S (path ++ [tag.headD 0]) kidsT kids
          (S, [INode.el iid ms a])
        | none => (S, ks)) us
    let (S, b) := updL S path restT rest
    (S, .slot sc us :: b)
  | .each _ v body :: restT, .slot sc us :: rest =>
    let anim := match body with
      | [.el _ _ (some a) _ _] => some a
      | _ => none
    let (S, us) := eachUpd C S anim ((S.view.lookup v).getD (S.var v)) (S.var v)
      (fun S k => let (S, a, ms) := instL C S (some true) (path ++ [k]) body; (intros C S ms, a))
      (fun S k ks => updL S (path ++ [k]) body ks) us
    let (S, b) := updL S path restT rest
    (S, .slot sc us :: b)
  | .later kidsT :: restT, .slot sc us :: rest =>
    let (S, us) := us.foldl (fun (acc : UState F × List IUnit) (u : IUnit) =>
      let (S, out) := acc
      match u.st with
      | .on => let (S, a) := updL S path kidsT u.kids; (S, out ++ [u.withKids a])
      | .leaving _ => (S, out ++ [u])) (S, [])
    let (S, b) := updL S path restT rest
    (S, .slot sc us :: b)
  | _ :: restT, i :: rest =>
    let (S, b) := updL S path restT rest
    (S, i :: b)
  | _ :: _, [] => (S, [])
end

/-! ## Sweeping finished units (sec-outros) -/

/-- Whether a unit is finished: its removal has called `done` (sec-pausetransitions). -/
def unitDone (S : UState F) (u : IUnit) : Bool :=
  match u.st with
  | .leaving p => match S.pends[p]? with
    | some x => x.live && x.done
    | none => false
  | .on => false

/-- The group of a unit. -/
def IUnit.grp : IUnit → Option Nat
  | .mk _ _ g _ => g

/-- Whether a finished unit is destroyed now: a branch of a branch slot at once (sec-updatebranchslot
    step 4.b), an item of an each block when every item of its outro group is finished
    (transition.outro.each-group). -/
def removable (S : UState F) (all : List IUnit) (u : IUnit) : Bool :=
  unitDone S u && match u.grp with
    | none => true
    | some g => all.all (fun v => v.grp != some g || unitDone S v)

/-- The teardown view of a unit's removal (transition.outro.teardown-view). -/
def viewOf (S : UState F) (u : IUnit) : List (Nat × Val) :=
  match u.st with
  | .leaving p => (S.pends.getD p ⟨0, false, false, []⟩).view
  | .on => []

mutual
/-- Destroys the finished units of content (sec-outros: `done` destroys the unit, and its DOM
    nodes are removed). -/
def sweepL (S : UState F) : List INode → UState F × List INode
  | [] => (S, [])
  | .el iid ms kids :: rest =>
    let (S, a) := sweepL S kids
    let (S, b) := sweepL S rest
    (S, .el iid ms a :: b)
  | .slot sc us :: rest =>
    let (S, a) := sweepU S us us
    let (S, b) := sweepL S rest
    (S, .slot sc a :: b)
/-- Destroys the finished units of a block whose units were `all`. -/
def sweepU (S : UState F) (all : List IUnit) : List IUnit → UState F × List IUnit
  | [] => (S, [])
  | .mk k st g kids :: rest =>
    if removable S all (.mk k st g kids) then
      let S := destroyL S (viewOf S (.mk k st g kids)) kids
      sweepU S all rest
    else
      let (S, a) := sweepL S kids
      let (S, b) := sweepU S all rest
      (S, .mk k st g a :: b)
end

/-- Sweeps the tree of the state. -/
def sweep (S : UState F) : UState F :=
  let (S, t) := sweepL S S.tree
  { S with tree := t }

/-- A boundary that failed (transition.fn.error, sec-invokeerrorboundary): its content is
    destroyed without outros and replaced by its `failed` snippet (the template is the content of
    one `<svelte:boundary>`), so every pending removal, all of which are inside it, is
    cancelled. -/
def failCheck (S : UState F) : UState F :=
  if S.failed then
    let S := destroyL S S.view S.tree
    { S with tree := [], pends := S.pends.map (fun x => { x with live := false }) }
  else S

/-! ## The fake clock -/

/-- The next run that is due at or before `T` (its delay ends, sec-runtransition step 6, or its
    animation finishes, sec-startrun step 10): the earliest, the first created among those due at
    the same time. -/
def nextDue (S : UState F) (T : F) : Option (Nat × F) :=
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

/-- Processes the runs that are due at or before `T`, at their times, in order: StartRun when a
    delay ends, FinishRun when an animation finishes, each followed by the destruction of the
    units that became finished. -/
def settle (S : UState F) (T : F) : Nat → UState F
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
      settle (sweep S) T fuel

/-- The fuel of `settle`: each run starts and finishes at most once. -/
def fuelOf (S : UState F) : Nat := 2 * S.runs.length + 2

/-- An animation frame at clock time `T`: runs due by `T` start or finish, then `tick` is called
    for each run that plays and started before `T` (transition.run.tick). -/
def frame (S : UState F) (T : F) : UState F :=
  let S := settle C S T (fuelOf S)
  let S := { S with now := T }
  (List.range S.runs.length).foldl (fun S r =>
    match S.run? r with
    | some x =>
      match x.phase with
      | .play tm =>
        if !x.aborted && (C.cfg x.cfg).tick && tm.start < T then
          S.addLog x.el (.tick (tm.progress T))
        else S
      | _ => S
    | none => S) S

/-- Ends a step of the client: a failed boundary, finished units, and the runs without delay. -/
def finish (S : UState F) : UState F :=
  let S := sweep (failCheck S)
  settle C S S.now (fuelOf S)

/-- A flush that writes variables (sec-flush): the teardown view of the flush holds their values
    before it (sec-teardown-view), IntrosEnabled is true, the blocks are updated in document
    order, then finished units are destroyed and the runs without delay start. Once the boundary
    has failed, the content is its `failed` snippet and nothing more happens. -/
def flush (S : UState F) (writes : List (Nat × Val)) : UState F :=
  let view := writes.foldl (fun (acc : List (Nat × Val)) (v, _) =>
    if acc.any (·.1 == v) then acc else acc ++ [(v, S.var v)]) []
  let env := writes.reverse ++ S.env
  let S := { S with env := env, view := view, ie := true }
  if S.failed then S else
  let (S, t) := updL C S [] C.prog S.tree
  finish C { S with tree := t }

/-- The state after `mount` (`hydrate` is `mount` with the intro option false by default,
    transition.intro.hydrate-option) with the initial values `env0` of the variables:
    IntrosEnabled is the intro option while the component is instantiated
    (transition.intro.mount-option), apart from the effect of nested calls of `mount`; the
    elements at the top level have no enclosing scoping block (sec-maybescheduleintro step 2.a);
    IntrosEnabled is true when `mount` returns. -/
def mount (env0 : List (Nat × Val)) (intro : Bool) : UState F :=
  let S0 : UState F := ⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩
  let (S, t, ms) := instL C S0 none [] C.prog
  let S := { S with tree := t, ie := true }
  finish C (intros C S ms)

mutual
/-- Shows the content of `later` nodes that has not been shown yet (transition.intro.async): it is
    created with IntrosEnabled equal to the intro option of `mount`, at the top level. -/
def resolveL (S : UState F) : List UNode → List INode → UState F × List INode
  | [], is => (S, is)
  | .el _ _ _ _ kidsT :: restT, .el iid ms kids :: rest =>
    let (S, a) := resolveL S kidsT kids
    let (S, b) := resolveL S restT rest
    (S, .el iid ms a :: b)
  | .later kidsT :: restT, .slot sc [] :: rest =>
    let ie := S.ie
    let (S, a, ms) := instL C { S with ie := S.mountIntro } none [] kidsT
    let S := intros C { S with ie := ie } ms
    let (S, b) := resolveL S restT rest
    (S, .slot sc [IUnit.mk [] .on none a] :: b)
  | _ :: restT, i :: rest =>
    let (S, b) := resolveL S restT rest
    (S, i :: b)
  | _ :: _, [] => (S, [])
end

/-- The step at which the promises of `later` content settle (transition.intro.async). -/
def resolve (S : UState F) : UState F :=
  if S.failed then S else
  let (S, t) := resolveL C S C.prog S.tree
  finish C { S with tree := t }

/-- The elements whose inline style has styles of a transition (transition.run.css,
    transition.run.fill, sec-abortrun). -/
def styledEls (S : UState F) : List Nat :=
  S.els.filter (fun e => S.runs.any (fun x => x.styled && !x.aborted && x.el == e))

end MotionU
end SvelteRender
