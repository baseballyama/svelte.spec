/-
  Annex D.6 (SvelteRender), package 13-transitions-10: animations of the items of a keyed each block and
  the fixing of its removed items (sec-animate-directive-runtime, animate.run, animate.run.unchanged,
  animate.run.resumed, animate.params, animate.play, animate.no-events, animate.abort, animate.fix,
  animate.fix.positioned, animate.unfix).

  The machine has one animated each block whose items have one element each, with an `animate:` directive,
  local transition directives and inline styles. The host is a parameter: the bounding rectangle and the
  computed `position`, `width` and `height` of an element are functions of what the document is (`Dom`):
  the elements of the items in order, their inline styles, and the Web Animations that apply to them. So a
  rectangle can depend on the order, on a running animation, or on whether another item is in the flow.

  `flush` performs AnimateEachUpdate (sec-animateeachupdate) step by step: it measures the items that
  existed, selects the outroing ones again and unfixes them, creates and moves the items, measures and
  fixes the removed ones, pauses them, and then performs ApplyAnimation (sec-applyanimation) for the items
  of `moving`. The transition runs (sec-transition-run-record) of transitions and of animations are played
  by the same functions; the timing is that of `Motion.startTiming` (sec-startrun).
  What an operation puts on the microtask queue happens at the end of the flush, which drains it
  (sec-flush). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.MotionLib

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Pkg13Transitions10

open Lean.Grind
open Motion (Config Timing startTiming Rect)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## The host -/

/-- The inline styles that fixing reads and writes, as strings (sec-animate-fix); `""` is an absent
    declaration. -/
structure Inline where
  position : String
  width : String
  height : String
  transform : String
  deriving DecidableEq, Repr, Inhabited

/-- The computed `position`, `width` and `height` of an element (step 5 of sec-animateeachupdate). -/
structure Computed where
  position : String
  width : String
  height : String
  deriving DecidableEq, Repr

/-- A Web Animation of a run that `getAnimations()` returns: its element, the directive of its run (`none`
    for an animation of `animate:`), whether it has keyframes of a `css` function, and the progress of the
    run (sec-startrun step 7). -/
structure Effect (F : Type) where
  el : Nat
  dir : Option Nat
  css : Bool
  t : F

/-- What the host sees of the each block: the elements of its items in the order of the collection, the
    elements that are removed but still in the document (their place is implementation-defined,
    sec-annex-e-implementation-defined), the inline styles, and the Web Animations of the runs. -/
structure Dom (F : Type) where
  shown : List Nat
  leaving : List Nat
  inline : Nat → Inline
  effects : List (Effect F)

/-- The host: getBoundingClientRect() and getComputedStyle() as functions of the document
    (sec-animateeachupdate steps 2 and 5, sec-applyanimation step 2), and ToString of a number
    (ECMA-262), for the text of the translation. -/
structure Host (F : Type) where
  rect : Dom F → Nat → Rect F
  computed : Dom F → Nat → Computed
  num : F → String

/-! ## The program -/

/-- The state that the component reads in the directive: the function and a value of the parameters
    expression. -/
abbrev Env := Nat × Nat

/-- A local transition directive of the element of an item (sec-transition-directive-static-semantics). -/
structure Dir (F : Type) where
  isIn : Bool
  isOut : Bool
  cfg : Config F

/-- The component: the transition directives of the element of an item, the function reference of its
    `animate:` directive (evaluated in the state, step 4 of sec-applyanimation), its parameters expression,
    if it has one (evaluated in the state and for the key of the item, step 5), the animation functions
    (sec-animation-functions: the configuration that function `f` returns for the rectangles and the
    parameters; for a deferred one, the configuration that it returns when RunTransition calls it, which
    is in the same flush, sec-transition-deferred), and the inline styles that the element of a key is created with. -/
structure Prog (F : Type) where
  dirs : List (Dir F)
  fn : Env → Nat
  par : Option (Env → Nat → Nat)
  anim : Nat → Rect F → Rect F → Option Nat → Config F
  init : Nat → Inline

/-! ## Runs and the state -/

/-- The phase of a run (sec-transition-run-record): its delay lasts until `due`, it plays with the timing
    of StartRun, or it finished at a clock time. -/
inductive Phase (F : Type) where
  | wait (due : F)
  | play (tm : Timing F)
  | fin (tm : Timing F) (at_ : F)

/-- A transition run (sec-transition-run-record): its element, its directive (`none` for an animation,
    sec-applyanimation step 7), its direction (`intro`: [[Target]] 1), its configuration, [[Counterpart]],
    the clock time of its request, its phase, whether the task of step 6 of RunTransition has run
    (`begun`), whether [[OnFinish]] is still active, [[Aborted]], and whether its Web Animation applies
    styles of its `css` function. -/
structure Run (F : Type) where
  el : Nat
  dir : Option Nat
  intro : Bool
  cfg : Config F
  cp : Option Nat
  req : F
  phase : Phase F
  begun : Bool
  active : Bool
  aborted : Bool
  styled : Bool

/-- [[Target]] of a run (sec-transition-run-record). -/
def Run.target (x : Run F) : F := if x.intro then 1 else 0

/-- RunProgress (sec-runprogress) at the clock time `T`. -/
def Run.progress (x : Run F) (T : F) : F :=
  match x.phase with
  | .wait _ => 1 - x.target
  | .play tm => tm.progress T
  | .fin _ _ => x.target

/-- Whether the run has finished (sec-finishrun). -/
def Run.done (x : Run F) : Bool :=
  match x.phase with
  | .fin _ _ => true
  | _ => false

/-- An item of the each block: the element of its content, its key, and, while it is being removed, its
    outro group and the outro runs that it waits for (transition.outro.each-group). -/
structure Item where
  el : Nat
  key : Nat
  out : Option (Nat × List Nat)
  deriving DecidableEq, Repr

/-- An entry of the log: a transition event dispatched by the run `r` at an element
    (sec-transition-events), a call of the `tick` function of the run, a call of the animation function `f`
    with its parameters and `{ from, to }`, whose configuration the run `r` plays (sec-applyanimation
    step 6). -/
inductive Log (F : Type) where
  | event (r el : Nat) (name : String)
  | tick (r el : Nat) (t : F)
  | anim (r el f : Nat) (par : Option Nat) (fromR toR : Rect F)

/-- Whether an entry is a call of the animation function. -/
def Log.isAnim : Log F → Bool
  | .anim .. => true
  | _ => false

/-- The state of the client: the clock, the state of the component, the keys of the collection, the items,
    the number of elements created, the number of outro groups, the runs, [[IntroRun]] (`true`) and
    [[OutroRun]] of each directive of each element, the run of the animation record of each element, the
    inline styles, the styles that fixing saved (animate.unfix), the elements with an animation that the
    program does not control (started by user code, or a CSS animation), and the log with clock times. -/
structure St (F : Type) where
  now : F
  env : Env
  order : List Nat
  items : List Item
  next : Nat
  ngroups : Nat
  runs : List (Run F)
  latest : Nat → Nat → Bool → Option Nat
  anims : Nat → Option Nat
  inline : Nat → Inline
  saved : Nat → Option Inline
  user : List Nat
  log : List (F × Log F)

namespace St

/-- Updates the run `r`. -/
def setRun (S : St F) (r : Nat) (f : Run F → Run F) : St F := { S with runs := S.runs.modify r f }
/-- Appends an entry to the log at the current clock time. -/
def add (S : St F) (e : Log F) : St F := { S with log := S.log ++ [(S.now, e)] }
/-- Sets [[IntroRun]] or [[OutroRun]] of a manager (sec-transition-manager). -/
def setLatest (S : St F) (el d : Nat) (b : Bool) (r : Option Nat) : St F :=
  { S with latest := fun e i c => if e = el ∧ i = d ∧ c = b then r else S.latest e i c }
/-- Sets the run of the animation record of an element (sec-animate-directive-runtime). -/
def setAnim (S : St F) (el : Nat) (r : Option Nat) : St F :=
  { S with anims := fun e => if e = el then r else S.anims e }

end St

/-- The Web Animation of a run that `getAnimations()` returns: from the task of step 6 of RunTransition
    until the run is aborted, or until it has finished and applies no styles. -/
def effectOf (now : F) (x : Run F) : Option (Effect F) :=
  if x.begun && !x.aborted && (!x.done || x.styled) then some ⟨x.el, x.dir, x.cfg.css, x.progress now⟩
  else none

/-- The document of the state. -/
def dom (S : St F) : Dom F where
  shown := (S.items.filter (fun i => S.order.contains i.key)).map (·.el)
  leaving := (S.items.filter (fun i => !S.order.contains i.key)).map (·.el)
  inline := S.inline
  effects := S.runs.filterMap (effectOf S.now)

/-- Whether `getAnimations()` of an element returns something (animate.fix): the Web Animation of a run, or
    an animation that the program does not control. -/
def getAnims (S : St F) (el : Nat) : Bool :=
  S.user.contains el || (dom S).effects.any (fun e => e.el == el)

/-! ## Runs (sec-transition-run) -/

/-- AbortRun (sec-abortrun). -/
def abortRun (S : St F) (r : Nat) : St F :=
  S.setRun r (fun x => { x with aborted := true, styled := false })

/-- AbortRun of a run, if any (sec-abortrun). -/
def abortOpt (S : St F) : Option Nat → St F
  | some r => abortRun S r
  | none => S

/-- FinishRun (sec-finishrun): the final `tick`, then [[OnFinish]]: for a transition the end event, and for
    an intro AbortRun and the reset of [[IntroRun]] (sec-transitionin step 6.b); for an animation AbortRun
    and the reset of the animation record (step 7 of sec-applyanimation). -/
def finishRun (S : St F) (r : Nat) : St F :=
  match S.runs[r]? with
  | none => S
  | some x =>
    match x.phase with
    | .play tm =>
      let S := S.setRun r (fun x => { x with phase := .fin tm S.now })
      let S := if x.cfg.tick then S.add (.tick r x.el x.target) else S
      if !x.active then S
      else match x.dir with
        | none => (abortRun S r).setAnim x.el none
        | some d =>
          let S := S.add (.event r x.el (if x.intro then "introend" else "outroend"))
          if x.intro then (abortRun S r).setLatest x.el d true none else S
    | _ => S

/-- Step 3 of StartRun (sec-startrun): the progress of the counterpart, or 1 − [[Target]]. -/
def startsAt (S : St F) (x : Run F) : F :=
  match x.cp with
  | some q => match S.runs[q]? with
    | some y => y.progress S.now
    | none => 1 - x.target
  | none => 1 - x.target

/-- DeactivateRun of a run, if any (sec-deactivaterun). -/
def deactivate (S : St F) : Option Nat → St F
  | some q => S.setRun q (fun x => { x with active := false })
  | none => S

/-- StartRun (sec-startrun) at the current clock time: the start event of a transition, the progress of the
    counterpart, which is aborted, or 1 − [[Target]], and the timing; a run of duration 0 finishes at once
    (step 5). -/
def startRun (S : St F) (r : Nat) : St F :=
  match S.runs[r]? with
  | none => S
  | some x =>
    let S := if x.dir.isSome then
      S.add (.event r x.el (if x.intro then "introstart" else "outrostart")) else S
    let t1 := startsAt S x
    let S := abortOpt S x.cp
    let tm := startTiming x.cfg x.target t1 S.now
    if tm.dur = 0 then
      finishRun (S.setRun r (fun x => { x with phase := .play tm, styled := x.cfg.css && !x.intro })) r
    else S.setRun r (fun x => { x with phase := .play tm, styled := x.cfg.css })

/-- RunTransition (sec-runtransition) for a configuration that is not callable: the counterpart is
    deactivated (step 3); without a duration and a delay the run starts now (step 5); otherwise its task is
    put on the microtask queue (step 6), `begun` is false. Returns the run. -/
def request (S : St F) (el : Nat) (dir : Option Nat) (c : Config F) (intro : Bool) (cp : Option Nat) :
    St F × Nat :=
  let r := S.runs.length
  let S := deactivate S cp
  let x : Run F := ⟨el, dir, intro, c, cp, S.now, .wait (S.now + c.delay), c.immediate, true, false, false⟩
  let S := { S with runs := S.runs ++ [x] }
  (if c.immediate then startRun S r else S, r)

/-- The task of step 6 of RunTransition (sec-runtransition): an intro without counterpart calls
    `tick(0, 1)` and applies the styles of `css(0, 1)`. -/
def beginRun (S : St F) (r : Nat) : St F :=
  match S.runs[r]? with
  | none => S
  | some x =>
    if x.begun || x.aborted then S
    else
      let first := x.intro && x.cp.isNone
      let S := S.setRun r (fun x => { x with begun := true, styled := first && x.cfg.css })
      if first && x.cfg.tick then S.add (.tick r x.el 0) else S

/-- A run at the current clock time: it starts when its delay has elapsed (sec-runtransition step 6.a.iii)
    and finishes when its animation has (sec-startrun step 10). -/
def advance (S : St F) (r : Nat) : St F :=
  match S.runs[r]? with
  | none => S
  | some x =>
    if x.aborted then S
    else match x.phase with
      | .wait due => if S.now < due then S else startRun S r
      | .play tm => if S.now < tm.endsAt then S else finishRun S r
      | .fin _ _ => S

/-! ## Transitions (sec-transitionin, sec-transitionout) -/

/-- TransitionIn (sec-transitionin) of the directive `d` of an element; the configuration does not depend
    on the state here. -/
def transitionIn (S : St F) (el : Nat) (d : Nat × Dir F) : St F :=
  if !d.2.isIn then abortOpt S (S.latest el d.1 false)
  else
    let S := if !d.2.isOut then abortOpt S (S.latest el d.1 true) else S
    let (S, r) := request S el (some d.1) d.2.cfg true (S.latest el d.1 false)
    S.setLatest el d.1 true (some r)

/-- TransitionOut (sec-transitionout) of the directive `d` of an element; returns the outro run. -/
def transitionOut (S : St F) (el : Nat) (d : Nat × Dir F) : St F × List Nat :=
  if !d.2.isOut then (S, [])
  else
    let (S, r) := request S el (some d.1) d.2.cfg false (S.latest el d.1 true)
    (S.setLatest el d.1 false (some r), [r])

variable (P : Prog F) (H : Host F)

/-- The directives with their numbers (sec-transitionsof: the element is directly in the item). -/
def Prog.numbered : List (Nat × Dir F) := P.dirs.zipIdx.map (fun x => (x.2, x.1))

/-- TransitionIn for the element of an item (sec-resumetransitions, sec-maybescheduleintro). -/
def intros (S : St F) (el : Nat) : St F := P.numbered.foldl (fun S d => transitionIn S el d) S

/-- PauseTransitions of an item (sec-pausetransitions); returns the outro runs that it waits for. -/
def outros (S : St F) (el : Nat) : St F × List Nat :=
  P.numbered.foldl (fun acc d =>
    let (S, r) := transitionOut acc.1 el d
    (S, acc.2 ++ r)) (S, [])

/-! ## AnimateEachUpdate (sec-animateeachupdate) -/

/-- The items of the block for the new keys that exist, in the order of the new keys (step 2). -/
def present (S : St F) (ks : List Nat) : List Item :=
  ks.filterMap (fun k => S.items.find? (fun i => i.key == k))

/-- Restores the inline styles that fixing saved (step 3, animate.unfix). -/
def unfix (S : St F) (el : Nat) : St F :=
  { S with
    inline := fun e => if e = el then (S.saved el).getD (S.inline el) else S.inline e
    saved := fun e => if e = el then none else S.saved e }

/-- The items whose removal had started and that are selected again are unfixed and selected again
    (step 3, sec-resumetransitions). -/
def resumeAll (S : St F) (ks : List Nat) : St F :=
  ((present S ks).filter (·.out.isSome)).foldl (fun S i => intros P (unfix S i.el) i.el) S

/-- The new keys without an item. -/
def news (S : St F) (ks : List Nat) : List Nat := ks.filter (fun k => !S.items.any (fun i => i.key == k))

/-- Creates the new items and moves the existing ones to their new positions (step 4). -/
def place (S : St F) (ks : List Nat) : St F :=
  let new := news S ks
  { S with
    order := ks
    items := ks.map (fun k => match S.items.find? (fun i => i.key == k) with
        | some i => { i with out := none }
        | none => ⟨S.next + new.idxOf k, k, none⟩) ++
      S.items.filter (fun i => !ks.contains i.key)
    next := S.next + new.length
    inline := fun e => if e < S.next then S.inline e else P.init (new.getD (e - S.next) 0) }

/-- The items that the update removes (step 5): the ones whose removal starts now. -/
def removedOf (S : St F) (ks : List Nat) : List Item :=
  S.items.filter (fun i => i.out.isNone && !ks.contains i.key)

/-- Whether a computed `position` takes the element out of the flow (animate.fix.positioned). -/
def positioned (p : String) : Bool := p == "absolute" || p == "fixed"

/-- The text of a translation (animate.fix). -/
def translate (dx dy : F) : String := "translate(" ++ H.num dx ++ "px, " ++ H.num dy ++ "px)"

/-- A transform appended after a space, or alone when there was none (animate.fix). -/
def appendTransform (old new : String) : String := if old = "" then new else old ++ " " ++ new

/-- The removed elements that are fixed: `getAnimations()` is empty and the computed `position` is neither
    `absolute` nor `fixed` (animate.fix, animate.fix.positioned). -/
def fixIds (S : St F) (els : List Nat) : List Nat :=
  els.filter (fun el => !getAnims S el && !positioned (H.computed (dom S) el).position)

/-- The document after the inline position, width and height of every fixed item have been set, with the
    computed values from before any of them was (step 5, animate.fix). -/
def takenOut (S : St F) (els : List Nat) : Dom F :=
  { dom S with inline := fun e =>
      if (fixIds H S els).contains e then
        { S.inline e with position := "absolute", width := (H.computed (dom S) e).width,
                          height := (H.computed (dom S) e).height }
      else S.inline e }

/-- Fixes the removed items (step 5, sec-animate-fix): the from rectangle is that of the document before,
    the translation is computed when all of them have been taken out of the layout, and the styles from
    before are saved. -/
def fix (S : St F) (els : List Nat) : St F :=
  let ids := fixIds H S els
  let out := takenOut H S els
  { S with
    inline := fun e =>
      if ids.contains e then
        let a := H.rect (dom S) e
        let b := H.rect out e
        if a.left = b.left ∧ a.top = b.top then out.inline e
        else
          let t := translate H (a.left - b.left) (a.top - b.top)
          { out.inline e with transform := appendTransform (S.inline e).transform t }
      else S.inline e
    saved := fun e =>
      if ids.contains e then some (S.inline e) else if els.contains e then none else S.saved e }

/-- PauseTransitions for the removed items, which form an outro group (step 6). -/
def pauseAll (S : St F) (rem : List Item) : St F :=
  let (S, ws) := rem.foldl (fun acc i =>
    let (S, w) := outros P acc.1 i.el
    (S, acc.2 ++ [(i.el, w)])) (S, ([] : List (Nat × List Nat)))
  { S with
    ngroups := S.ngroups + 1
    items := S.items.map (fun i => match ws.lookup i.el with
      | some w => { i with out := some (S.ngroups, w) }
      | none => i) }

/-- ApplyAnimation (sec-applyanimation) for the element `m.1` with the key `m.2.1` and the from rectangle
    `m.2.2`: AbortRun of the running animation, the to rectangle, the comparison, the evaluation of the
    function reference and of the parameters expression, the call, and the run. -/
def applyAnim (S : St F) (m : Nat × Nat × Rect F) : St F :=
  let S := (abortOpt S (S.anims m.1)).setAnim m.1 none
  let toR := H.rect (dom S) m.1
  if m.2.2.same toR then S
  else
    let f := P.fn S.env
    let p := P.par.map (fun g => g S.env m.2.1)
    let S := S.add (.anim S.runs.length m.1 f p m.2.2 toR)
    let (S, r) := request S m.1 none (P.anim f m.2.2 toR p) true none
    S.setAnim m.1 (some r)

/-! ## The operations -/

/-- Whether an item still waits for an outro (sec-pausetransitions). -/
def waits (S : St F) (i : Item) : Bool :=
  match i.out with
  | some (_, ws) => ws.any (fun r => match S.runs[r]? with
    | some x => !x.done
    | none => false)
  | none => false

/-- Whether an item is destroyed now: no item of its outro group waits (transition.outro.each-group). -/
def goneNow (S : St F) (i : Item) : Bool :=
  match i.out with
  | some (g, _) => !S.items.any (fun j => (j.out.map (·.1) == some g) && waits S j)
  | none => false

/-- Destroys the items of the finished outro groups; their runs are aborted (sec-outros,
    sec-destroyeffect). -/
def sweep (S : St F) : St F :=
  let gone := (S.items.filter (goneNow S)).map (·.el)
  { S with
    items := S.items.filter (fun i => !goneNow S i)
    runs := S.runs.map (fun x => if gone.contains x.el then { x with aborted := true, styled := false } else x) }

/-- The tasks of the runs that the flush requested, then the runs that are due, then the items whose
    outros have finished. -/
def finish (S : St F) : St F :=
  let S := (List.range S.runs.length).foldl beginRun S
  sweep ((List.range S.runs.length).foldl advance S)

/-- The items that AnimateEachUpdate animates (steps 2 and 3), as the element, the key and the from
    rectangle, measured before the DOM is changed: the new keys that have an item whose removal had not
    started. -/
def moving (S : St F) (ks : List Nat) : List (Nat × Nat × Rect F) :=
  ((present S ks).filter (·.out.isNone)).map (fun i => (i.el, i.key, H.rect (dom S) i.el))

/-- Steps 3 and 4 of AnimateEachUpdate. -/
def placed (S : St F) (ks : List Nat) : St F := place P (resumeAll P S ks) ks

/-- The state in which step 7 of AnimateEachUpdate starts: after the removed items have been fixed and
    paused, the intros of the new items have been requested, and the effects of the flush have written
    `late` to the state of the component. -/
def updated (S : St F) (ks : List Nat) (late : Env) : St F :=
  let S₁ := placed P S ks
  let rem := removedOf S₁ ks
  let S₂ := pauseAll P (fix H S₁ (rem.map (·.el))) rem
  let S₃ := ((news S ks).map (fun k => S.next + (news S ks).idxOf k)).foldl (intros P) S₂
  { S₃ with env := late }

/-- A flush that sets the collection to the items with the keys `ks` and the state of the component to
    `env`, which effects of the flush then set to `late` (the same value if there are none): the update of
    the each block with AnimateEachUpdate (sec-animateeachupdate) and what the microtask queue holds. -/
def flush (S : St F) (ks : List Nat) (env late : Env) : St F :=
  finish ((moving H S ks).foldl (applyAnim P H) (updated P H { S with env := env } ks late))

/-- An animation frame at the clock time `T`: the runs that are due start or finish, the items whose
    outros have finished are destroyed, and `tick` is called for the runs that played before
    (transition.run.tick). -/
def frame (S : St F) (T : F) : St F :=
  let S := finish { S with now := T }
  (List.range S.runs.length).foldl (fun S r => match S.runs[r]? with
    | some x => match x.phase with
      | .play tm => if !x.aborted && x.cfg.tick && decide (tm.start < S.now) then
          S.add (.tick r x.el (tm.progress S.now)) else S
      | _ => S
    | none => S) S

/-- The state after `mount` with a collection: the items are created with the block, so their local intros
    do not play (transition.intro.local). -/
def mount (ks : List Nat) (env : Env) : St F where
  now := 0
  env := env
  order := ks
  items := ks.zipIdx.map (fun x => ⟨x.2, x.1, none⟩)
  next := ks.length
  ngroups := 0
  runs := []
  latest := fun _ _ _ => none
  anims := fun _ => none
  inline := fun e => P.init (ks.getD e 0)
  saved := fun _ => none
  user := []
  log := []

/-- The operations: a flush, an animation frame, user code that starts or cancels an animation of its own
    on the element of an item, and user code that sets the inline styles of the element of an item. -/
inductive Op (F : Type) where
  | flush (ks : List Nat) (env late : Env)
  | frame (T : F)
  | user (key : Nat) (on : Bool)
  | style (key : Nat) (inl : Inline)

/-- The element of the item with a key. -/
def elOf (S : St F) (k : Nat) : Option Nat := (S.items.find? (fun i => i.key == k)).map (·.el)

/-- One operation. -/
def step (S : St F) : Op F → St F
  | .flush ks env late => flush P H S ks env late
  | .frame T => frame S T
  | .user k on => match elOf S k with
    | some el => { S with user := if on then el :: S.user else S.user.filter (· != el) }
    | none => S
  | .style k inl => match elOf S k with
    | some el => { S with inline := fun e => if e = el then inl else S.inline e }
    | none => S

/-- The operations that can happen: the keys of a collection are distinct (each.key.duplicate), and the
    clock does not go back. -/
def Valid (S : St F) : Op F → Prop
  | .flush ks _ _ => ks.Nodup
  | .frame T => S.now ≤ T
  | _ => True

/-- The states of the client: after `mount` and any operations. -/
inductive Reach : St F → Prop
  | mount (ks : List Nat) (env : Env) (h : ks.Nodup) : Reach (mount P ks env)
  | step (S : St F) (o : Op F) (h : Reach S) (v : Valid S o) : Reach (step P H S o)

/-- The configurations of the animation functions have a delay and a duration that are not negative, as
    Web Animations requires of a duration. -/
def Prog.Timed : Prop := ∀ f a b p, 0 ≤ (P.anim f a b p).delay ∧ 0 ≤ (P.anim f a b p).duration

end Pkg13Transitions10
end SvelteRender
