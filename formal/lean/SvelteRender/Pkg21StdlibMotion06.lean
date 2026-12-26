/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06 (sec-transition-directive-use,
  sec-animate-directive-use): the functions of `svelte/transition` and `flip` used by directives.

  The machine of this file is the one of sec-runtransition, sec-transitionin, sec-transitionout,
  sec-animateeachupdate and sec-applyanimation for a page whose configurations are not a table given in
  advance, as in MotionUnits.lean, but the objects that the library functions return:

  - a directive names a function of `svelte/transition` or the function `send` or `receive` of a call of
    `crossfade`; it is called through `transition` (Pkg21StdlibMotion03) and `callT` (Pkg21StdlibMotion05),
    the evaluators of the source of the reference; `animate:flip` through `flip`;
  - a deferred configuration is called by a task of the microtask queue, with `callDeferred`, on the two maps
    of its call of `crossfade`;
  - the host is a function of the state: `Ctx.page` gives the computed styles and rectangles of the page as
    it is at each moment, so the moment of every read matters;
  - `css` is the closure of the returned object; the keyframes are the parsed texts that it returns.

  Progress values are Numbers (binary64, as in the source); the clock is a rational number. The page is a
  list of blocks at the top level of the component, each a list of items of one element; an `#if` block is
  such a list with at most one item.
-/
import SvelteRender.Pkg21StdlibMotion05Flip

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl toDbl)
open Pkg21StdlibMotion03 (Val World Js Config Arg toNum toStr toBool callVal cssText transition isWs)
open Pkg21StdlibMotion05 (Obj Factory Closure Res Page callT callDeferred flip)

/-! ### ParseTransitionCss -/

/-- A keyframe: the declarations in order; a later one with the same name replaces an earlier one.
    (sec-parsetransitioncss) -/
abbrev Kf := List (String × String)

/-- The value of a property in a keyframe. (sec-parsetransitioncss, step 2.d) -/
def Kf.get (k : Kf) (p : String) : Option String := (k.reverse.find? fun d => d.1 = p).map (·.2)

/-- The parts of a text between the characters `;`. (sec-parsetransitioncss, step 2) -/
def parts : List Char → List (List Char)
  | [] => [[]]
  | c :: r => if c = ';' then [] :: parts r else
    match parts r with
    | p :: ps => (c :: p) :: ps
    | [] => [[c]]

/-- A text without leading and trailing white space. (sec-parsetransitioncss, steps 2.b and 2.c) -/
def trim (l : List Char) : List Char := ((l.dropWhile isWs).reverse.dropWhile isWs).reverse

/-- The declarations of the parts: it stops at a part without `:` or without a name.
    (sec-parsetransitioncss, step 2) -/
def declsOf : List (List Char) → Kf
  | [] => []
  | p :: r =>
    let name := p.takeWhile (· != ':')
    match p.dropWhile (· != ':') with
    | [] => []
    | _ :: v => if name = [] then [] else (String.ofList (trim name), String.ofList (trim v)) :: declsOf r

/-- ParseTransitionCss. (sec-parsetransitioncss) -/
def parseCss (s : String) : Kf := declsOf (parts s.toList)

/-! ### The template -/

/-- The functions of `svelte/transition` that return a configuration. (sec-svelte-transition) -/
inductive LibFn where
  | fade | blur | fly | slide | scale | draw
deriving DecidableEq, Repr

/-- The name with which the module exports the function. (lib.transition.exports) -/
def LibFn.name : LibFn → String
  | .fade => "fade"
  | .blur => "blur"
  | .fly => "fly"
  | .slide => "slide"
  | .scale => "scale"
  | .draw => "draw"

/-- The function that a transition directive names: one of the module, or `send` (`receive` false) or
    `receive` of the call `pair` of `crossfade`. (sec-transition-directive-use) -/
inductive TFn where
  | lib (f : LibFn)
  | cross (pair : Nat) (receive : Bool)
deriving DecidableEq, Repr

/-- A transition directive (sec-transition-directive-static-semantics): `in:`, `out:` or `transition:`, the
    function, and the parameters object for the key of the item, by its identity; a directive without a value
    has an object without properties (transition.fn.params-default). -/
structure Dir where
  isIn : Bool
  isOut : Bool
  fn : TFn
  par : Nat → Nat

/-- A block of the page: a keyed `#each` (or an `#if`, with at most one item) whose body is one element with
    these transition directives and, for `anim`, `animate:flip` with this parameters object.
    (sec-each-block, sec-animate-directive-use) -/
structure BlockT where
  dirs : List Dir
  anim : Option (Nat → Nat)

/-! ### Configurations and runs -/

/-- A configuration: the object that a function of the library returned, or a value that the user's
    `fallback` returned. (sec-transition-configuration) -/
inductive Cf where
  | lib (c : Config)
  | val (v : Val)

/-- What a transition function returned (sec-gettransitionconfiguration): a configuration, or a deferred
    configuration of the call `pair` of `crossfade` (sec-transition-deferred). -/
inductive Got where
  | now (c : Cf)
  | later (pair : Nat) (c : Closure)

/-- The timing of a run that StartRun has started. (sec-startrun, steps 3, 4 and 7) -/
structure Tm where
  t1 : Dbl
  target : Dbl
  start : Rat
  dur : Dbl

/-- The phase of a run (sec-transition-run-record): a task that will call its deferred configuration or
    begin its delay is queued; its delay ends at `due`; it plays; it has finished. -/
inductive Phase where
  | task
  | delay (due : Rat)
  | play (tm : Tm)
  | fin

/-- Why a run was aborted (sec-abortrun): it is an intro or an animation that has finished
    (sec-transitionin step 6.b, sec-applyanimation step 7); the run `r` of the same directive replaces it; it is the
    animation of an item that is updated again (sec-applyanimation, step 2); its content was selected again and the
    directive has no intro (sec-transitionin); its element was destroyed (transition.stop); its deferred
    configuration threw. -/
inductive Why where
  | finished
  | replaced (r : Nat)
  | moved
  | resumed
  | destroyed
  | threw
deriving DecidableEq, Repr

/-- What a run belongs to: the directive `j` of the item with the key in the block, or the animation of the
    item, with its rectangle before the update. (sec-transition-manager, sec-animate-directive-runtime) -/
inductive Src where
  | dir (blk key j : Nat)
  | anim (blk key : Nat) (from_ : String → Dbl)

/-- A transition run (sec-transition-run-record): element, owner, direction ([[Target]] is 1 for `intro`),
    what the transition function returned and whether it was called for this run (`called` is false if the manager
    had kept the configuration of an earlier request), the configuration once it is known, [[Counterpart]], the time of
    the request, the phase, the keyframes, whether [[OnFinish]] is active, and [[Aborted]] with the reason. -/
structure Run where
  node : Nat
  src : Src
  intro : Bool
  got : Got
  called : Bool
  cf : Option Cf
  cp : Option Nat
  req : Rat
  phase : Phase
  frames : List Kf
  active : Bool
  aborted : Option Why

/-! ### The state -/

/-- A transition manager (sec-transition-manager): [[Config]], [[IntroRun]] and [[OutroRun]]. -/
structure Man where
  got : Option Got
  introRun : Option Nat
  outroRun : Option Nat

/-- An item: its key, its element, its managers, the run of its animation, and, while it is being removed, its
    outro group and the directives whose outros have not finished. (sec-eachitemkey, sec-outros) -/
structure Item where
  key : Nat
  node : Nat
  mans : Nat → Man
  anim : Option Nat
  out : Option (Nat × List Nat)

/-- A block: the shown items in the order of the collection, the items that are being removed, and the
    children of the parent element that belong to the block, in document order. (sec-createeachblock) -/
structure Blk where
  shown : List Item
  leaving : List Item
  dom : List Nat

/-- A task of the microtask queue: the call of a deferred configuration (sec-runtransition, step 2.b), the
    beginning of a delay (step 6.a), and ApplyAnimation for the items that existed before an update, with their
    rectangles before it (sec-animateeachupdate, step 7). -/
inductive Task where
  | deferred (r : Nat)
  | begin (r : Nat)
  | apply (blk : Nat) (moving : List (Nat × Nat × (String → Dbl)))

/-- The state of the client: the clock, the identities given so far to elements and outro groups, the
    blocks, the runs in the order of their requests, the maps of the calls of `crossfade`, and the
    microtask queue. (sec-reactivity-agent-state) -/
structure St where
  now : Rat
  next : Nat
  groups : Nat
  blocks : Nat → Blk
  runs : List Run
  maps : Nat → Pkg21StdlibMotion05.St
  tasks : List Task

/-- The fixed part: ECMAScript and the functions of the user, the objects of the user, the calls of
    `crossfade`, the blocks; the page, as a function of the state; the number of keyframes less 1 for a
    duration (sec-transitionkeyframes, implementation-defined) and the interpolation of Web Animations between two
    keyframes; and whether an outro of an `out:` directive uses the configuration of an aborted one
    (implementation-defined, sec-transition-config-reuse). -/
structure Ctx where
  J : Js
  H : Nat → Obj
  pairs : Nat → Factory
  n : Nat
  blocks : Nat → BlockT
  page : St → Page
  kf : Dbl → Nat
  mix : Kf → Kf → Rat → Kf
  reuse : Bool

variable (C : Ctx)

/-- The transition directives of a block. (sec-transition-directive) -/
def Ctx.dirs (b : Nat) : List Dir := (C.blocks b).dirs

/-- The function reads a parameters object with Get. (sec-transition-common) -/
def Ctx.arg (p : Nat) : Arg := .obj (C.H p).get

/-- The answers of the page now. (sec-stdlib-motion-conventions) -/
def Ctx.world (S : St) : World := (C.page S).world

namespace Blk

/-- The items of a block, shown or being removed. -/
def items (B : Blk) : List Item := B.shown ++ B.leaving

/-- The shown item with a key. (sec-createeachblock) -/
def find (B : Blk) (k : Nat) : Option Item := B.shown.find? fun i => i.key = k

/-- The item with a key that is being removed. (sec-createeachblock) -/
def findOut (B : Blk) (k : Nat) : Option Item := B.leaving.find? fun i => i.key = k

/-- Changes the item with a key, if it has the given element. -/
def onItem (B : Blk) (k node : Nat) (f : Item → Item) : Blk :=
  let g := fun i => if i.key = k ∧ i.node = node then f i else i
  { B with shown := B.shown.map g, leaving := B.leaving.map g }

end Blk

/-- Changes the manager `j` of an item. (sec-transition-manager) -/
def Item.onMan (i : Item) (j : Nat) (f : Man → Man) : Item :=
  { i with mans := fun j' => if j' = j then f (i.mans j) else i.mans j' }

/-- Changes an item of a block. -/
def St.onItem (S : St) (b k node : Nat) (f : Item → Item) : St :=
  { S with blocks := fun b' => if b' = b then (S.blocks b).onItem k node f else S.blocks b' }

/-- The children of every block, in document order. (sec-each-block) -/
def St.doc (S : St) : Nat → List Nat := fun b => (S.blocks b).dom

/-- Changes a run. (sec-transition-run-record) -/
def St.onRun (S : St) (r : Nat) (f : Run → Run) : St := { S with runs := S.runs.modify r f }

/-! ### Reading a configuration (sec-transition-configuration) -/

/-- Get on the configuration object. (sec-transition-configuration) -/
def Cf.prop (H : Nat → Obj) : Cf → String → Val
  | .lib c, k => match c.get k with | some (.val v) => v | _ => .undef
  | .val (.obj i), k => (H i).get k
  | .val _, _ => .undef

/-- `delay` and `duration`, 0 if `undefined`. (transition.config.defaults) -/
def Cf.num (cf : Cf) (k : String) : Dbl :=
  match cf.prop C.H k with
  | .undef => .zero false
  | v => toNum C.J v

/-- `easing`, the identity if `undefined`. (transition.config.defaults) -/
def Cf.ease (cf : Cf) (p : Dbl) : Dbl :=
  match cf.prop C.H "easing" with
  | .undef => p
  | v => toNum C.J (callVal C.J v [.num p])

/-- Whether the configuration has a `css` function. (sec-transition-configuration) -/
def Cf.hasCss (H : Nat → Obj) : Cf → Bool
  | .lib c => match c.get "css" with | some (.clos ..) => true | _ => false
  | .val (.obj i) => toBool ((H i).get "css")
  | .val _ => false

/-- The text that a call `css(t, u)` returns in the world `W`. (sec-transition-configuration) -/
def Cf.css (J : Js) (H : Nat → Obj) (W : World) : Cf → Dbl → Dbl → String
  | .lib c, t, u => (cssText J W c [.num t, .num u]).getD ""
  | .val (.obj i), t, u => toStr J (callVal J ((H i).get "css") [.num t, .num u])
  | .val _, _, _ => ""

/-- Step 5 of RunTransition: neither `duration` nor `delay` is truthy. (transition.run.zero) -/
def Cf.immediate (cf : Cf) : Bool := !toBool (cf.prop C.H "duration") && !toBool (cf.prop C.H "delay")

/-! ### Progress and keyframes (sec-startrun, sec-transitionkeyframes) -/

/-- The Number 1. -/
def one : Dbl := .num 1
/-- [[Target]]: 1 for an intro or an animation, 0 for an outro. (sec-transition-run-record) -/
def tgt (intro : Bool) : Dbl := if intro then one else .zero false
/-- A fraction of the duration of a run, as the Number that a division gives. (sec-startrun, step 8) -/
def frac (x : Rat) : Dbl := toDbl false x

/-- The progress of a run for the fraction `p` of its duration: `t1` + Δ × easing(`p`). (sec-startrun, step 8;
    sec-transitionkeyframes, step 3.a) -/
def progAt (cf : Cf) (tm : Tm) (p : Dbl) : Dbl := tm.t1.add ((tm.target.sub tm.t1).mul (cf.ease C p))

/-- The fraction of the duration of a run that has elapsed at a clock time; the current time of an animation does
    not pass its end. (sec-startrun, step 8) -/
def Tm.elapsed (tm : Tm) (T : Rat) : Rat :=
  let x := (T - tm.start) / tm.dur.val
  if x < 1 then x else 1

/-- The progress of a run that plays, at a clock time. (sec-startrun, step 8) -/
def progress (cf : Cf) (tm : Tm) (T : Rat) : Dbl := progAt C cf tm (frac (tm.elapsed T))

/-- RunProgress. (sec-runprogress) -/
def runProgress (S : St) (r : Nat) : Dbl :=
  match S.runs[r]? with
  | none => .zero false
  | some x => match x.phase, x.cf with
    | .play tm, some cf => progress C cf tm S.now
    | .fin, _ => tgt x.intro
    | _, _ => one.sub (tgt x.intro)

/-- One keyframe: the parsed text of `css(t, 1 - t)`. (sec-transitionkeyframes, step 3.b) -/
def frameAt (W : World) (cf : Cf) (t : Dbl) : Kf := parseCss (cf.css C.J C.H W t (one.sub t))

/-- TransitionKeyframes for a run that starts now, with `n` = `kf` + 1. (sec-transitionkeyframes) -/
def keyframes (W : World) (cf : Cf) (tm : Tm) : List Kf :=
  let n := C.kf tm.dur + 1
  if cf.hasCss C.H then (List.range (n + 1)).map fun (k : Nat) => frameAt C W cf (progAt C cf tm (frac ((k : Rat) / (n : Rat)))) else []

/-- The keyframe of `css(0, 1)`: at the beginning of the delay of an intro (sec-runtransition, step 6.a.ii.2) and
    for an outro of duration 0 (sec-startrun, step 5.a). -/
def firstFrame (W : World) (cf : Cf) : List Kf := if cf.hasCss C.H then [frameAt C W cf (.zero false)] else []

/-- The keyframe effect at the fraction `x` of the duration, for equally spaced keyframes: a keyframe itself at
    its offset, and between two of them their interpolation. (transition.run.css) -/
def sample (fs : List Kf) (x : Rat) : Kf :=
  let q := x * ((fs.length - 1 : Nat) : Rat)
  let k := q.floor.toNat
  if q = (k : Rat) then fs.getD k [] else C.mix (fs.getD k []) (fs.getD (k + 1) []) (q - k)

/-- The styles that a run applies to its element now: none once it is aborted, those of `css(0, 1)` while an
    intro waits, the keyframe effect while it plays, and the last keyframe after its end.
    (transition.run.css, transition.run.fill, transition.run.intro-initial-state) -/
def runStyle (S : St) (x : Run) : Kf :=
  match x.aborted with
  | some _ => []
  | none => match x.phase with
    | .task => []
    | .delay _ => x.frames.headD []
    | .play tm => sample C x.frames (tm.elapsed S.now)
    | .fin => x.frames.getLastD []

/-- The value that the runs apply to a property of an element: that of the run requested last.
    (transition.run.css) -/
def styleOf (S : St) (node : Nat) (p : String) : Option String :=
  (S.runs.reverse.filter fun x => x.node = node).findSome? fun x => (runStyle C S x).get p

/-! ### Runs (sec-transition-run) -/

/-- AbortRun. (sec-abortrun) -/
def Run.abort (w : Why) (x : Run) : Run :=
  match x.aborted with
  | some _ => x
  | none => { x with aborted := some w }

/-- AbortRun of a run, if there is one. (sec-abortrun) -/
def abortOpt (S : St) (w : Why) : Option Nat → St
  | some r => S.onRun r (Run.abort w)
  | none => S

/-- FinishRun (sec-finishrun): an intro and an animation are aborted, which removes their styles
    (sec-transitionin step 6.b, sec-applyanimation step 7), and the manager forgets the configuration of the
    intro; an outro that finishes is one that its item waits for no more (sec-pausetransitions). -/
def finishRun (S : St) (r : Nat) : St :=
  match S.runs[r]? with
  | none => S
  | some x =>
    let S := S.onRun r fun x => { x with phase := .fin }
    if !x.active then S else
    match x.src with
    | .anim .. => S.onRun r (Run.abort .finished)
    | .dir b k j =>
      if x.intro then
        (S.onRun r (Run.abort .finished)).onItem b k x.node fun i => i.onMan j fun m => { m with got := none, introRun := none }
      else S.onItem b k x.node fun i => { i with out := i.out.map fun o => (o.1, o.2.filter (· != j)) }

/-- The progress at which a run starts: that of its counterpart, or the opposite end. (sec-startrun, step 2) -/
def startAt (S : St) (x : Run) : Dbl :=
  match x.cp with
  | some c => runProgress C S c
  | none => one.sub (tgt x.intro)

/-- StartRun. (sec-startrun) -/
def startRun (S : St) (r : Nat) : St :=
  match S.runs[r]? with
  | none => S
  | some x =>
    match x.cf with
    | none => S
    | some cf =>
      let t1 := startAt C S x
      let S := abortOpt S (.replaced r) x.cp
      let tm : Tm := ⟨t1, tgt x.intro, S.now, (cf.num C "duration").mul ((tgt x.intro).sub t1).abs⟩
      if tm.dur.val ≤ 0 then
        let fs := if x.intro then [] else firstFrame C (C.world S) cf
        finishRun (S.onRun r fun x => { x with frames := fs }) r
      else
        let fs := keyframes C (C.world S) cf tm
        S.onRun r fun x => { x with phase := .play tm, frames := fs }

/-- DeactivateRun of the counterpart, if there is one. (sec-deactivaterun) -/
def deactivate (S : St) : Option Nat → St
  | some c => S.onRun c fun x => { x with active := false }
  | none => S

/-- Steps 3 to 6 of RunTransition for a run whose configuration is known. (sec-runtransition) -/
def launch (S : St) (r : Nat) (cf : Cf) (cp : Option Nat) : St :=
  let S := deactivate S cp
  if cf.immediate C then startRun C S r else { S with tasks := S.tasks ++ [.begin r] }

/-- RunTransition. (sec-runtransition) -/
def runTransition (S : St) (node : Nat) (src : Src) (intro : Bool) (g : Got) (called : Bool) (cp : Option Nat) : St :=
  let r := S.runs.length
  let x : Run := { node, src, intro, got := g, called, cf := none, cp, req := S.now, phase := .task, frames := [], active := true, aborted := none }
  match g with
  | .now cf => launch C { S with runs := S.runs ++ [{ x with cf := some cf }] } r cf cp
  | .later _ _ => { S with runs := S.runs ++ [x], tasks := S.tasks ++ [.deferred r] }

/-! ### Requests: TransitionIn and TransitionOut -/

/-- The call of a transition function (sec-gettransitionconfiguration, step 2) for the element `node` of the
    item with the key `k`, with the page as it is now. -/
def callDir (S : St) (node : Nat) (d : Dir) (k : Nat) : St × Got :=
  match d.fn with
  | .lib f =>
    (S, match transition C.J (C.world S) f.name node (C.arg (d.par k)) with
      | some c => .now (.lib c)
      | none => .now (.val .undef))
  | .cross i rcv =>
    let x := callT C.J (C.world S) C.H (C.pairs i) rcv node (d.par k) (S.maps i)
    ({ S with maps := fun i' => if i' = i then x.1 else S.maps i' }, match x.2.2 with
      | some (.deferred c) => .later i c
      | _ => .now (.val .undef))

/-- A request (sec-maybescheduleintro, sec-pausetransitions, sec-resumetransitions): TransitionIn (`intro`)
    or TransitionOut for the directive `j` of the item with the key in the block. -/
structure Req where
  blk : Nat
  key : Nat
  j : Nat
  intro : Bool
deriving DecidableEq, Repr

/-- TransitionIn (sec-transitionin) or TransitionOut (sec-transitionout). -/
def request (S : St) (q : Req) : St :=
  let B := S.blocks q.blk
  match (if q.intro then B.find q.key else B.findOut q.key), (C.dirs q.blk)[q.j]? with
  | some it, some d =>
    let m := it.mans q.j
    if q.intro && !d.isIn then abortOpt S .resumed m.outroRun
    else
      let r := S.runs.length
      let S := if q.intro && !d.isOut then abortOpt S (.replaced r) m.introRun else S
      let g := match m.got with
        | some g => (S, g)
        | none => callDir C S it.node d q.key
      let S := g.1.onItem q.blk q.key it.node fun i => i.onMan q.j fun m =>
        if q.intro then { m with got := some g.2, introRun := some r } else { m with got := some g.2, outroRun := some r }
      runTransition C S it.node (.dir q.blk q.key q.j) q.intro g.2 m.got.isNone (if q.intro then m.outroRun else m.introRun)
  | _, _ => S

/-! ### Updating the blocks -/

/-- Inserts a node after another one. (sec-createeachblock) -/
def insertAfter (p n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: r => if x = p then x :: n :: r else x :: insertAfter p n r

/-- Moves or inserts the nodes of the items, in the order of the collection, each after the one before it;
    `prev` is the last one placed. The nodes of items that are being removed keep their relative order; where
    they are among the others is implementation-defined. (sec-createeachblock) -/
def arrange : Option Nat → List Nat → List Nat → List Nat
  | _, [], dom => dom
  | prev, n :: r, dom =>
    let rest := dom.filter (· != n)
    arrange (some n) r (match prev with | none => n :: rest | some p => insertAfter p n rest)

/-- A new manager. (sec-createtransitionmanager) -/
def Man.new : Man := ⟨none, none, none⟩

/-- A new item. (sec-createeachitem) -/
def Item.new (k node : Nat) : Item := ⟨k, node, fun _ => Man.new, none, none⟩

/-- An item that is selected again: it leaves its outro group (transition.outro.each-group-resume). The
    configuration of an aborted outro of an `out:` directive is kept if the implementation reuses it
    (sec-transition-config-reuse). -/
def Item.back (dirs : List Dir) (reuse : Bool) (i : Item) : Item :=
  { i with out := none, mans := fun j => match dirs[j]? with
      | some d => if !reuse && !d.isIn then { i.mans j with got := none } else i.mans j
      | none => i.mans j }

/-- An item that an update removes: it waits, in the outro group `g`, for the outros of its directives; a
    directive without outro forgets its configuration (sec-transitionout, step 1). -/
def Item.leave (dirs : List Dir) (g : Nat) (i : Item) : Item :=
  { i with
    out := some (g, (List.range dirs.length).filter fun j => match dirs[j]? with | some d => d.isOut | none => false)
    mans := fun j => match dirs[j]? with
      | some d => if d.isOut then i.mans j else { i.mans j with got := none }
      | none => i.mans j }

/-- The item for a key of the new collection: the shown one, the one that is being removed, or a new one
    (sec-createeachblock); new items get new elements. -/
def itemFor (S : St) (b : Nat) (ks : List Nat) (k : Nat) : Item :=
  let B := S.blocks b
  match B.find k with
  | some i => i
  | none => match B.findOut k with
    | some i => i.back (C.dirs b) C.reuse
    | none => Item.new k (S.next + ks.idxOf k)

/-- The update of the DOM of a block for the keys `ks` (sec-createeachblock, sec-animateeachupdate steps 2
    to 7): the rectangles of the items that stay are read before the DOM changes, and ApplyAnimation is queued
    for them; an item that was being removed is not among them. -/
def updDom (b : Nat) (ks : List Nat) (S : St) : St :=
  let B := S.blocks b
  let shown := ks.map (itemFor C S b ks)
  let leaving := B.leaving.filter (fun i => !ks.contains i.key) ++
    (B.shown.filter fun i => !ks.contains i.key).map (Item.leave (C.dirs b) S.groups)
  let B' : Blk := ⟨shown, leaving, arrange none (shown.map (·.node)) B.dom⟩
  let W := C.world S
  let moving := (ks.filterMap B.find).map fun i => (i.key, i.node, W.rect i.node)
  { S with
    blocks := fun b' => if b' = b then B' else S.blocks b'
    next := S.next + ks.length
    groups := S.groups + 1
    tasks := match (C.blocks b).anim with
      | some _ => S.tasks ++ [.apply b moving]
      | none => S.tasks }

/-- The requests for the directives of one item. -/
def reqsFor (b k : Nat) (intro : Bool) (p : Dir → Bool) : List Req :=
  ((List.range (C.dirs b).length).filter fun j => match (C.dirs b)[j]? with | some d => p d | none => false).map
    fun j => ⟨b, k, j, intro⟩

/-- The requests that the update of a block performs (sec-createeachblock): TransitionIn for the items that are
    selected again (sec-resumetransitions), then TransitionOut for those that it removes (sec-pausetransitions). -/
def updReqs (S : St) (b : Nat) (ks : List Nat) : List Req :=
  let B := S.blocks b
  (ks.filter fun k => (B.find k).isNone && (B.findOut k).isSome).flatMap (fun k => reqsFor C b k true fun _ => true) ++
  (B.shown.filter fun i => !ks.contains i.key).flatMap fun i => reqsFor C b i.key false (·.isOut)

/-- The intros of the new items of a block, which are effects that run after the update of all blocks.
    (sec-maybescheduleintro, step 3) -/
def newReqs (S : St) (b : Nat) (ks : List Nat) : List Req :=
  (ks.filter fun k => (S.blocks b).find k |>.isNone).filter (fun k => ((S.blocks b).findOut k).isNone)
    |>.flatMap fun k => reqsFor C b k true (·.isIn)

/-- The update of a block. (sec-createeachblock) -/
def updBlock (want : Nat → List Nat) (S : St) (b : Nat) : St :=
  (updReqs C S b (want b)).foldl (request C) (updDom C b (want b) S)

/-! ### Destroying removed items (sec-outros) -/

/-- Whether an item that is being removed is destroyed: all outros of the items of its outro group have
    finished. (transition.outro.each-group) -/
def Blk.gone (B : Blk) (i : Item) : Bool :=
  match i.out with
  | some (g, []) => B.leaving.all fun v => match v.out with
    | some (g', l) => g' != g || l.isEmpty
    | none => true
  | _ => false

/-- The elements of the items that are destroyed. (sec-destroyeffect) -/
def dead (S : St) : List Nat := (List.range C.n).flatMap fun b => ((S.blocks b).leaving.filter (S.blocks b).gone).map (·.node)

/-- Destroys the items whose outros have finished: their elements leave the document and their runs are
    aborted. (sec-destroyeffect, sec-stoptransitions) -/
def sweep (S : St) : St :=
  let ns := dead C S
  { S with
    blocks := fun b => { S.blocks b with
      leaving := (S.blocks b).leaving.filter fun i => !ns.contains i.node
      dom := (S.blocks b).dom.filter fun n => !ns.contains n }
    runs := S.runs.map fun x => if ns.contains x.node then x.abort .destroyed else x }

/-! ### The microtask queue (sec-flush) -/

/-- The page that `flip` sees: rectangle 1 is the one before the update, rectangle 0 the one of now.
    (sec-applyanimation, step 6) -/
def flipPage (P : Page) (node : Nat) (from_ : String → Dbl) : Page :=
  { P with world := { P.world with rect := fun i => if i = 1 then from_ else P.world.rect node } }

/-- Whether the rectangles have the same left, right, top and bottom. (sec-applyanimation, step 3) -/
def sameRect (a b : String → Dbl) : Bool :=
  (a "left").seq (b "left") && (a "right").seq (b "right") && (a "top").seq (b "top") && (a "bottom").seq (b "bottom")

/-- The state in which ApplyAnimation measures the item and calls the function: the running animation of the item has
    been aborted. (sec-applyanimation, step 1) -/
def measured (b : Nat) (S : St) (m : Nat × Nat × (String → Dbl)) : St :=
  match (S.blocks b).find m.1 with
  | none => S
  | some it => abortOpt S .moved it.anim

/-- ApplyAnimation for an item of a block with `animate:flip`. (sec-applyanimation) -/
def applyAnimation (b : Nat) (par : Nat → Nat) (S : St) (m : Nat × Nat × (String → Dbl)) : St :=
  match (S.blocks b).find m.1 with
  | none => S
  | some it =>
    let S := abortOpt S .moved it.anim
    if sameRect m.2.2 ((C.world S).rect m.2.1) then S
    else
      let r := S.runs.length
      match flip C.J (flipPage (C.page S) m.2.1 m.2.2) m.2.1 1 0 (C.arg (par m.1)) with
      | none => S
      | some c =>
        runTransition C (S.onItem b m.1 m.2.1 fun i => { i with anim := some r }) m.2.1 (.anim b m.1 m.2.2) true (.now (.lib c)) true none

/-- The configuration in the result of a deferred configuration. (sec-runtransition, step 2.b.iii) -/
def cfOf : Option Res → Option Cf
  | some (.config c) => some (.lib c)
  | some (.value v) => some (.val v)
  | _ => none

/-- Runs a task: a run that has been aborted does nothing. (sec-runtransition, steps 2.b and 6.a) -/
def doTask (S : St) : Task → St
  | .deferred r =>
    match S.runs[r]? with
    | none => S
    | some x =>
      if x.aborted.isSome then S else
      match x.got with
      | .now _ => S
      | .later i c =>
        let y := callDeferred C.J (C.world S) C.H (C.pairs i) c (S.maps i)
        let S := { S with maps := fun i' => if i' = i then y.1 else S.maps i' }
        match cfOf y.2.2 with
        | some cf => launch C (S.onRun r fun x => { x with cf := some cf }) r cf x.cp
        | none => S.onRun r (Run.abort .threw)
  | .begin r =>
    match S.runs[r]? with
    | none => S
    | some x =>
      if x.aborted.isSome then S else
      match x.cf with
      | none => S
      | some cf =>
        let fs := if x.intro && x.cp.isNone then firstFrame C (C.world S) cf else []
        S.onRun r fun x => { x with phase := .delay (x.req + (cf.num C "delay").val), frames := fs }
  | .apply b moving =>
    match (C.blocks b).anim with
    | some par => moving.foldl (applyAnimation C b par) S
    | none => S

/-- Runs the tasks that are in the queue now. (sec-flush) -/
def drain1 (S : St) : St := S.tasks.foldl (doTask C) { S with tasks := [] }

/-- Drains the queue: only the beginnings of delays are queued by tasks, and they queue nothing. (sec-flush) -/
def drain (S : St) : St := drain1 C (drain1 C S)

/-! ### The clock and the steps of the client -/

/-- The time at which a run is due: the end of its delay or of its animation. (sec-runtransition, step 6.a.iii;
    sec-startrun, step 10) -/
def Run.due (x : Run) : Option Rat :=
  match x.aborted, x.phase with
  | none, .delay d => some d
  | none, .play tm => some (tm.start + tm.dur.val)
  | _, _ => none

/-- Inserts a run before the first one that is due at the same time or later. -/
def insertDue (a : Nat × Rat) : List (Nat × Rat) → List (Nat × Rat)
  | [] => [a]
  | b :: l => if a.2 ≤ b.2 then a :: b :: l else b :: insertDue a l

/-- The runs that are due at or before `T`, in the order of the times at which they are due.
    (sec-runtransition) -/
def dueRuns (S : St) (T : Rat) : List Nat :=
  let l := (List.range S.runs.length).filterMap fun r => match S.runs[r]? with
    | some x => match x.due with
      | some d => if d ≤ T then some (r, d) else none
      | none => none
    | none => none
  (l.foldr insertDue []).map (·.1)

/-- StartRun at the end of a delay, FinishRun at the end of an animation. (sec-runtransition, sec-startrun) -/
def stepDue (S : St) (r : Nat) : St :=
  match S.runs[r]? with
  | none => S
  | some x =>
    if x.aborted.isSome then S else
    match x.phase with
    | .delay _ => startRun C S r
    | .play _ => finishRun S r
    | _ => S

/-- An animation frame at the clock time `T`. (sec-transition-run) -/
def frame (S : St) (T : Rat) : St :=
  (dueRuns S T).foldl (fun S r => sweep C (stepDue C S r)) { S with now := T }

/-- A flush up to its microtasks: the update of the blocks, the intros of the new items, and the destruction of
    the items that wait for no outro. (sec-flush) -/
def update (S : St) (want : Nat → List Nat) : St :=
  let S1 := (List.range C.n).foldl (updBlock C want) S
  sweep C (((List.range C.n).flatMap fun b => newReqs C S b (want b)).foldl (request C) S1)

/-- A flush after which the block `b` has the items with the keys `want b` (sec-flush): the update, the
    microtasks, the destruction of the items that these finished, and the runs without delay. -/
def flush (S : St) (want : Nat → List Nat) : St :=
  let S := sweep C (drain C (update C S want))
  frame C S S.now

/-- The state after `mount` without intros. (sec-term-mount) -/
def mount (want : Nat → List Nat) : St :=
  let S0 : St := ⟨0, 0, 0, fun _ => ⟨[], [], []⟩, [], fun _ => .empty, []⟩
  { (List.range C.n).foldl (fun S b => updDom C b (want b) S) S0 with tasks := [] }

/-- The states of the client: after `mount`, and after any flushes and animation frames, whose clock times do
    not decrease. The keys of a collection are different (each.key.duplicate). -/
inductive Reach : St → Prop where
  | mount (want : Nat → List Nat) (h : ∀ b, (want b).Nodup) : Reach (mount C want)
  | flush {S : St} (h : Reach S) (want : Nat → List Nat) (hw : ∀ b, (want b).Nodup) : Reach (flush C S want)
  | frame {S : St} (h : Reach S) (T : Rat) (hT : S.now ≤ T) : Reach (frame C S T)

end Pkg21StdlibMotion06
end SvelteRender
