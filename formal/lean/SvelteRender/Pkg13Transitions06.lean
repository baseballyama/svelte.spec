/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: the styles that transition runs apply
  (sec-transition-run).

  The runs, their log and the clock are those of the machine `St` of `Pkg13Transitions05.lean`. A call of `css` in its
  log has two arguments; here it also has a result: `Host.css c t u` is the text that the `css` function of the
  configuration `c` returns. The file defines

  * `parseTransitionCss`: ParseTransitionCss (sec-parsetransitioncss);
  * `transitionKeyframes`: TransitionKeyframes (sec-transitionkeyframes);
  * `keyframeValue`: the value that a keyframe effect gives to a property at a point of its duration (Web Animations,
    the effect value of a keyframe effect), with the interpolation of two values (`Host.mix`) as an oracle;
  * `runValue`: the value that a run of a state gives to a property: the keyframes are the results of the calls of
    `css` that the log of the run has, and the run gives none once it has been aborted (sec-abortrun step 3);
  * `elValue`: the value that the runs of an element give together: the animation created last wins
    (Web Animations, the effect stack).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions05Reqs
import SvelteRender.Pkg21StdlibMotion03

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Timing natF)
open SvelteRender.MotionU (UState URun)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg21StdlibMotion03 (isWs)

/-! ## ParseTransitionCss (sec-parsetransitioncss) -/

/-- A keyframe: a mapping from the names of CSS properties to values (sec-parsetransitioncss). -/
abbrev Keyframe := List (String × String)

/-- Sets a property of a keyframe (sec-parsetransitioncss step 2.d). -/
def setProp (kf : Keyframe) (name value : String) : Keyframe :=
  if kf.any (fun d => d.1 == name) then kf.map (fun d => if d.1 == name then (name, value) else d)
  else kf ++ [(name, value)]

/-- Removes leading and trailing white space (ECMA-262, TrimString). -/
def trim (cs : List Char) : List Char := ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse

/-- The text up to the first character `c`, and the text after it when there is one. -/
def cut (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | x :: xs => if x = c then ([], some xs) else let r := cut c xs; (x :: r.1, r.2)

/-- The parts of a text split at a character (ECMA-262, String.prototype.split). -/
def splitAt (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs => if x = c then [] :: splitAt c xs else match splitAt c xs with
    | p :: ps => (x :: p) :: ps
    | [] => [[x]]

/-- Step 2 of ParseTransitionCss for the parts of the text, from the keyframe `kf`. -/
def parseParts : Keyframe → List (List Char) → Keyframe
  | kf, [] => kf
  | kf, p :: ps => match cut ':' p with
    | ([], _) => kf
    | (_, none) => kf
    | (n, some v) => parseParts (setProp kf (String.ofList (trim n)) (String.ofList (trim v))) ps

/-- **ParseTransitionCss** (sec-parsetransitioncss, transition.run.css-parse). -/
def parseTransitionCss (text : String) : Keyframe := parseParts [] (splitAt ';' text.toList)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## Keyframes -/

/-- What is left to JavaScript and to Web Animations.
    * `css c t u`: the text that the `css` function of the configuration of index `c` returns;
    * `mix p a b q`: the value of the property `p` at the fraction `q` between the values `a` and `b` of two
      neighbouring keyframes ([CSS interpolation](https://drafts.csswg.org/css-values-4/#combining-values)); `none` is the value that the property has without the animation. Only the values
      at the two ends are fixed. -/
structure Host (F : Type) [Field F] where
  css : Nat → F → F → String
  mix : String → Option String → Option String → F → Option String
  mix_zero : ∀ p a b, mix p a b 0 = a
  mix_one : ∀ p a b, mix p a b 1 = b

/-- **TransitionKeyframes** (sec-transitionkeyframes): the keyframes for the fractions k / n, k = 0, ..., n. -/
def transitionKeyframes (css : F → F → String) (easing : F → F) (t1 delta : F) (n : Nat) : List Keyframe :=
  (List.range (n + 1)).map (fun k =>
    let t := t1 + delta * easing (natF k / natF n)
    parseTransitionCss (css t (1 - t)))

variable (H : Host F)

/-- The keyframes that have the property `p`, with their positions in the list; `i` is the position of the
    first one (Web Animations, property-specific keyframes). -/
def points (p : String) : Nat → List Keyframe → List (Nat × String)
  | _, [] => []
  | i, kf :: kfs => match kf.lookup p with
    | some v => (i, v) :: points p (i + 1) kfs
    | none => points p (i + 1) kfs

/-- The value at the position `y` when the last keyframe seen is at the position `i` with the value `a`: the
    interval that contains `y` is interpolated (Web Animations, the effect value of a keyframe effect). -/
def between (p : String) (y : F) : Nat → Option String → List (Nat × Option String) → Option String
  | _, a, [] => a
  | i, a, (j, b) :: rest =>
    if y < natF j then H.mix p a b ((y - natF i) / (natF j - natF i)) else between p y j b rest

/-- **The value that the keyframes `kfs` give to the property `p` at the fraction `q` of the duration** (Web
    Animations, the effect value of a keyframe effect). The keyframes are equally spaced, so that with n + 1 of them keyframe `k` is at the fraction k / n; positions
    are counted in steps of 1 / n. A property that the first or the last keyframe lacks has there the value that it has
    without the animation. `none`: the keyframes do not set the property. -/
def keyframeValue (p : String) (kfs : List Keyframe) (q : F) : Option String :=
  let n := kfs.length - 1
  match points p 0 kfs with
  | [] => none
  | (i, v) :: rest =>
    let tail := rest.map (fun d => (d.1, some d.2)) ++
      (if (((i, v) :: rest).getLast?.map (·.1)) = some n then [] else [(n, none)])
    if i = 0 then between H p (q * natF n) 0 (some v) tail
    else between H p (q * natF n) 0 none ((i, some v) :: tail)

/-! ## The styles of a run and of an element (sec-startrun, sec-abortrun) -/

/-- The keyframe that a call of `css` gives, for the calls that `k` selects. -/
def cssOf (k : CssKind → Bool) (c : Nat) (e : Ent F) : Option Keyframe :=
  match e.act with
  | .css k' t u => if k k' then some (parseTransitionCss (H.css c t u)) else none
  | _ => none

/-- The styles during the delay (sec-runtransition step 6.a.ii.2). -/
def CssKind.isInit : CssKind → Bool
  | .init => true
  | _ => false

/-- The keyframes that StartRun gives to the animation of a run (sec-startrun steps 5.a and 6). -/
def started (S : St F) (r c : Nat) : List Keyframe := (S.sub r).filterMap (cssOf H (fun k => !CssKind.isInit k) c)

/-- **The value that run `r` gives to the property `p`** in the state `S`: during the delay the styles that were
    applied when it began; while the run plays the keyframe effect at the elapsed time; after it has finished its last keyframe (`fill: "forwards"`, sec-startrun step 7); nothing
    once it has been aborted, which cancels its animation (sec-abortrun step 3). -/
def runValue (S : St F) (r : Nat) (p : String) : Option String :=
  match S.u.run? r with
  | none => none
  | some x =>
    if x.aborted then none else
    match x.phase with
    | .wait _ => ((S.sub r).filterMap (cssOf H CssKind.isInit x.cfg)).getLast?.bind (·.lookup p)
    | .play tm => keyframeValue H p (started H S r x.cfg) ((S.u.now - tm.start) / tm.dur)
    | .fin => (started H S r x.cfg).getLast?.bind (·.lookup p)

/-- Whether an entry of the log is a call of `css`. -/
def isCss (e : Ent F) : Bool :=
  match e.act with
  | .css _ _ _ => true
  | _ => false

/-- **The value that the property `p` of the element `el` has** in the state `S`, when it has the value `own` without
    transitions: the runs of the element are applied in the order in which their animations were created, that is, in which `css` was
    called for them, so that the last one that sets the property wins (Web Animations, the effect stack). -/
def elValue (S : St F) (own : Option String) (el : Nat) (p : String) : Option String :=
  (S.log.filter (fun e => isCss e && (S.u.run? e.run).any (fun x => x.el == el))).foldl
    (fun acc e => (runValue H S e.run p).or acc) own

end SvelteRender.Pkg13Transitions06
