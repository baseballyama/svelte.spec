/-
  Annex D.6 (SvelteRender), area render-motion: the `animate:` directive (sec-animate-directive:
  which items AnimateEachUpdate animates, the translation of fixed items) and the functions of
  `svelte/animate` (`flip`, sec-animate-flip) and `svelte/transition` (sec-svelte-transition:
  `fade`, `fly`, `scale`, `blur`, `slide`, `draw`, `crossfade`), with their FLIP and
  natural-state properties.

  The values that these functions read from the host (rectangles, computed styles, client
  sizes, the effective zoom) are parameters. Numbers are elements of an ordered field `F`; the
  declarations that `css` returns are modelled as the numbers they contain, not as text.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion.
-/
import SvelteRender.MotionRun

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Motion

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## AnimateEachUpdate (sec-animateeachupdate, sec-applyanimation) -/

/-- A rectangle as getBoundingClientRect() gives it (the fields that the algorithms read,
    sec-applyanimation, sec-animate-flip, sec-crossfadeconfiguration). -/
structure Rect (F : Type) where
  left : F
  top : F
  width : F
  height : F

/-- The right of a rectangle (sec-applyanimation step 3). -/
def Rect.right (r : Rect F) : F := r.left + r.width
/-- The bottom of a rectangle (sec-applyanimation step 3). -/
def Rect.bottom (r : Rect F) : F := r.top + r.height

/-- Step 3 of ApplyAnimation (sec-applyanimation): the rectangles have the same left, right,
    top and bottom. -/
def Rect.same (a b : Rect F) : Bool :=
  a.left == b.left && a.right == b.right && a.top == b.top && a.bottom == b.bottom

/-- An item of an animated each block in one update (sec-animate-directive-runtime): whether it
    existed before the update with its content in the document, whether this update removes it,
    whether its removal had started and this update selects it again, and its rectangles before
    (`from`) and after (`to`) the update. -/
structure AItem (F : Type) where
  existed : Bool
  removed : Bool
  resumed : Bool
  fromR : Rect F
  toR : Rect F

/-- Whether AnimateEachUpdate calls the animation function for the item: it is in `moving`
    (step 2: it existed, its content is in the document, and it is among the new items), it was
    not unfixed in step 3 (its removal had not started), and ApplyAnimation finds a changed
    rectangle (step 3 of sec-applyanimation). -/
def animates (i : AItem F) : Bool :=
  i.existed && !i.removed && !i.resumed && !(i.fromR.same i.toR)

/-- animate.run, by unfolding `animates`: an item that existed and stays, whose removal had not
    started, and whose rectangle changed, is animated. `animates` restates steps 2 and 3 of
    AnimateEachUpdate for one item; the each block itself is not modelled
    (sec-annex-d-render-motion-not-proved). -/
theorem animate_run (i : AItem F) (he : i.existed = true) (hr : i.removed = false)
    (hs : i.resumed = false) (hc : i.fromR.same i.toR = false) : animates i = true := by
  simp [animates, he, hr, hs, hc]

/-- animate.run.unchanged, by unfolding `animates`: an item whose rectangle did not change, an
    added item and a removed item are not animated. -/
theorem animate_unchanged (i : AItem F) (h : i.fromR.same i.toR = true ∨ i.existed = false ∨
    i.removed = true) : animates i = false := by
  rcases h with h | h | h <;> simp [animates, h]

/-- animate.run.resumed, by unfolding `animates`: an item whose removal had started and that the
    update selects again is not animated, even when its rectangle changed. -/
theorem animate_resumed (i : AItem F) (h : i.resumed = true) : animates i = false := by
  simp [animates, h]

/-- animate.fix, as arithmetic only: the translation that fixing appends to a removed item,
    (from.left − to.left, from.top − to.top) for its rectangle `to` after its position becomes
    `absolute`, puts the item back where it was (a + (b − a) = b; the layout of the host is not
    modelled). -/
theorem fix_restores (fromR toR : Rect F) :
    toR.left + (fromR.left - toR.left) = fromR.left ∧ toR.top + (fromR.top - toR.top) = fromR.top := by
  constructor <;> grind

/-- animate.play, as `startTiming` with `t1` = 0: an animation is an intro run that does not
    replace another run, so it starts at progress 0 and lasts its whole duration
    (sec-applyanimation step 7, sec-startrun). -/
theorem animation_full (c : Config F) (s : F) : (startTiming c 1 0 s).dur = c.duration ∧
    (startTiming c 1 0 s).t1 = 0 := by
  simp only [startTiming]
  rw [fabs_of_nonneg _ (by grind)]
  constructor <;> grind

/-! ## flip (sec-animate-flip) -/

/-- The inputs of `flip` that come from the host: the rectangles, the transform origin in pixels
    (`ox`, `oy`), the client size of the element (`cw`, `ch`) and its effective zoom (`zoom`,
    sec-effectivezoom). -/
structure FlipIn (F : Type) where
  fromR : Rect F
  toR : Rect F
  ox : F
  oy : F
  cw : F
  ch : F
  zoom : F

/-- Steps 3 to 10 of `flip` (sec-animate-flip): the translation (dx, dy) and the scale
    (dsx, dsy) at u = 1. -/
def flipDx (f : FlipIn F) : F :=
  let ox := f.ox / f.cw
  let sx := f.cw / f.toR.width / f.zoom
  let fx := f.fromR.left + f.fromR.width * ox
  let tx := f.toR.left + f.toR.width * ox
  (fx - tx) * sx

/-- The vertical translation of `flip` at u = 1 (sec-animate-flip steps 3 to 9). -/
def flipDy (f : FlipIn F) : F :=
  let oy := f.oy / f.ch
  let sy := f.ch / f.toR.height / f.zoom
  let fy := f.fromR.top + f.fromR.height * oy
  let ty := f.toR.top + f.toR.height * oy
  (fy - ty) * sy

/-- The horizontal scale of `flip` at u = 1 (sec-animate-flip step 10). -/
def flipDsx (f : FlipIn F) : F := f.fromR.width / f.toR.width
/-- The vertical scale of `flip` at u = 1 (sec-animate-flip step 10). -/
def flipDsy (f : FlipIn F) : F := f.fromR.height / f.toR.height

/-- The horizontal part of the `transform` that the `css` of `flip` returns at progress `t`
    (sec-animate-flip step 12): translate(u·dx) scale(t + u·dsx). -/
def flipTx (f : FlipIn F) (t : F) : F × F := ((1 - t) * flipDx f, t + (1 - t) * flipDsx f)

/-- Where the transformed element puts a point `p` of its own box (in CSS pixels, from its left
    edge), horizontally, when its layout box is `toR` and one CSS pixel of the element is `k`
    pixels of the rectangles: the translation and the scale apply around the transform origin
    `ox`. This is the host's geometry, an oracle of this model: CSS Transforms Module Level 1
    (external standard, the transformation matrix of "translate(tx) scale(s)" with the
    transform origin), as sec-animate-flip and sec-crossfadeconfiguration use it; it is not a
    clause of this specification. -/
def placeX (toR : Rect F) (k ox : F) (tr : F × F) (p : F) : F :=
  toR.left + k * (ox + tr.1 + tr.2 * (p - ox))

/-- **FLIP: at the start of the animation the element is where it was**
    (lib.animate.flip.translate, lib.animate.flip.scale, sec-animate-flip): with an effective zoom
    of 1, at progress 0 the `transform` of `flip` maps the left and right edges of the element,
    laid out in its new box, to the left and right edges of its old box, whatever the transform
    origin, under the hypothesis `hk` that one CSS pixel of the element is
    `k` = to.width / clientWidth pixels of the rectangles. For an element without transformed
    ancestors that means to.width = clientWidth (k = 1): no borders and no scroll bar; otherwise
    `k` is the scale that the ancestors apply. `flip` uses clientWidth for that ratio, so the
    theorem does not cover elements whose clientWidth differs from their layout width for other
    reasons. -/
theorem flip_first (f : FlipIn F) (k : F) (hcw : f.cw ≠ 0) (htw : f.toR.width ≠ 0)
    (hz : f.zoom = 1) (hk : k = f.toR.width / f.cw) :
    placeX f.toR k f.ox (flipTx f 0) 0 = f.fromR.left ∧
      placeX f.toR k f.ox (flipTx f 0) f.cw = f.fromR.left + f.fromR.width := by
  subst hk
  have h1 : f.cw * f.cw⁻¹ = 1 := Field.mul_inv_cancel hcw
  have h2 : f.toR.width * f.toR.width⁻¹ = 1 := Field.mul_inv_cancel htw
  simp only [placeX, flipTx, flipDx, flipDsx, hz, Field.div_eq_mul_inv]
  constructor
  · generalize f.cw⁻¹ = ic at h1 ⊢
    generalize f.toR.width⁻¹ = iw at h2 ⊢
    grind
  · generalize f.cw⁻¹ = ic at h1 ⊢
    generalize f.toR.width⁻¹ = iw at h2 ⊢
    grind

/-- **FLIP: at the end of the animation the element is in its new box**
    (lib.animate.flip.css, animate.play): at progress 1 the transform is the identity. -/
theorem flip_last (f : FlipIn F) : flipTx f 1 = (0, 1) := by
  simp only [flipTx, Prod.mk.injEq]; constructor <;> grind

/-- **lib.animate.flip.duration**: the default duration of `flip` is `Math.sqrt(d) * 120` for the
    length `d` of the translation, given by the host's square root. -/
def flipDuration (sqrt : F → F) (f : FlipIn F) : F :=
  sqrt (sqrt (flipDx f * flipDx f + flipDy f * flipDy f)) * 120

/-- Without movement (the same rectangles) the translation is zero, so `flip` moves nothing. -/
theorem flip_same (f : FlipIn F) (h : f.fromR = f.toR) : flipDx f = 0 ∧ flipDy f = 0 := by
  simp only [flipDx, flipDy, h]; constructor <;> grind

/-! ## svelte/transition (sec-svelte-transition) -/

/-- The numbers of the declarations of `fade` (sec-transition-fade) at progress `t`: opacity
    `t * o`. -/
def fadeCss (o t : F) : F := t * o

/-- The numbers of `fly` (sec-transition-fly): the translation ((1 − t)·x, (1 − t)·y) and the
    opacity `o − od·u` with `od = o·(1 − opacity)`. -/
def flyCss (o x y opacity t : F) : F × F × F :=
  ((1 - t) * x, (1 - t) * y, o - o * (1 - opacity) * (1 - t))

/-- The numbers of `scale` (sec-transition-scale): the scale `1 − sd·u` with `sd = 1 − start`, and
    the opacity as for `fly`. -/
def scaleCss (o start opacity t : F) : F × F :=
  (1 - (1 - start) * (1 - t), o - o * (1 - opacity) * (1 - t))

/-- The numbers of `blur` (sec-transition-blur): the opacity as for `fly` and the blur radius
    `u·amount`. -/
def blurCss (o amount opacity t : F) : F × F :=
  (o - o * (1 - opacity) * (1 - t), (1 - t) * amount)

/-- The numbers of `slide` (sec-transition-slide) for one dimension `v` (a dimension of the
    primary axis, its paddings, margins or borders) and the opacity `min(t·20, 1)·o`. -/
def slideCss (o v t : F) : F × F :=
  (t * v, (if t * 20 < 1 then t * 20 else 1) * o)

/-- The numbers of `draw` (sec-transition-draw): `stroke-dasharray` and `stroke-dashoffset`. -/
def drawCss (len t : F) : F × F := (len, (1 - t) * len)

/-- **The functions of svelte/transition leave the element in its natural state at progress 1**
    (sec-transitions-terms: 1 is the natural state of the target; lib.transition.fade.css,
    lib.transition.fly.css, lib.transition.scale.css, lib.transition.blur.css,
    lib.transition.slide.css, lib.transition.draw.css): the computed opacity `o`, no translation,
    scale 1, no blur, the computed dimension `v`, and a dash offset of 0. -/
theorem transitions_natural (o x y opacity start amount v len : F) :
    fadeCss o 1 = o ∧ flyCss o x y opacity 1 = (0, 0, o) ∧ scaleCss o start opacity 1 = (1, o) ∧
      blurCss o amount opacity 1 = (o, 0) ∧ slideCss o v 1 = (v, o) ∧ drawCss len 1 = (len, 0) := by
  have h20 : ¬ (1 : F) * 20 < 1 := by grind
  simp only [fadeCss, flyCss, scaleCss, blurCss, slideCss, drawCss, h20, ite_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Prod.mk.injEq]) <;> grind

/-- **At progress 0 they are in the state where an intro begins and an outro ends**
    (sec-transitions-terms): transparent for `fade` and `slide`; for `fly`, `scale` and `blur`,
    the opacity `o·opacity` and the full translation, the scale `start` and the blur `amount`;
    for `slide` the dimension 0, and for `draw` a dash offset of the whole length. -/
theorem transitions_start (o x y opacity start amount v len : F) :
    fadeCss o 0 = 0 ∧ flyCss o x y opacity 0 = (x, y, o * opacity) ∧
      scaleCss o start opacity 0 = (start, o * opacity) ∧
      blurCss o amount opacity 0 = (o * opacity, amount) ∧ slideCss o v 0 = (0, 0) ∧
      drawCss len 0 = (len, len) := by
  have h20 : (0 : F) * 20 < 1 := by grind
  simp only [fadeCss, flyCss, scaleCss, blurCss, slideCss, drawCss, h20, ite_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Prod.mk.injEq]) <;> grind

/-- **The opacity of `fade` is monotone in the progress** (lib.transition.fade.css): an intro
    makes the element more opaque as the progress grows, for a non-negative computed opacity. -/
theorem fade_monotone (o t t' : F) (ho : 0 ≤ o) (h : t ≤ t') : fadeCss o t ≤ fadeCss o t' := by
  simp only [fadeCss]
  have := OrderedRing.mul_le_mul_of_nonneg_right h ho
  exact this

/-! ## crossfade (sec-transition-crossfade) -/

/-- The two maps that `send` and `receive` share (sec-transition-crossfade): `toSend` and
    `toReceive`, from keys to nodes (keys compared with a decidable equality, standing for
    SameValueZero). -/
structure XState (K N : Type) where
  toSend : K → Option N
  toReceive : K → Option N

variable {K N : Type} [DecidableEq K]

/-- A map with the entry for `k` set (Map.prototype.set and delete in sec-makecrossfadetransition). -/
def setK (m : K → Option N) (k : K) (v : Option N) : K → Option N :=
  fun k' => if k' = k then v else m k'

/-- The function of MakeCrossfadeTransition step 1 (sec-makecrossfadetransition) for `send`
    (`intro` false) or `receive` (`intro` true): records the node under the key. -/
def xRecord (s : XState K N) (intro : Bool) (k : K) (n : N) : XState K N :=
  if intro then { s with toReceive := setK s.toReceive k (some n) }
  else { s with toSend := setK s.toSend k (some n) }

/-- What a deferred configuration of crossfade returns (sec-makecrossfadetransition step 1.c):
    the configuration made from a counterpart node (CrossfadeConfiguration from `fromNode`,
    sec-crossfadeconfiguration), or the fallback. -/
inductive XResult (N : Type) where
  | counterpart (fromNode : N)
  | fallback

/-- The deferred configuration of step 1.c (sec-makecrossfadetransition) for a node recorded by
    `send` (`intro` false) or `receive` (`intro` true) under key `k`. -/
def xDeferred (s : XState K N) (intro : Bool) (k : K) : XState K N × XResult N :=
  let counterparts := if intro then s.toSend else s.toReceive
  match counterparts k with
  | some other =>
    let s := if intro then { s with toSend := setK s.toSend k none }
      else { s with toReceive := setK s.toReceive k none }
    (s, .counterpart other)
  | none =>
    let s := if intro then { s with toReceive := setK s.toReceive k none }
      else { s with toSend := setK s.toSend k none }
    (s, .fallback)

/-- **Crossfade pairs the nodes that leave and enter with the same key in one flush**
    (lib.transition.crossfade.counterpart, lib.transition.crossfade.directive): when `send` records
    node `a` and `receive` records node `b` under key `k` before the deferred configurations run,
    then whichever deferred configuration runs first, each node gets the configuration from the
    other one, and neither map keeps the key. -/
theorem crossfade_pairs (s : XState K N) (k : K) (a b : N) (sendFirst : Bool) :
    let s1 := xRecord (xRecord s false k a) true k b
    if sendFirst then
      let (s2, ra) := xDeferred s1 false k
      let (s3, rb) := xDeferred s2 true k
      ra = .counterpart b ∧ rb = .counterpart a ∧ s3.toSend k = none ∧ s3.toReceive k = none
    else
      let (s2, rb) := xDeferred s1 true k
      let (s3, ra) := xDeferred s2 false k
      ra = .counterpart b ∧ rb = .counterpart a ∧ s3.toSend k = none ∧ s3.toReceive k = none := by
  cases sendFirst <;> simp [xRecord, xDeferred, setK]

/-- **Without a counterpart, crossfade falls back** (lib.transition.crossfade.fallback): a node
    recorded by `send` under a key that `receive` has not recorded gets the fallback, and its own
    entry is removed. -/
theorem crossfade_fallback (s : XState K N) (k : K) (a : N) (h : s.toReceive k = none) :
    let (s2, r) := xDeferred (xRecord s false k a) false k
    r = .fallback ∧ s2.toSend k = none := by
  simp [xRecord, xDeferred, setK, h]

/-- The `css` of CrossfadeConfiguration (sec-crossfadeconfiguration step 8.c), horizontally:
    translate(u·dx) scale(t + (1 − t)·dw) with the transform origin at the top left. -/
def xfadeTx (fromR toR : Rect F) (t : F) : F × F :=
  ((1 - t) * (fromR.left - toR.left), t + (1 - t) * (fromR.width / toR.width))

/-- **Crossfade starts the node at the box of its counterpart** (lib.transition.crossfade.css):
    at progress 0 the transform, with the origin at the top left, puts the left and right edges
    of the node, laid out in its own box, at those of the counterpart's box; at progress 1 it is
    the identity. CrossfadeConfiguration uses the rectangles' width, not clientWidth, so the
    geometry is `placeX` with one CSS pixel equal to one pixel of the rectangles (k = 1: no
    transformed ancestor and an effective zoom of 1), unlike `flip_first`, whose `k` is
    to.width / clientWidth. -/
theorem crossfade_first_last (fromR toR : Rect F) (hw : toR.width ≠ 0) :
    placeX toR 1 0 (xfadeTx fromR toR 0) 0 = fromR.left ∧
      placeX toR 1 0 (xfadeTx fromR toR 0) toR.width = fromR.left + fromR.width ∧
      xfadeTx fromR toR 1 = (0, 1) := by
  simp only [placeX, xfadeTx]
  refine ⟨?_, ?_, ?_⟩
  · grind
  · grind
  · simp only [Prod.mk.injEq]; constructor <;> grind

end Motion
end SvelteRender
