/-
  Annex D.6 (SvelteRender), package 13-transitions-10: examples. They show that the hypotheses of the
  theorems of `Pkg13Transitions10Reqs.lean` and `Pkg13Transitions10Play.lean` can be met, on a small component and a small layout.
-/
import SvelteRender.Pkg13Transitions10Play

namespace SvelteRender.Pkg13Transitions10.Examples

open Motion (Config Rect startTiming)

/-- An animation of 64 milliseconds with a `css` and a `tick` function, and an outro of 128 milliseconds. -/
def prog : Prog Rat where
  dirs := [⟨false, true, ⟨0, 128, fun t => t, false, false⟩⟩]
  fn := fun e => e.1
  par := some (fun e k => 10 * e.2 + k)
  anim := fun _ _ _ _ => ⟨0, 64, fun t => t, true, true⟩
  init := fun k => if k = 3 then ⟨"absolute", "", "", ""⟩ else ⟨"", "", "", if k = 2 then "scale(2)" else ""⟩

/-- Rows of height 10; a removed item is below them, and at the left top when it is taken out of the flow; a
    running animation moves its element. -/
def host : Host Rat where
  rect := fun D e =>
    let shift : Rat := if D.effects.any (fun x => x.el == e && x.dir.isNone) then 100 else 0
    if (D.inline e).position = "absolute" then ⟨0, 0, 100, 10⟩
    else ⟨shift, 10 * ((D.shown ++ D.leaving).idxOf e : Nat), 100, 10⟩
  computed := fun D e =>
    ⟨if (D.inline e).position = "" then "static" else (D.inline e).position, "100px", "10px"⟩
  num := fun x => toString x.num

/-- The configurations have a delay and a duration that are not negative. -/
example : prog.Timed := fun _ _ _ _ => by change (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 64; decide

/-- The state after `mount` with the items 1, 2 and 3. -/
def s0 : St Rat := mount prog [1, 2, 3] (0, 0)
/-- The items 1 and 2 change places. -/
def s1 : St Rat := step prog host s0 (.flush [2, 1, 3] (1, 5) (1, 6))
/-- In the middle of the animations. -/
def s2 : St Rat := step prog host s1 (.frame 32)
/-- The items 2 and 3 are removed; the item 1 is animated again. -/
def s3 : St Rat := step prog host s2 (.flush [1] (0, 0) (0, 0))

example : Reach prog host s2 :=
  .step _ _ (.step _ _ (.mount [1, 2, 3] (0, 0) (by decide)) (by change [2, 1, 3].Nodup; decide))
    (by change s1.now ≤ 32; decide +kernel)

/-- animate.run, animate.params: the two items that move are animated, with the state after the effects; the
    third is not. -/
example : (newCalls s0 s1).map (fun c => (c.el, c.fn, c.par, c.fromR.top, c.toR.top)) =
    [(1, 1, some 62, 10, 0), (0, 1, some 61, 0, 10)] := by decide +kernel

/-- animate.play: in the middle of the animation the last `tick` had 1/2, and the styles apply. -/
example : (s2.runs.map (fun x => (x.el, x.dir, x.aborted, x.styled, x.progress s2.now))) =
    [(1, none, false, true, 1/2), (0, none, false, true, 1/2)] ∧
    ((s2.log.filterMap (fun e => match e.2 with | .tick r _ t => some (e.1, r, t) | _ => none)) =
      [(0, 0, 0), (0, 1, 0), (32, 0, 1/2), (32, 1, 1/2)]) := by decide +kernel

/-- animate.play: after the duration the run is over, without styles, and the last `tick` had 1. -/
example : ((step prog host s2 (.frame 64)).runs.map (fun x => (x.aborted, x.styled, x.done))) =
    [(true, false, true), (true, false, true)] ∧
    (((step prog host s2 (.frame 64)).log.drop s2.log.length).filterMap
      (fun e => match e.2 with | .tick r _ t => some (e.1, r, t) | _ => none)) = [(64, 0, 1), (64, 1, 1)] := by
  decide +kernel

/-- animate.abort: the running animation of item 1 moves it by 100; its `to` rectangle is measured without
    it, and its run is aborted. -/
example : (newCalls s2 s3).map (fun c => (c.el, c.fromR.left, c.toR.left, c.fromR.top, c.toR.top)) =
    [(0, 100, 0, 10, 0)] ∧ (s3.runs[1]?.map (fun x => (x.el, x.aborted))) = some (0, true) := by
  decide +kernel

/-- The hypotheses of `animate_fix`: when item 2 is removed after its animation has finished, it has no
    animation and is not positioned; its rectangle changes. -/
example : let s := step prog host s1 (.frame 64)
    getAnims (movedState prog s [1, 3] (0, 0)) 1 = false ∧
    (host.computed (dom (movedState prog s [1, 3] (0, 0))) 1).position = "static" ∧
    (step prog host s (.flush [1, 3] (0, 0) (0, 0))).inline 1 =
      ⟨"absolute", "100px", "10px", "scale(2) translate(0px, 20px)"⟩ := by decide +kernel

/-- The hypothesis on the animations is needed: item 2 is not fixed while its animation runs. -/
example : getAnims (movedState prog s2 [1] (0, 0)) 1 = true ∧ s3.inline 1 = ⟨"", "", "", "scale(2)"⟩ := by
  decide +kernel

/-- The hypotheses of `animate_fix_positioned`: item 3 is positioned. -/
example : (host.computed (dom (movedState prog s0 [1, 2] (0, 0))) 2).position = "absolute" ∧
    (step prog host s0 (.flush [1, 2] (0, 0) (0, 0))).inline 2 = s0.inline 2 := by decide +kernel

/-- The hypotheses of `animate_unfix`: item 2 is removed and fixed, an animation frame and another update
    follow, it is still there, and it is selected again and gets its styles back, without an animation
    (`animate_resumed`), although its rectangle changes. -/
example : let s := step prog host s1 (.frame 64)
    let t := step prog host s (.flush [1, 3] (0, 0) (0, 0))
    let u := step prog host (step prog host t (.frame 96)) (.flush [3, 1] (0, 0) (0, 0))
    (∃ j ∈ u.items, j.el = 1 ∧ j.out ≠ none) ∧ (u.inline 1).position = "absolute" ∧
    (step prog host u (.flush [1, 2] (0, 0) (0, 0))).inline 1 = ⟨"", "", "", "scale(2)"⟩ ∧
    ∀ c ∈ (newCalls u (step prog host u (.flush [1, 2] (0, 0) (0, 0)))).map (·.el), c ≠ 1 := by
  decide +kernel

/-- The hypotheses of `animate_unfix_unchanged`: item 3 is positioned, so its removal does not fix it; its styles are set while
    it is being removed, and it keeps them when it is selected again. -/
example : let t := step prog host s0 (.flush [1, 2] (0, 0) (0, 0))
    let u := step prog host t (.style 3 ⟨"absolute", "9px", "", ""⟩)
    (host.computed (dom (movedState prog s0 [1, 2] (0, 0))) 2).position = "absolute" ∧ (∃ j ∈ u.items, j.el = 2 ∧ j.out ≠ none) ∧
    (step prog host u (.flush [1, 2, 3] (0, 0) (0, 0))).inline 2 = ⟨"absolute", "9px", "", ""⟩ := by decide +kernel

example (S : St Rat) : Meanwhile prog host 2 S (step prog host (step prog host S (.frame S.now))
    (.flush [3, 1] (0, 0) (0, 0))) :=
  .step _ _ _ (.step _ _ _ (.refl S) (by change S.now ≤ S.now; exact Rat.le_refl) trivial)
    (by change [3, 1].Nodup; decide) (by change 2 ∉ [3, 1]; decide)

/-- The outro of item 2 dispatches events, of the run of a directive (animate.no-events). -/
example : ((s3.log.filterMap (fun e => match e.2 with | .event r el n => some (r, el, n) | _ => none)).map
    (fun e => (e.2, (s3.runs[e.1]?.map (·.dir))))) =
    [((1, "outrostart"), some (some 0)), ((2, "outrostart"), some (some 0))] := by decide +kernel

/-- Two animations without a duration: with the state 0 without a delay, with the state 1 with a delay of 32
    milliseconds. -/
def zero : Prog Rat := { prog with
  dirs := []
  anim := fun f _ _ _ => ⟨if f = 1 then 32 else 0, 0, fun t => t, true, true⟩ }

/-- `animate_play_zero`: the flush calls `tick` with 1, and the runs are over. -/
example : let s := step zero host (mount zero [1, 2] (0, 0)) (.flush [2, 1] (0, 0) (0, 0))
    s.log.filterMap (fun e => match e.2 with | .tick r _ t => some (e.1, r, t) | _ => none) = [(0, 0, 1), (0, 1, 1)] ∧
    s.runs.map (fun x => (x.done, x.aborted, x.styled)) = [(true, true, false), (true, true, false)] := by
  decide +kernel

/-- `animate_play_delay_only`, `animate_styles`: during the delay the styles for the progress 0 apply; at the
    first frame after it the run is over. -/
example : let s := step zero host (mount zero [1, 2] (0, 0)) (.flush [2, 1] (1, 0) (1, 0))
    let t := step zero host s (.frame 16)
    let u := step zero host t (.frame 40)
    (dom t).effects.map (fun e => (e.el, e.css, e.t)) = [(1, true, 0), (0, true, 0)] ∧
    (dom u).effects.length = 0 ∧
    u.log.filterMap (fun e => match e.2 with | .tick r _ t => some (e.1, r, t) | _ => none) =
      [(0, 0, 0), (0, 1, 0), (40, 0, 1), (40, 1, 1)] := by
  decide +kernel

/-- `animate_aborted`: the run 1, which the flush to `s3` aborted, gets no further call of `tick`. -/
example : (((step prog host s3 (.frame 48)).log.drop s3.log.length).filterMap
    (fun e => match e.2 with | .tick r _ _ => some r | _ => none)).contains 1 = false := by decide +kernel

end SvelteRender.Pkg13Transitions10.Examples
