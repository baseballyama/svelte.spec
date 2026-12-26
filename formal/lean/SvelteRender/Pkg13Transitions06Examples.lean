/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: the hypotheses of the theorems of `Pkg13Transitions06Reqs.lean`,
  `Pkg13Transitions06Replace.lean` and
  `Pkg13Transitions06Css.lean` can be satisfied, and the styles of some states of the example of
  `Pkg13Transitions05Examples.lean` (`{#if v0}<p transition:v1>{/if}` with delay 20 and duration 100, two keyframe
  intervals), computed by the kernel.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Replace
import SvelteRender.Pkg13Transitions06Command
import SvelteRender.Pkg13Transitions05Examples

namespace SvelteRender.Pkg13Transitions06

open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (itsL)

/-! ## ParseTransitionCss -/

/-- ` width :  8px ` -/
def dw : Decl := ⟨[' '], ['w', 'i', 'd', 't', 'h'], [' '], [' ', ' '], ['8', 'p', 'x'], [' ']⟩

/-- `parse_decls` and `parse_lookup` (transition.run.css-parse): a declaration, and an empty one with text after it. -/
example : dw.Ok ∧ Rest [';', ' ', ';', 'a', ':', 'b'] := by
  refine ⟨⟨by simp [White, dw]; decide, by simp [White, dw]; decide, by simp [White, dw]; decide, by simp [White, dw]; decide, by simp [dw],
    by simp [Trimmed, dw]; decide, by simp [Trimmed, dw]; decide, by simp [dw], by simp [dw]⟩,
    .inr ⟨[' '], [';', 'a', ':', 'b'], rfl, by simp, .inr ⟨['a', ':', 'b'], rfl⟩⟩⟩

example : parseTransitionCss " width :  8px ; color:red;width: 9px; ;opacity: 0" = [("width", "9px"), ("color", "red")] := by decide +kernel

/-! ## Runs -/

/-- `css: (t, u) => "width: " + 100 * t + "px; opacity: " + u`. -/
def exH : Host Rat := host [[.str "width: ", .t 100, .str "px; opacity: ", .u 1]]

/-- A later frame in which the intro has finished. -/
def f3 : St Rat := frame exC s2 200
/-- The intro plays almost to its end. -/
def g3 : St Rat := frame exC s2 110
/-- A flush removes the element: the outro waits until 130. -/
def g4 : St Rat := flush1 exC g3 [(0, [])]
/-- The intro has finished; the outro still waits. -/
def g5 : St Rat := frame exC g4 125
/-- In `s5` the outro plays. A flush selects the element again: an intro waits, with the outro as its counterpart. -/
def h6 : St Rat := flush1 exC s5 [(0, [1])]

theorem rf3 : Reach exC f3 := r2.frame _ (by decide +kernel)
theorem rg3 : Reach exC g3 := r2.frame _ (by decide +kernel)
theorem rg4 : Reach exC g4 := rg3.flush1 rfl _
theorem rg5 : Reach exC g5 := rg4.frame _ (by decide +kernel)
theorem rh6 : Reach exC h6 := r5.flush1 rfl _

/-- The configuration has a `css` and the identity easing. -/
example : (exC.cfg 0).css = true ∧ (exC.cfg 0).easing = fun t => t := ⟨rfl, rfl⟩

/-- `run_css` and `run_css_identity` (transition.run.css): the intro plays in `s3`; half of its duration has elapsed. -/
example : ∃ x tm, s3.u.run? 0 = some x ∧ x.phase = .play tm ∧ x.aborted = false ∧ x.cfg = 0 := by
  obtain ⟨x, hx, -, -, h1, h3, -, h2⟩ := of_look (S := s3) (r := 0) (a := true) (b := true) (c := false) (d := 0) (e := none) (f := 1) (by decide +kernel)
  cases hp : x.phase with
  | play tm => exact ⟨x, tm, hx, hp, h1, h3⟩
  | _ => rw [hp] at h2; cases h2

/-- The styles at a keyframe, and between two keyframes. -/
example : runValue exH s3 0 "width" = some "50px" ∧ runValue exH s3 0 "opacity" = some "1/2" ∧
    runValue exH g3 0 "width" = some "90px" ∧ elValue exH g3 none 0 "width" = some "90px" := by decide +kernel

/-- `css_upfront` and `css_no_later` (transition.run.css-upfront): the intro has started in `s2`, `s4` is later, and the
    log has calls of `css` at the request, at 0, and at the start, at 20. -/
example : (∃ e ∈ s2.sub 0, e.act.isBegin = true) ∧ Later exC s2 s4 ∧
    (s4.sub 0).filterMap (fun e => if isCss e then some e.time else none) = [0, 20, 20, 20] := by
  refine ⟨by simpa using (show (s2.sub 0).any (fun e => e.act.isBegin) = true by decide +kernel), ?_, by decide +kernel⟩
  have := (Later.refl (C := exC) (S := s2)).frame 70 (by decide +kernel) |>.flush [(0, [])]
  rwa [show flush exC (frame exC s2 70) [(0, [])] = s4 from flush_eq rfl _ _] at this

/-- `run_fill` (transition.run.fill): in `g5` the intro has finished and is not aborted, since the outro that deactivated
    it waits; its last keyframe stays. -/
example : (∃ x, g5.u.run? 0 = some x ∧ x.phase = .fin ∧ x.aborted = false ∧ x.cfg = 0) ∧ runValue exH g5 0 "width" = some "100px" := by
  refine ⟨?_, by decide +kernel⟩
  obtain ⟨x, hx, -, -, h1, h3, -, h2⟩ := of_look (S := g5) (r := 0) (a := true) (b := false) (c := false) (d := 0) (e := none) (f := 2) (by decide +kernel)
  cases hp : x.phase with
  | fin => exact ⟨x, hx, hp, h1, h3⟩
  | _ => rw [hp] at h2; cases h2

/-- `intro_gone` (transition.run.fill): the intro of `f3` has called [[OnFinish]]. -/
example : (f3.sub 0).any (fun e => e.act.isFin) = true ∧ (look f3 0).map (·.1.1) = some true ∧
    runValue exH f3 0 "width" = none := by decide +kernel

/-- `outro_stays` (transition.run.fill): in `s5` a unit is being removed, whose transition 0 has an outro. -/
example : s5.u.failed = false ∧ (itsL s5.u.tree).any (fun it => match it with
      | .lv kids => (MotionU.tOfL s5.u true kids).contains 0
      | _ => false) = true ∧ (s5.u.mgr? 0).any (fun y => y.dir.isOut) = true := by decide +kernel

/-- `intro_waits` (transition.run.intro-initial-state): the intro of `s1` waits, and the element has the styles of `css(0, 1)`. -/
example : (look s1 0) = some ((true, true, false), 0, none, 0) ∧ runValue exH s1 0 "width" = some "0px" ∧
    runValue exH s1 0 "opacity" = some "1" := by decide +kernel

/-- `intro_replaces` (transition.run.intro-initial-state): the intro 2 of `h6` waits with the outro 1 as its counterpart, whose
    effect remains. -/
example : (look h6 2) = some ((true, true, false), 0, some 1, 0) ∧ runValue exH h6 2 "width" = none ∧
    (runValue exH h6 1 "width").isSome = true ∧ elValue exH h6 none 0 "width" = runValue exH h6 1 "width" := by decide +kernel

/-- `outro_waits` (transition.run.intro-initial-state): the outro of `s4` waits; `elValue_run`: the element has the styles of the
    intro. -/
example : (look s4 1) = some ((false, true, false), 0, some 0, 0) ∧ runValue exH s4 1 "width" = none ∧
    elValue exH s4 none 0 "width" = some "50px" := by decide +kernel

/-- `elValue_own`: no run of the element of `f3` gives a value. -/
example : (List.range f3.u.runs.length).all (fun r => (runValue exH f3 r "width").isNone) = true ∧
    elValue exH f3 (some "1px") 0 "width" = some "1px" := by decide +kernel

/-- `intro_fin` (transition.run.fill): the finished intro of `g5` gives a value, and the outro 1 that replaces it waits. -/
example : (look g5 0) = some ((true, false, false), 0, none, 2) ∧ (runValue exH g5 0 "width").isSome = true ∧
    (look g5 1) = some ((false, true, false), 0, some 0, 0) := by decide +kernel

/-- `replaced_gone` and `elValue_only`: the outro 1 of `s5` has started and replaces the intro 0, which gives no value; the
    element has the styles of the outro. -/
example : (look s5 1).map (·.2.2) = some (some 0, 1) ∧ runValue exH s5 0 "width" = none ∧
    elValue exH s5 none 0 "width" = runValue exH s5 1 "width" ∧ (runValue exH s5 1 "width").isSome = true := by decide +kernel

end SvelteRender.Pkg13Transitions06
