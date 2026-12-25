/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-04: the hypotheses of the theorems are
  satisfiable, and the definitions tell wrong results from right ones.
-/
import SvelteRender.Pkg21StdlibMotion04Proofs
import SvelteRender.Pkg21StdlibMotion04Warning
import SvelteRender.Pkg21StdlibMotion04Command

namespace SvelteRender
namespace Pkg21StdlibMotion04
namespace Examples

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl toDbl)
open Pkg21StdlibMotion03
open Pkg21StdlibMotion03.Cmd (execJs parseIntD)

/-- The `parseInt` that the executable runs does what ECMA-262 says, so `ParsesInt` is satisfiable.
    (lib.transition.draw.length) -/
theorem exec_parsesInt : ParsesInt execJs := by
  intro ip rest hne _ hd hr
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c (by simp)
  have hm : c ≠ '-' := ne_minus hc
  have hp : c ≠ '+' := by rintro rfl; revert hc; decide
  obtain ⟨h1, _⟩ := takeWhile_all (c :: l) rest hd fun x hx => (hr x hx).1
  have hz : (10 : Rat) ^ (0 : Int) = 1 := by decide +kernel
  have hw : ((c :: l) ++ rest).dropWhile isWs = (c :: l) ++ rest := by
    simp [isWs_dig hc]
  show parseIntD _ = _
  unfold parseIntD
  simp only [String.toList_ofList, hw]
  have hs : ((((c :: l) ++ rest).head? == some '-') = false) ∧ ((((c :: l) ++ rest).head? == some '+') = false) := by
    simp [hm, hp]
  simp only [hs.1, hs.2, Bool.or_self, Bool.false_eq_true, ite_false, h1]
  have h1' : (1 : Rat)⁻¹ = 1 := by decide +kernel
  simp [decimal, hz, Rat.mul_one, Rat.div_def, h1']

/-- A world with one style for every element, and paths of the length 100. (sec-transition-draw) -/
def world (l : List (String × String)) : World :=
  ⟨fun _ p => ((l.find? fun x => x.1 == p).map (·.2)).getD "", fun _ _ => .zero false, fun _ => .num 100⟩

/-- The hypotheses of the last part of `draw_length` for a stroke width of 2.75 pixels: the numeral `2.75`
    and the unit `px`. The number added is 2, not 2.75 and not 3. (lib.transition.draw.length) -/
example : DrawCss execJs (world [("strokeLinecap", "round"), ("strokeWidth", "2.75px")]) 0 .undef (.num 102) := by
  have h := ((draw_length execJs (world [("strokeLinecap", "round"), ("strokeWidth", "2.75px")]) 0 .undef (by simp)).2
    (by decide)).2.2 ⟨false, ['2'], true, ['7', '5']⟩ ['p', 'x'] exec_parsesInt
    ⟨by decide, by decide, by simp, by simp⟩ rfl (by simp) (by simp)
    (by intro c hc; cases hc; decide) (by decide)
  replace h := h.1
  have e : (Dbl.num 100).add (toDbl false ((natOf (['2'] ++ ['7', '5']) / 10 ^ ['7', '5'].length : Nat) : Rat)) = .num 102 := by
    decide +kernel
  have e' : (world [("strokeLinecap", "round"), ("strokeWidth", "2.75px")]).length 0 = .num 100 := rfl
  rw [e'] at h
  exact e ▸ h

/-- Texts that start with a number, and texts that do not. (lib.transition.slide.unresolved) -/
example : StartsWithNumber " -1.5px" ∧ StartsWithNumber ".5px" ∧ ¬ StartsWithNumber "auto" ∧ ¬ StartsWithNumber "" ∧
    ¬ StartsWithNumber ".px" ∧ ¬ StartsWithNumber "- 1px" := by
  have h : ∀ s : String, StartsWithNumber s ↔ parseFloat s.toList ≠ .nan := fun s => by
    rw [ne_eq, parseFloat_nan, Classical.not_not]
  simp only [h]
  decide +kernel

/-- The hypotheses about the axis of `slide_css` and `slide_axis_x`: `"y"` and a missing parameter; `"x"`,
    another String and `null`. (lib.transition.slide.css, lib.transition.slide.axis-x) -/
example : Arg.undef ≠ .null ∧ Arg.undef.get "axis" = .undef ∧ (Arg.obj fun _ => .str "y").get "axis" = .str "y" ∧
    (Arg.obj fun _ => .null).get "axis" ≠ .str "y" ∧ (Arg.obj fun _ => .null).get "axis" ≠ .undef ∧
    (Arg.obj fun _ => .str "x").get "axis" ≠ .str "y" := by
  refine ⟨by simp, rfl, rfl, ?_, ?_, ?_⟩ <;> simp [Arg.get]

/-- The two axes have different declarations, and a dimension that is not resolved is left out.
    (lib.transition.slide.axis-x, lib.transition.slide.unresolved) -/
example :
    let W := world [("opacity", "0.5"), ("height", "10px"), ("width", "auto"), ("paddingTop", "4px"), ("paddingLeft", "6px")]
    declsText execJs (slideDecls execJs W 0 yProps "min-height" (.num (1/2))) =
      "overflow:hidden;opacity:0.5;height:5px;padding-top:2px;min-height:0" ∧
    declsText execJs (slideDecls execJs W 0 xProps "min-width" (.num (1/2))) =
      "overflow:hidden;opacity:0.5;padding-left:3px;min-width:0" := by
  decide +kernel

/-- `display` values with and without one of the words; `inline-block` and `flow-root` tell a
    substring from a word. (lib.transition.slide.warning) -/
example : Warns (world [("display", "inline-block")]) 0 ∧ Warns (world [("display", "table-cell")]) 0 ∧
    Warns (world [("display", "contents")]) 0 ∧ ¬ Warns (world [("display", "flow-root")]) 0 ∧ ¬ Warns (world [("display", "block")]) 0 := by
  simp only [← search_warns]
  decide +kernel

/-- A call of `slide` for a node with `display: inline`. (lib.transition.slide.warning-once) -/
def inlineCall : Ev := .call (world [("display", "inline")]) "slide" 0 .undef

/-- The effect of this call. (lib.transition.slide.warning-once) -/
theorem inline_step (J : Js) (r : Rt) : step J true r inlineCall = if r.flag then r else
    { flag := true, queue := r.queue ++ [.reset], emitted := r.emitted ++ ["transition_slide_display"] } := by
  have h : search displayWords "inline".toList = true := by decide +kernel
  refine (step_slide J (world [("display", "inline")]) true 0 (a := .undef) (by simp) r).trans ?_
  show (if (true && !r.flag && search displayWords "inline".toList) = true then _ else _) = _
  rw [h]
  cases r.flag <;> rfl

theorem job_reset (J : Js) (f : Bool) (q : List Job) (e : List String) : step J true ⟨f, .reset :: q, e⟩ .job = ⟨false, q, e⟩ := rfl
theorem job_user (J : Js) (f : Bool) (q : List Job) (e : List String) : step J true ⟨f, .user :: q, e⟩ .job = ⟨f, q, e⟩ := rfl
theorem queue_step (J : Js) (r : Rt) : step J true r .queue = { r with queue := r.queue ++ [.user] } := rfl

theorem inline_warns : Warns (world [("display", "inline")]) 0 := ⟨"inline", by simp, "", "", by decide⟩

/-- The hypotheses of the first part of `warning_once`: the first call emits, and calls and new microtasks
    follow it. (lib.transition.slide.warning-once) -/
example (J : Js) : Emits J true (after J true []) inlineCall ∧ ∀ x ∈ [inlineCall, .queue, inlineCall], x ≠ Ev.job :=
  ⟨(slide_warning J [] _ 0 .undef (by simp)).1 inline_warns rfl, by simp [inlineCall]⟩

/-- The hypothesis of the last part, for a program with a warning, a second call that emits nothing, and a
    checkpoint: a third call emits again. (lib.transition.slide.warning-once) -/
example (J : Js) : (after J true [inlineCall, inlineCall, .job]).queue = [] ∧
    (after J true [inlineCall, inlineCall, .job, inlineCall]).emitted = ["transition_slide_display", "transition_slide_display"] :=
  by simp [after, runs, inline_step, job_reset]

/-- A microtask that was queued before the warning runs before the reset, so a call in it emits
    nothing, although the checkpoint has begun: the second part of `warning_microtask`, with one microtask in
    the queue when the warning is emitted. (lib.transition.slide.warning-once) -/
example (J : Js) : (after J true [.queue, inlineCall, .job, inlineCall]).emitted = ["transition_slide_display"] ∧
    (after J true [.queue, inlineCall, .job]).queue = [.reset] :=
  by simp [after, runs, inline_step, job_user, queue_step]

/-- The third part of `warning_microtask`: after the second microtask, which the warning queued, a call emits
    again, although a microtask queued later has not run yet. (lib.transition.slide.warning-once) -/
example (J : Js) : (after J true [.queue]).queue.length = 1 ∧ jobs [Ev.queue, .job, .job] = 2 ∧
    (after J true [.queue, inlineCall, .queue, .job, .job]).queue = [.user] ∧
    (after J true [.queue, inlineCall, .queue, .job, .job, inlineCall]).emitted =
      ["transition_slide_display", "transition_slide_display"] :=
  by simp [after, runs, inline_step, job_user, job_reset, queue_step, jobs]

/-- The cases of the duration of `draw` differ, and `duration` hides `speed`. (lib.transition.draw.duration) -/
example : drawDuration execJs (.num (.num 100)) .undef .undef = .num (.num 800) ∧
    drawDuration execJs (.num (.num 100)) .undef (.num (.num (1/2))) = .num (.num 200) ∧
    drawDuration execJs (.num (.num 100)) (.obj 2) (.num (.num (1/2))) = .num (.num 200) ∧
    drawDuration execJs (.num (.num 100)) (.num (.num 7)) (.num (.num (1/2))) = .num (.num 7) ∧
    drawDuration execJs (.num (.num 100)) .null (.num (.num (1/2))) = .null := by
  decide +kernel

end Examples
end Pkg21StdlibMotion04
end SvelteRender
