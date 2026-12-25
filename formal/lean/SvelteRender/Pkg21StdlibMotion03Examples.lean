/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-03: the hypotheses of the theorems are
  satisfiable, and the definitions tell wrong functions and wrong texts from right ones.
-/
import SvelteRender.Pkg21StdlibMotion03Proofs
import SvelteRender.Pkg21StdlibMotion03Command

namespace SvelteRender
namespace Pkg21StdlibMotion03
namespace Examples

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Cmd (execJs)

/-- `6.5` as a numeral, with the sign as given. (lib.transition.css-unit) -/
def six5 (neg : Bool) : Numeral := ⟨neg, ['6'], true, ['5']⟩

theorem six5_wf (neg : Bool) : (six5 neg).Wf := by
  have h6 : ∀ c ∈ ['6'], isDig c = true := by decide
  have h5 : ∀ c ∈ ['5'], isDig c = true := by decide
  exact ⟨h6, h5, fun h => (by cases h), .inl (fun h => (by cases h))⟩

/-- `Length` has values of each kind: `" -6.5rem\n"` is -6.5 rem, `"6.5"` is 6.5 px.
    (lib.transition.css-unit) -/
example : Length (.str " -6.5rem\n") (.num (-13/2)) "rem" := by
  have h := Length.withUnit [' '] ['\n'] (six5 true) ['r', 'e', 'm'] (six5_wf true)
    ⟨by decide, by intro c hc; cases hc; decide⟩ (by simp) (by decide) (by decide)
  have v : (six5 true).value = .num (-13/2) := by decide +kernel
  rw [v] at h; exact h

example : Length (.str "6.5") (.num (13/2)) "px" := by
  have h := Length.alone [] [] (six5 false) (six5_wf false) (by simp) (by simp)
  have v : (six5 false).value = .num (13/2) := by decide +kernel
  rw [v] at h; exact h

/-- `fly({ x: '6.5' })`: `css_unit` applies although `y` is left out; its default is 0 px.
    (lib.transition.css-unit) -/
example (g : String → Val) (hx : g "x" = .str "6.5") (hy : g "y" = .undef) :
    Length (eff "fly" g "x") (.num (13/2)) "px" ∧ Length (eff "fly" g "y") (.zero false) "px" := by
  constructor
  · refine Length.eff ?_ "fly"
    rw [hx]
    have h := Length.alone [] [] (six5 false) (six5_wf false) (by simp) (by simp)
    have v : (six5 false).value = .num (13/2) := by decide +kernel
    rw [v] at h; exact h
  · unfold eff; rw [hy]; exact .number _

/-- A numeral with the point first: `".5%"`. (lib.transition.css-unit) -/
example : splitCssUnit (.str ".5%") = (.num (.num (1/2)), "%") := by decide +kernel

/-- A String that does not match is used as it is; the clause leaves this to the implementation.
    (sec-splitcssunit) -/
example : splitCssUnit (.str "calc(1px)") = (.str "calc(1px)", "px") := by decide +kernel

/-- A world with one style for every element. (lib.transition.computed-at-call) -/
def world (opacity : String) : World := ⟨fun _ p => if p = "opacity" then opacity else "none", fun _ _ => .zero false, fun _ => .zero false⟩

/-- A wrong `fade`, whose `css` reads the opacity when it is called. (lib.transition.computed-at-call) -/
def lateFade : Fn :=
  { params := [("delay", .lit 0 0), ("duration", .lit 400 0), ("easing", .fn "linear")],
    body := .ret [("delay", .ex (.var "delay")), ("duration", .ex (.var "duration")), ("easing", .ex (.var "easing")),
      ("css", .arrow ["t"] (.cat (.str "opacity: ") (.mem (.computedStyle (.var "node")) "opacity")))] }

/-- The statement of `computed_at_call` is false for it: the text follows the styles of now.
    (lib.transition.computed-at-call) -/
theorem late_read (J : Js) : ∃ c, callFn J (world "1") lateFade [("node", .node 0)] (fun _ => .undef) = some c ∧
    cssText J (world "1") c [.num (.num 1)] = some "opacity: 1" ∧ cssText J (world "0") c [.num (.num 1)] = some "opacity: 0" :=
  ⟨_, rfl, rfl, rfl⟩

/-- `Spells` rejects another number, another order, and a missing declaration. (sec-stdlib-motion-conventions) -/
example : ¬ Spells execJs [("opacity", [.num (.num (1/2))])] "opacity: 0.25" := by
  intro h; rcases spells_text (by simp) h with h | h <;> revert h <;> decide +kernel

example : ¬ Spells execJs [("a", [.text "x"]), ("b", [.text "y"])] "b:y;a:x" := by
  intro h; rcases spells_text (by simp) h with h | h <;> revert h <;> decide +kernel

example : ¬ Spells execJs [("a", [.text "x"]), ("b", [.text "y"])] "a:x" := by
  intro h; rcases spells_text (by simp) h with h | h <;> revert h <;> decide +kernel

/-- Arguments other than `null` exist, and for `null` the call throws. (lib.transition.config-shape) -/
example (J : Js) (W : World) : Arg.undef ≠ Arg.null ∧ transition J W "fade" 0 .null = none := ⟨by simp, rfl⟩

/-- `null` is a value of its own: it is used as given, not replaced by the default.
    (lib.transition.params-default) -/
example (J : Js) (W : World) : ∃ c, transition J W "fade" 0 (.obj fun _ => .null) = some c ∧
    c.get "duration" = some (.val .null) := ⟨_, rfl, rfl⟩

/-- An explicit default gives the call without the parameter, as `params_default` says; another
    value does not. (lib.transition.params-default) -/
example (J : Js) (W : World) : transition J W "fade" 0 .undef ≠
    transition J W "fade" 0 (.obj fun k => if k = "duration" then .num (.num 300) else .undef) := by
  obtain ⟨c, h, hc, _⟩ := (fade_config J W).1 0 fun _ => .undef
  obtain ⟨d, h', _, hd, _⟩ := (fade_config J W).1 0 fun k => if k = "duration" then .num (.num 300) else .undef
  obtain ⟨c', h2, _, hc', _⟩ := (fade_config J W).1 0 fun _ => .undef
  rw [(params_default J W "fade" 0).1, h2, h']
  intro e
  cases e
  rw [hc'] at hd
  revert hd
  decide +kernel

end Examples
end Pkg21StdlibMotion03
end SvelteRender
