/-
  Annex D.12 (SvelteElements), package "00-front-07": the two requirements of the custom elements
  profile (conformance.profile.custom-elements, conformance.profile.custom-elements.gated), from the
  theorems of `Pkg00Front07Ce`.

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg00Front07Enable
import SvelteElements.Pkg00Front07Renderer
import SvelteElements.Pkg00Front07Async
import SvelteElements.Pkg00Front07LegacyMode

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute)
open SvelteElements.Pkg19CustomElements02 (ofCompile_ceOption)

variable {u : UInput} {c : Component} {a : Attribute}

/-- The warning `options_missing_custom_element` at `sp` (options.element.missing-custom-element). -/
def Warns (u : UInput) (c : Component) (sp : Span) : Prop :=
  ∃ d ∈ (compile u c).diagnostics, d = UDiag.ofX (xdiag .options_missing_custom_element sp)

/-- **Without the option** (conformance.profile.custom-elements.gated). Let the `customElement`
    compile option be unset or `false` (`hoff`) and let `<svelte:options>` have the attribute
    `customElement`.

    * When its value is valid (`ValidValue`), the component is accepted exactly when the component
      without the attribute is, compiled as what it is with the attribute (a custom element, or an
      ordinary component for `null`): the missing option is no reason to reject it. The warning
      `options_missing_custom_element` is reported at the attribute, unless the program filters it
      or a comment ignores it.
    * When its value is not valid, the component is rejected with one of `valueCodes` at the
      attribute.

    `h1` says that `setCe` sets the option. -/
theorem custom_elements_gated {ps : List OptProp} (hco : u.compileOptions = .object ps)
    (hs : Sole "customElement" c.options a) (hoff : (rulesCtx u c).ceOption = some false)
    (h1 : (rulesCtx (setCe u (isCe u c)) (withoutAttribute c "customElement")).ceOption =
      some (isCe u c)) :
    (ValidValue (uSyn u.groups u.syntax) a.value →
      (Accepted u c ↔ Accepted (setCe u (isCe u c)) (withoutAttribute c "customElement")) ∧
      ("options_missing_custom_element" ∉ u.filtered →
        "options_missing_custom_element" ∉ (u.ctx c).scriptIgnoreCodes a.span → Warns u c a.span)) ∧
    (¬ValidValue (uSyn u.groups u.syntax) a.value →
      ¬Accepted u c ∧ ∃ e ∈ valueCodes, RejectedWith u c e.name a.span) := by
  refine ⟨fun hv => ⟨?_, fun hf hi => (warning_iff u c hs _).mpr ⟨rfl, hv, hoff, hf, hi⟩⟩, fun hv => ?_⟩
  · rw [accepted_iff u c hco hs hoff h1]; exact and_iff_right hv
  · obtain ⟨e, he, hr⟩ := invalid_rejected u c hs hv
    exact ⟨hr.not_accepted, e, he, hr⟩

/-- **With the option** (conformance.profile.custom-elements). `customElement: true` together with a
    valid value of the attribute is accepted: exactly when the component without the attribute is
    accepted with the option. There is no warning, and a value that is not valid is rejected as
    without the option. -/
theorem custom_elements_enabled {ps : List OptProp} (hco : u.compileOptions = .object ps)
    (hs : Sole "customElement" c.options a) (hon : (rulesCtx u c).ceOption = some true)
    (h1 : (rulesCtx (setCe u true) (withoutAttribute c "customElement")).ceOption = some true) :
    (ValidValue (uSyn u.groups u.syntax) a.value →
      (Accepted u c ↔ Accepted (setCe u true) (withoutAttribute c "customElement"))) ∧
    (¬ValidValue (uSyn u.groups u.syntax) a.value →
      ∃ e ∈ valueCodes, RejectedWith u c e.name a.span) ∧
    ∀ sp, ¬Warns u c sp := by
  have hce : isCe u c = true := by
    have : (CheckOptions.ofCompile u.compileOptions).customElement = true := ofCompile_ceOption _ hon
    unfold isCe; rw [this]; rfl
  refine ⟨fun hv => ?_, fun hv => invalid_rejected u c hs hv, fun sp h => ?_⟩
  · have := accepted_iff u c hco hs hon (by rw [hce]; exact h1)
    rw [hce] at this
    rw [this]; exact and_iff_right hv
  · have := ((warning_iff u c hs sp).mp h).2.2.1
    rw [hon] at this; cases this

end SvelteElements.Pkg00Front07
