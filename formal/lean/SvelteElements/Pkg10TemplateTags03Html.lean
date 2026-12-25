/-
  Annex D.12 (SvelteElements), package 10-template-tags-03: html-tag.custom-renderer
  (sec-html-tag-syntax), for the function `checkTemplateTags` of the subcommand
  `check-template-tags` and for `checkUnifiedFull` of `check-unified`.

  `moduleOf u o filename c` is the renderer module that ComponentRendererModule
  (sec-componentrenderermodule) gives for the component `c` from the `customRenderer` attribute of
  `<svelte:options>` and the option `o` of `experimental.customRenderer`: `.module r` (a module is
  named), `.null` or `.unset` (the component renders to the DOM).
-/
import SvelteStatic.Pkg10TemplateTags03Command
import SvelteElements.Pkg22CustomRenderers02Command
import SvelteElements.Pkg22CustomRenderers02Examples

namespace SvelteElements.Pkg10TemplateTags03

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteStatic.A11y (RendererModule)
open SvelteStatic.Pkg10TemplateTags03 (checkTemplateTags other_iff)
open SvelteStatic.Pkg91AnnexBLegacy02 (InTree)
open SvelteElements.Pkg22CustomRenderers01
open SvelteElements.Pkg22CustomRenderers02 (Input moduleOf Occurs occurs_iff_visits incompatible_iff
  restrict_dom_components)

section
variable {u : UInput} {base : List OptProp} {async : OptValue} {o : ROpt} {filename : String}
  {c : Component} {m : RendererModule}

/-- The two definitions of a node of the template agree. -/
theorem occurs_iff_inTree (c : Component) (n : Node) : Occurs n c.fragment ↔ InTree c n := by
  let st : JsStatic := uSt [] ⟨[], []⟩ { bound := [], sites := [] }
  rw [← occurs_iff_visits st c n, SvelteStatic.Pkg10TemplateTags03.inTree_iff st c n]

/-- **html-tag.custom-renderer**: for an HTML tag anywhere in the template, the error
    `incompatible_with_custom_renderer` is reported at the tag if and only if a renderer module is
    named for the component. -/
theorem html_custom_renderer_iff (hu : Input u base async o filename)
    (hm : moduleOf u o filename c = .ok m) {t : HtmlTag} (ht : InTree c (.htmlTag t)) :
    (⟨.ext .incompatible_with_custom_renderer, t.span⟩ : UDiag) ∈ checkTemplateTags u c ↔
      ∃ r, m = .module r := by
  rw [other_iff _ _ _ rfl, incompatible_iff hu hm]
  exact and_iff_left (.html ((occurs_iff_inTree c _).mpr ht))

/-- **html-tag.custom-renderer**: a component that contains an HTML tag and has a renderer module is
    rejected with the code. -/
theorem html_custom_renderer_error (hu : Input u base async o filename) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) {t : HtmlTag} (ht : InTree c (.htmlTag t)) :
    ∃ d ∈ checkTemplateTags u c, d.code = .ext .incompatible_with_custom_renderer ∧
      d.span = t.span ∧ d.severity = .error :=
  ⟨_, (html_custom_renderer_iff hu hm ht).mpr ⟨r, rfl⟩, rfl, rfl, rfl⟩

/-- **html-tag.custom-renderer**: with `experimental.customRenderer: true` and no `customRenderer`
    attribute, the component renders to the DOM, and the code is not reported at all. -/
theorem html_dom_accepted (hu : Input u base async (.value (.bool true)) filename)
    (ha : optAttr c "customRenderer" = none) :
    ∀ d ∈ checkTemplateTags u c, d.code ≠ .ext .incompatible_with_custom_renderer := by
  rintro ⟨k, s⟩ hd rfl
  have hm : moduleOf u (.value (.bool true)) filename c = .ok .null := by
    unfold moduleOf; rw [select_true _ filename c ha]
  exact restrict_dom_components hu hm (.inr rfl) _ ((other_iff _ _ _ rfl).mp hd) rfl

end

/-! ## The hypotheses can be satisfied -/

open SvelteElements.Pkg22CustomRenderers02.Examples (exInput exOpt)

def tag : HtmlTag := ⟨⟨.expression, ⟨15, 16⟩, "a"⟩, ⟨8, 17⟩⟩
def body : List Node := [.keyBlock ⟨⟨.expression, ⟨6, 7⟩, "k"⟩, [.htmlTag tag], ⟨0, 23⟩⟩]

theorem tag_in : InTree (exComp [] body) (.htmlTag tag) :=
  (occurs_iff_inTree _ _).mp (.inside (List.mem_singleton.mpr rfl)
    (by simp [XCtx.childFragments]) (.here (List.mem_singleton.mpr rfl)))

/-- `{#key k}{@html a}{/key}` is rejected with the renderer module `kit`, and the code is not
    reported with the option `true`. -/
example (runes : Bool) :
    (∃ d ∈ checkTemplateTags (exInput runes exOpt) (exComp [] body),
      d.code = .ext .incompatible_with_custom_renderer ∧ d.span = tag.span ∧ d.severity = .error) ∧
    ∀ d ∈ checkTemplateTags (exInput runes (.value (.bool true))) (exComp [] body),
      d.code ≠ .ext .incompatible_with_custom_renderer := by
  refine ⟨html_custom_renderer_error (r := "kit") ⟨rfl, rfl⟩ ?_ tag_in,
    html_dom_accepted ⟨rfl, rfl⟩ rfl⟩
  unfold moduleOf exOpt
  rw [select_string _ "Main.svelte" (exComp [] body) "kit" (by simp [Options.isRelativePath]) rfl]

end SvelteElements.Pkg10TemplateTags03
