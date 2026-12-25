/-
  Annex D.3 (SvelteStatic): the conditions and hypotheses of the package
  92-annex-c-diagnostics-02 are satisfiable, and refutable: small elements, decided by the kernel.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics02Effective
import SvelteStatic.Pkg92AnnexCDiagnostics01Examples

namespace SvelteStatic.Pkg92AnnexCDiagnostics02

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01

/-- An element inside others, given by their forms, tag names and attribute names, nearest first. -/
def exInside (name : String) (attrs : List AttrItem) (anc : List Anc) : Elem :=
  { exElem name attrs with anc := anc }

/-- A regular element as an ancestor. -/
def exAnc (name : String) (attrs : List String := []) : Anc := .element .regular name attrs

/-- The codes that the checks of a nested element emit. -/
def exNested (name : String) (attrs : List AttrItem) (anc : List Anc) : List A11yCode :=
  (elementWarnings exEs (exInside name attrs anc)).map (·.1.code)

/-- An event attribute, as in `onclick={f}`. -/
def exOn (h : String) : AttrItem := exDyn ("on" ++ h)

/-- The hypothesis of `OncePerToken` on the tokens: for every oracle there is one such function. -/
theorem example_attrTokens (orc : JsText) :
    ∃ T : Attribute → List String, ∀ a, AttrTokens orc a (T a) :=
  ⟨tokensOf orc, fun a => (attrTokens_iff orc a _).mpr rfl⟩

/-- a11y.role.tokens: leading, trailing and repeated separators, upper case, and U+00A0. -/
theorem example_tokens :
    RoleTokensAre " BUTTON\t\n link " ["", "button", "link", ""] ∧ RoleTokensAre "" [""] ∧
    RoleTokensAre "button\u00A0link" ["button\u00A0link"] ∧
    RoleTokensAre "lin\u212A" ["lin\u212A"] := by
  simp only [← roleTokens_iff]; decide +kernel

/-- The hypothesis of `roleTokens_other` for `lin\u{212A}`, which is neither `link` nor a role. -/
theorem example_kelvin_other :
    (∀ c ∈ "lin\u212A".toList, ¬(0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) ∧
      c.toNat ∉ [0x20, 0x09, 0x0A, 0x0D, 0x0C]) ∧ "lin\u212A" ≠ "link" ∧
    exCodes "a" [exAttr "href" "/", exAttr "aria-label" "l", exAttr "role" "lin\u212A"] =
      [.a11y_unknown_role] ∧
    exCodes "a" [exAttr "href" "/", exAttr "aria-label" "l", exAttr "role" "LINK"] =
      [.a11y_no_redundant_roles] := by decide +kernel

/-- a11y.no-abstract-role, a11y.unknown-role: one warning per token, none for an empty token. -/
theorem example_unknown_role :
    exCodes "div" [exAttr "role" " widget bogus WIDGET "] =
      [.a11y_no_abstract_role, .a11y_unknown_role, .a11y_no_abstract_role] := by decide +kernel

/-- a11y.redundant-role: per token, and the exceptions `ul`, `li` and `a` without `href`. -/
theorem example_redundant :
    exCodes "button" [exAttr "aria-label" "l", exAttr "role" "button button"] =
      [.a11y_no_redundant_roles, .a11y_no_redundant_roles] ∧
    exCodes "ul" [exAttr "role" "list"] = [] ∧ exCodes "li" [exAttr "role" "listitem"] = [] ∧
    exCodes "area" [exAttr "alt" "l", exAttr "role" "link"] = [] ∧
    exCodes "area" [exAttr "alt" "l", exAttr "href" "/", exAttr "role" "link"] =
      [.a11y_no_redundant_roles] := by decide +kernel

/-- a11y.redundant-role.nested: only the closest element ancestor counts, blocks are skipped, and a
    `svelte:element` counts as any element. -/
theorem example_redundant_nested :
    exNested "header" [exAttr "role" "banner"] [] = [.a11y_no_redundant_roles] ∧
    exNested "header" [exAttr "role" "banner"] [.block .if_, exAnc "section"] = [] ∧
    exNested "header" [exAttr "role" "banner"] [exAnc "div", exAnc "section"] =
      [.a11y_no_redundant_roles] ∧
    exNested "footer" [exAttr "role" "contentinfo"]
      [.element (.special .element) "svelte:element" []] = [] ∧
    exNested "footer" [exAttr "role" "banner"] [] = [] := by decide +kernel

/-- ClosestElementAncestorIn: a legacy `slot` element is skipped, and a `slot` element inside a
    `template` with `shadowrootmode` is the closest element ancestor. -/
theorem example_slot :
    AncestorIn (exInside "header" [] [exAnc "slot", exAnc "section"]) ["section", "article"] ∧
    ¬AncestorIn (exInside "header" [] [exAnc "slot", exAnc "template" ["shadowrootmode"],
      exAnc "section"]) ["section", "article"] ∧
    ¬AncestorIn (exInside "header" [] []) ["section", "article"] := by
  simp only [← closestAncestorIn_iff]; decide +kernel

/-- ClassifyElement for the ancestors (sec-classifyelement): a legacy `slot` element with an
    attribute named `shadowrootmode` is not a regular element, so a `slot` element inside it is a
    legacy one too, and both are skipped; inside a `template` with that attribute neither is. A
    `title` inside a legacy `slot` element of `svelte:head` is still its title element. -/
theorem example_nested_slot :
    AncestorIn (exInside "input" [] [exAnc "slot", exAnc "slot" ["shadowrootmode"], exAnc "dialog"])
      ["dialog"] ∧
    ¬AncestorIn (exInside "input" [] [exAnc "slot", exAnc "slot" ["shadowrootmode"],
      exAnc "template" ["shadowrootmode"], exAnc "dialog"]) ["dialog"] ∧
    exNested "input" [exBoolean "autofocus"]
      [exAnc "slot", exAnc "slot" ["shadowrootmode"], exAnc "dialog"] = [] ∧
    ¬RegularAnc (exAnc "title") [exAnc "slot", .element (.special .head) "svelte:head" []] "title" ∧
    RegularAnc (exAnc "title") [exAnc "div", .element (.special .head) "svelte:head" []] "title" := by
  refine ⟨?_, ?_, by decide +kernel, ?_, ?_⟩
  · rw [← closestAncestorIn_iff]; decide +kernel
  · rw [← closestAncestorIn_iff]; decide +kernel
  · unfold exAnc; rw [regularAnc_elem]; decide +kernel
  · unfold exAnc; rw [regularAnc_elem]; decide +kernel

/-- a11y.required-props: per token, except for a semantic role element, with a spread, or with the
    property. -/
theorem example_required :
    exCodes "div" [exAttr "role" "heading option"] =
      [.a11y_role_has_required_aria_props, .a11y_role_has_required_aria_props] ∧
    exCodes "div" [exAttr "role" "heading", .spread default sp0] = [] ∧
    exCodes "div" [exAttr "role" "heading", exAttr "aria-level" "2"] = [] ∧
    exCodes "div" [exAttr "role" "scrollbar", exAttr "aria-valuenow" "2"] =
      [.a11y_role_has_required_aria_props] ∧
    exCodes "input" [exAttr "type" "checkbox", exAttr "role" "switch"] = [] ∧
    exCodes "input" [exAttr "type" "radio", exAttr "role" "switch"] =
      [.a11y_role_has_required_aria_props] := by decide +kernel

/-- a11y.interactive-supports-focus: reported once per token, and not with each of the conditions
    refuted (spread, disabled, hidden, `tabindex`, another handler, a non-interactive element). -/
theorem example_focus :
    exCodes "div" [exAttr "role" "button link", exOn "keyup"] =
      [.a11y_interactive_supports_focus, .a11y_interactive_supports_focus] ∧
    (∀ x ∈ [AttrItem.spread default sp0, exBoolean "disabled", exAttr "disabled" "x",
      exAttr "aria-disabled" "true", exBoolean "aria-hidden", exDyn "aria-hidden",
      exAttr "tabindex" "0"],
      A11yCode.a11y_interactive_supports_focus ∉ exCodes "div" [exAttr "role" "button", exOn "keyup", x]) ∧
    (∀ x ∈ [exAttr "disabled" "", exDyn "disabled", exAttr "aria-disabled" "TRUE",
      exAttr "aria-hidden" "false"],
      A11yCode.a11y_interactive_supports_focus ∈ exCodes "div" [exAttr "role" "button", exOn "keyup", x]) ∧
    exCodes "div" [exAttr "role" "button", exOn "focus"] = [] := by decide +kernel

/-- a11y.interactive-to-noninteractive, a11y.noninteractive-to-interactive: per token, with the
    exceptions, and not with a spread. -/
theorem example_conflicts :
    exCodes "td" [exAttr "role" "none article"] =
      [.a11y_no_interactive_element_to_noninteractive_role,
       .a11y_no_interactive_element_to_noninteractive_role] ∧
    exCodes "td" [exAttr "role" "none", .spread default sp0] = [] ∧
    exCodes "ul" [exAttr "role" "menu link"] =
      [.a11y_no_noninteractive_element_to_interactive_role] ∧
    exCodes "ul" [exAttr "role" "link", .spread default sp0] = [] := by decide +kernel

/-- a11y.autofocus, a11y.figcaption-parent, and the hypotheses of `autofocus_nearest`: an `input`
    inside a `div` inside a `dialog` is reported. -/
theorem example_closest :
    exNested "input" [exBoolean "autofocus"] [exAnc "dialog"] = [] ∧
    exNested "input" [exBoolean "autofocus"] [exAnc "div", exAnc "dialog"] = [.a11y_autofocus] ∧
    exNested "dialog" [exDyn "AUTOFOCUS"] [] = [] ∧
    exNested "figcaption" [] [.block .each, exAnc "figure"] = [] ∧
    exNested "figcaption" [] [exAnc "div", exAnc "figure"] = [.a11y_figcaption_parent] ∧
    "div" ∉ ["dialog", "slot", "title"] := by decide +kernel

/-- a11y.role.effective: the two examples of the clause. `role="switch checkbox"` has the role
    `switch`, and with `role="button link"` the attribute `aria-checked` is reported as unsupported,
    since the role is `button`. -/
theorem example_effective_uses :
    EffectiveRoleIs (exElem "div" [exAttr "role" "switch checkbox"]) "switch" ∧
    EffectiveRoleIs (exElem "div" [exAttr "role" "button link"]) "button" ∧
    exCodes "div" [exAttr "role" "button link", exAttr "aria-checked" "true"] =
      [.a11y_role_supports_aria_props] ∧
    exCodes "div" [exAttr "role" "switch button", exAttr "aria-checked" "true"] = [] := by
  simp only [← effectiveRole_iff]; decide +kernel

/-- The hypotheses of `element_checks_effective` for `<li role="bogus NONE link" tabindex="0">` and
    `<li role="none" tabindex="0">`: other values with the same effective role. The per-token checks
    differ, since they are made for every token. -/
theorem example_sameButRole :
    let E := exElem "li" [exAttr "role" "bogus NONE link", exAttr "tabindex" "0"]
    let E' := exElem "li" [exAttr "role" "none", exAttr "tabindex" "0"]
    SameButRole E E' ∧ (∀ role, EffectiveRoleIs E role ↔ EffectiveRoleIs E' role) ∧
    exCodes "li" [exAttr "role" "bogus NONE link", exAttr "tabindex" "0"] =
      [.a11y_unknown_role, .a11y_no_noninteractive_element_to_interactive_role,
       .a11y_no_noninteractive_tabindex] ∧
    exCodes "li" [exAttr "role" "none", exAttr "tabindex" "0"] =
      [.a11y_no_noninteractive_tabindex] := by
  refine ⟨⟨rfl, rfl, rfl, rfl, .role rfl rfl (.same _ .nil)⟩, ?_, by decide +kernel, by decide +kernel⟩
  intro role
  rw [← effectiveRole_iff, ← effectiveRole_iff]
  rw [show effectiveRole (exElem "li" [exAttr "role" "bogus NONE link", exAttr "tabindex" "0"]) =
      some "none" by decide +kernel,
    show effectiveRole (exElem "li" [exAttr "role" "none", exAttr "tabindex" "0"]) =
      some "none" by decide +kernel]

/-- The element checks that read the effective role: on `div`, a second token changes nothing, and
    an effective role of each class decides which check applies. -/
theorem example_interactions :
    exCodes "div" [exAttr "role" "none button", exOn "click"] =
      [.a11y_interactive_supports_focus] ∧
    exCodes "div" [exAttr "role" "article button", exOn "click"] =
      [.a11y_interactive_supports_focus, .a11y_click_events_have_key_events,
       .a11y_no_noninteractive_element_interactions] ∧
    exCodes "div" [exAttr "role" "generic", exOn "click"] =
      [.a11y_click_events_have_key_events, .a11y_no_static_element_interactions] ∧
    exCodes "div" [exDyn "role", exOn "click"] = [] ∧
    exCodes "div" [exOn "click"] =
      [.a11y_click_events_have_key_events, .a11y_no_static_element_interactions] := by
  decide +kernel

end SvelteStatic.Pkg92AnnexCDiagnostics02
