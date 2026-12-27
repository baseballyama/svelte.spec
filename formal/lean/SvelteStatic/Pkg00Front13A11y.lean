/-
  Annex D.3 (SvelteStatic), work package 00-front-13: the accessibility warnings, as occurrences
  (conformance.compiler.warnings, sec-a11y-diagnostics). `a11yTimes` has the condition of every code of
  the clause, with the unit in which the clause counts it: once for each attribute, for each token of a
  `role` attribute, for each element, or for each requirement that shares the code.
-/
import SvelteStatic.Pkg00Front13
import SvelteStatic.Pkg92AnnexCDiagnostics04
import SvelteStatic.Pkg92AnnexCDiagnostics05
import SvelteStatic.Pkg00Front08

namespace SvelteStatic.Pkg00Front13

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01 SvelteStatic.Pkg92AnnexCDiagnostics02
open SvelteStatic.Pkg92AnnexCDiagnostics03 SvelteStatic.Pkg92AnnexCDiagnostics04

open Classical in
/-- "The checks of this sub-clause are made once per attribute" (sec-a11y-per-attribute): the number of
    plain attributes of the element for which `P` holds. -/
noncomputable def perAttribute (P : JsText → Elem → Attribute → Prop) (orc : JsText) (E : Elem) : Nat :=
  E.plain.countP (fun a => decide (P orc E a))

open Classical in
/-- "Each can emit one warning per token" (sec-a11y-role-checks): the number of tokens of the `role`
    attributes of the element for which `P` holds. `attrTokens_iff`: `tokensOf` are the tokens. -/
noncomputable def perToken (P : Elem → String → Prop) (orc : JsText) (E : Elem) : Nat :=
  (E.plain.map (fun a => (tokensOf orc a).countP (fun t => decide (P E t)))).sum

open Classical in
/-- "The following checks are made once per checked element" (sec-a11y-element-checks). -/
noncomputable def perElement (P : JsText → Elem → Prop) (orc : JsText) (E : Elem) : Nat :=
  if P orc E then 1 else 0

/-- Once per checked element for each requirement that emits the code (sec-a11y-element-checks). -/
noncomputable def perCondition (Ps : List (JsText → Elem → Prop)) (orc : JsText) (E : Elem) : Nat :=
  holding Ps orc E

/-- **How often the clauses of sec-a11y-diagnostics require each code for one checked element**. The
    comment of each line names the requirements. -/
noncomputable def a11yTimes : A11yCode → JsText → Elem → Nat
  -- a11y.aria-attributes
  | .a11y_aria_attributes => perAttribute (fun orc E a =>
      AriaPrefixed (orc.toLowerCase a.name) ∧ E.tag ∈ ["meta", "html", "script", "style"])
  -- a11y.unknown-aria-attribute
  | .a11y_unknown_aria_attribute => perAttribute (fun orc _ a =>
      AriaPrefixed (orc.toLowerCase a.name) ∧ ¬IsAria (orc.toLowerCase a.name))
  -- a11y.hidden
  | .a11y_hidden => perAttribute (fun orc E a =>
      orc.toLowerCase a.name = "aria-hidden" ∧ E.tag ∈ ["h1", "h2", "h3", "h4", "h5", "h6"])
  -- a11y.aria-activedescendant
  | .a11y_aria_activedescendant_has_tabindex => perAttribute (fun orc E a =>
      orc.toLowerCase a.name = "aria-activedescendant" ∧ ¬IsDynamicElement E ∧ ¬Interactive E ∧
      ¬HasAttr E "tabindex" ∧ ¬HasSpread E)
  -- a11y.aria-type.number, a11y.aria-type.string
  | .a11y_incorrect_aria_attribute_type => perAttribute (fun orc _ a =>
      StringTypeError orc a ∨ NumberTypeError orc a)
  -- a11y.aria-type.boolean
  | .a11y_incorrect_aria_attribute_type_boolean => perAttribute (fun orc _ a =>
      (orc.toLowerCase a.name, .boolean, []) ∈ ariaAttributes ∧
      ∃ v, AriaValueIs a v ∧ v ≠ "true" ∧ v ≠ "false")
  -- a11y.aria-type.idlist
  | .a11y_incorrect_aria_attribute_type_idlist => perAttribute (fun orc _ a =>
      (orc.toLowerCase a.name, .idlist, []) ∈ ariaAttributes ∧ AriaValueIs a "")
  -- a11y.aria-type.integer
  | .a11y_incorrect_aria_attribute_type_integer => perAttribute (fun orc _ a =>
      (orc.toLowerCase a.name, .integer, []) ∈ ariaAttributes ∧
      ∃ v, AriaValueIs a v ∧ (v = "" ∨ ¬∃ sign, orc.toNumber v = .number true sign))
  -- a11y.aria-type.token
  | .a11y_incorrect_aria_attribute_type_token => perAttribute (fun orc _ a =>
      ∃ toks, (orc.toLowerCase a.name, .token, toks) ∈ ariaAttributes ∧
      ∃ v, AriaValueIs a v ∧ orc.toLowerCase v ∉ toks)
  -- a11y.aria-type.tokenlist
  | .a11y_incorrect_aria_attribute_type_tokenlist => perAttribute (fun orc _ a =>
      ∃ toks, (orc.toLowerCase a.name, .tokenlist, toks) ∈ ariaAttributes ∧
      ∃ v, AriaValueIs a v ∧ ∃ part ∈ orc.splitWs (orc.toLowerCase v), part ∉ toks)
  -- a11y.aria-type.tristate
  | .a11y_incorrect_aria_attribute_type_tristate => perAttribute (fun orc _ a =>
      (orc.toLowerCase a.name, .tristate, []) ∈ ariaAttributes ∧
      ∃ v, AriaValueIs a v ∧ v ≠ "true" ∧ v ≠ "false" ∧ v ≠ "mixed")
  -- a11y.misplaced-role
  | .a11y_misplaced_role => perAttribute (fun orc E a =>
      orc.toLowerCase a.name = "role" ∧ E.tag ∈ ["meta", "html", "script", "style"])
  -- a11y.accesskey
  | .a11y_accesskey => perAttribute (fun orc _ a =>
      orc.toLowerCase a.name = "accesskey")
  -- a11y.misplaced-scope
  | .a11y_misplaced_scope => perAttribute (fun orc E a =>
      orc.toLowerCase a.name = "scope" ∧ ¬IsDynamicElement E ∧ E.tag ≠ "th")
  -- a11y.positive-tabindex
  | .a11y_positive_tabindex => perAttribute (fun orc _ a =>
      orc.toLowerCase a.name = "tabindex" ∧
      (NoValue a ∨ ∃ s, StaticText a s ∧ ∃ integral, orc.toNumber s = .number integral .pos))
  -- a11y.supports-props.explicit
  | .a11y_role_supports_aria_props => perAttribute (fun _ E b =>
      HasAttr E "role" ∧ ∃ role, EffectiveRoleIs E role ∧ Unsupported role b)
  -- a11y.supports-props.implicit
  | .a11y_role_supports_aria_props_implicit => perAttribute (fun _ E b =>
      ¬HasAttr E "role" ∧ ∃ role, ImplicitRoleIs E role ∧ Unsupported role b)
  -- a11y.no-abstract-role
  | .a11y_no_abstract_role => perToken (fun _ t => AbstractToken t)
  -- a11y.unknown-role
  | .a11y_unknown_role => perToken (fun _ t => UnknownToken t)
  -- a11y.redundant-role, a11y.redundant-role.nested
  | .a11y_no_redundant_roles => perToken (fun E t => Redundant E t ∨ RedundantNested E t)
  -- a11y.required-props
  | .a11y_role_has_required_aria_props => perToken MissingProps
  -- a11y.interactive-supports-focus
  | .a11y_interactive_supports_focus => perToken NeedsFocus
  -- a11y.interactive-to-noninteractive
  | .a11y_no_interactive_element_to_noninteractive_role => perToken InteractiveMadeNon
  -- a11y.noninteractive-to-interactive
  | .a11y_no_noninteractive_element_to_interactive_role => perToken NonMadeInteractive
  -- a11y.autofocus
  | .a11y_autofocus => perAttribute (fun orc E a =>
      orc.toLowerCase a.name = "autofocus" ∧ E.tag ≠ "dialog" ∧ ¬AncestorIn E ["dialog"])
  -- a11y.figcaption-parent
  | .a11y_figcaption_parent => perElement (fun _ E =>
      E.tag = "figcaption" ∧ ¬AncestorIn E ["figure"])
  -- a11y.click-events, a11y.role.effective
  | .a11y_click_events_have_key_events => perElement (fun _ E =>
      HandlerName E "click" ∧ (¬∃ h ∈ ["keydown", "keyup", "keypress"], HandlerName E h) ∧
      ¬IsDynamicElement E ∧ ¬Hidden E ∧
      (¬HasAttr E "role" ∨ ∃ role, EffectiveRoleIs E role ∧ role ∉ ["presentation", "none"]) ∧
      ¬Interactive E ∧ ¬HasSpread E)
  -- a11y.noninteractive-tabindex, a11y.role.effective
  | .a11y_no_noninteractive_tabindex => perElement (fun orc E =>
      ¬IsDynamicElement E ∧ ¬Interactive E ∧
      (¬∃ role, EffectiveRoleIs E role ∧ role ∈ interactiveRoles) ∧
      ∃ a, E.attr "tabindex" = some a ∧
      ∀ s, StaticText a s → ∃ integral sign, orc.toNumber s = .number integral sign ∧ sign ≠ .neg)
  -- a11y.noninteractive-interactions, a11y.role.effective
  | .a11y_no_noninteractive_element_interactions => perElement (fun _ E =>
      ¬HasSpread E ∧ ¬HasAttr E "contenteditable" ∧ ¬Hidden E ∧
      (¬∃ role, EffectiveRoleIs E role ∧ role ∈ ["presentation", "none"]) ∧
      ((¬Interactive E ∧ ∃ role, EffectiveRoleIs E role ∧ role ∈ nonInteractiveRoles) ∨
      (NonInteractive E ∧ ¬HasAttr E "role")) ∧
      ∃ h ∈ ["click", "mousedown", "mouseup", "keypress", "keydown", "keyup"], HandlerName E h)
  -- a11y.role.effective, a11y.static-interactions
  | .a11y_no_static_element_interactions => perElement (fun _ E =>
      ¬HasSpread E ∧ (¬HasAttr E "role" ∨ ∃ role, EffectiveRoleIs E role) ∧ ¬Hidden E ∧ Static E ∧
      (¬∃ role, EffectiveRoleIs E role ∧
      (role ∈ interactiveRoles ∨ role ∈ nonInteractiveRoles ∨ role ∈ abstractRoles)) ∧
      ∃ h ∈ interactiveHandlers, HandlerName E h)
  -- a11y.mouse-events.mouseout, a11y.mouse-events.mouseover
  | .a11y_mouse_events_have_key_events => perCondition [fun _ E => MouseoverAlone E, fun _ E => MouseoutAlone E]
  -- a11y.invalid-attribute
  | .a11y_invalid_attribute => perElement InvalidLink
  -- a11y.missing-attribute.href, a11y.missing-attribute.input-image, a11y.missing-attribute.required
  | .a11y_missing_attribute => perCondition [fun _ E => MissingHref E, fun _ E => MissingInputImage E, fun _ E => MissingRequired E]
  -- a11y.img-redundant-alt
  | .a11y_img_redundant_alt => perElement RedundantAlt
  -- a11y.distracting
  | .a11y_distracting_elements => perElement (fun _ E =>
      E.tag = "blink" ∨ E.tag = "marquee")
  -- a11y.consider-explicit-label
  | .a11y_consider_explicit_label => perElement NeedsLabel
  -- a11y.missing-content
  | .a11y_missing_content => perElement MissingContent
  -- a11y.label-control
  | .a11y_label_has_associated_control => perElement (fun _ E => LabelWithoutControl E)
  -- a11y.autocomplete
  | .a11y_autocomplete_valid => perElement BadAutocomplete
  -- a11y.media-caption
  | .a11y_media_has_caption => perElement (fun _ E => MissingCaption E)
  -- a11y.figcaption-index
  | .a11y_figcaption_index => perElement (fun _ E => FigcaptionInside E)
  -- a11y.aria-type.id-reserved
  | .a11y_incorrect_aria_attribute_type_id => fun _ _ => 0

theorem token_count {code : A11yCode} {P : Elem → String → Prop} (h : OncePerToken code P) (orc : JsText)
    (E : Elem) : (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) = perToken P orc E :=
  (h.2.2 orc (tokensOf orc) (fun a => (attrTokens_iff orc a _).mpr rfl)).1 E

/-- **The checks of one element emit every code as often as its clauses require it**
    (sec-a11y-diagnostics). -/
theorem elementWarnings_count (code : A11yCode) (orc : JsText) (E : Elem) :
    (elementWarnings orc E).countP (fun w => decide (w.1.code = code)) = a11yTimes code orc E := by
  cases code with
  | a11y_aria_attributes => exact (Pkg92AnnexCDiagnostics01.aria_attributes).2.2.1 orc E
  | a11y_unknown_aria_attribute => exact (Pkg92AnnexCDiagnostics01.unknown_aria_attribute).2.2.1 orc E
  | a11y_hidden => exact (Pkg92AnnexCDiagnostics01.hidden).2.2.1 orc E
  | a11y_aria_activedescendant_has_tabindex => exact (Pkg92AnnexCDiagnostics01.aria_activedescendant).2.2.1 orc E
  | a11y_incorrect_aria_attribute_type => exact (Pkg92AnnexCDiagnostics01.aria_type_string_number).2.2.1 orc E
  | a11y_incorrect_aria_attribute_type_boolean => exact (Pkg92AnnexCDiagnostics01.aria_type_boolean).2.2.1 orc E
  | a11y_incorrect_aria_attribute_type_idlist => exact (Pkg92AnnexCDiagnostics01.aria_type_idlist).2.2.1 orc E
  | a11y_incorrect_aria_attribute_type_integer => exact (Pkg92AnnexCDiagnostics01.aria_type_integer).2.2.1 orc E
  | a11y_incorrect_aria_attribute_type_token => exact (Pkg92AnnexCDiagnostics01.aria_type_token).2.2.1 orc E
  | a11y_incorrect_aria_attribute_type_tokenlist => exact (Pkg92AnnexCDiagnostics01.aria_type_tokenlist).2.2.1 orc E
  | a11y_incorrect_aria_attribute_type_tristate => exact (Pkg92AnnexCDiagnostics01.aria_type_tristate).2.2.1 orc E
  | a11y_misplaced_role => exact (Pkg92AnnexCDiagnostics01.misplaced_role).2.2.1 orc E
  | a11y_accesskey => exact (Pkg92AnnexCDiagnostics01.accesskey).2.2.1 orc E
  | a11y_misplaced_scope => exact (Pkg92AnnexCDiagnostics01.misplaced_scope).2.2.1 orc E
  | a11y_positive_tabindex => exact (Pkg92AnnexCDiagnostics01.positive_tabindex).2.2.1 orc E
  | a11y_role_supports_aria_props => exact (Pkg92AnnexCDiagnostics01.supports_props_explicit).2.2.1 orc E
  | a11y_role_supports_aria_props_implicit => exact (Pkg92AnnexCDiagnostics01.supports_props_implicit).2.2.1 orc E
  | a11y_no_abstract_role => exact token_count Pkg92AnnexCDiagnostics02.no_abstract_role orc E
  | a11y_unknown_role => exact token_count Pkg92AnnexCDiagnostics02.unknown_role orc E
  | a11y_no_redundant_roles => exact token_count Pkg92AnnexCDiagnostics02.redundant_role orc E
  | a11y_role_has_required_aria_props => exact token_count Pkg92AnnexCDiagnostics02.required_props orc E
  | a11y_interactive_supports_focus => exact token_count Pkg92AnnexCDiagnostics02.interactive_supports_focus orc E
  | a11y_no_interactive_element_to_noninteractive_role => exact token_count Pkg92AnnexCDiagnostics02.interactive_to_noninteractive orc E
  | a11y_no_noninteractive_element_to_interactive_role => exact token_count Pkg92AnnexCDiagnostics02.noninteractive_to_interactive orc E
  | a11y_autofocus => exact (Pkg92AnnexCDiagnostics02.autofocus).2.2.1 orc E
  | a11y_figcaption_parent => exact (Pkg92AnnexCDiagnostics02.figcaption_parent).2.1 orc E
  | a11y_click_events_have_key_events => exact (Pkg92AnnexCDiagnostics02.click_events).2.1 orc E
  | a11y_no_noninteractive_tabindex => exact (Pkg92AnnexCDiagnostics02.noninteractive_tabindex).2.1 orc E
  | a11y_no_noninteractive_element_interactions => exact (Pkg92AnnexCDiagnostics02.noninteractive_interactions).2.1 orc E
  | a11y_no_static_element_interactions => exact (Pkg92AnnexCDiagnostics02.static_interactions).2.1 orc E
  | a11y_mouse_events_have_key_events => exact (Pkg92AnnexCDiagnostics03.mouse_events).2.1 orc E
  | a11y_invalid_attribute => exact (Pkg92AnnexCDiagnostics03.invalid_attribute).2.1 orc E
  | a11y_missing_attribute => exact (Pkg92AnnexCDiagnostics03.missing_attribute).2.1 orc E
  | a11y_img_redundant_alt => exact (Pkg92AnnexCDiagnostics03.img_redundant_alt).2.1 orc E
  | a11y_distracting_elements => exact (Pkg92AnnexCDiagnostics03.distracting).2.1 orc E
  | a11y_consider_explicit_label => exact (Pkg92AnnexCDiagnostics04.consider_explicit_label).2.1 orc E
  | a11y_missing_content => exact (Pkg92AnnexCDiagnostics04.missing_content).2.1 orc E
  | a11y_label_has_associated_control => exact (Pkg92AnnexCDiagnostics04.label_control).2.1 orc E
  | a11y_autocomplete_valid => exact (Pkg92AnnexCDiagnostics04.autocomplete).2.1 orc E
  | a11y_media_has_caption => exact (Pkg92AnnexCDiagnostics04.media_caption).2.1 orc E
  | a11y_figcaption_index => exact (Pkg92AnnexCDiagnostics04.figcaption_index).2.1 orc E
  | a11y_incorrect_aria_attribute_type_id =>
    refine List.countP_eq_zero.mpr fun w _ => ?_
    rw [decide_eq_true_eq]; exact rule_code_ne_typeId w.1

/-- **The occurrences of an accessibility code in a component** (sec-a11y-diagnostics): for each checked
    element (`mem_checkedElements`), its position as often as the clauses require the code for it. None in a
    component that is compiled for a renderer module (a11y.scope.custom-renderer). -/
noncomputable def a11yOcc (ren : RendererModule) (orc : JsText) (c : Component) (code : A11yCode) : List Span :=
  match ren with
  | .module _ => []
  | _ => (checkedElements c).flatMap fun x => List.replicate (a11yTimes code orc x.elem) x.elem.e.span

/-- What the executable computes: the warnings of the checks of all checked elements. -/
def a11yHits (ren : RendererModule) (orc : JsText) (c : Component) : List (A11yCode × Span) :=
  match ren with
  | .module _ => []
  | _ => (checkedElements c).flatMap fun x => (elementWarnings orc x.elem).map fun w => (w.1.code, x.elem.e.span)

theorem count_const {α β : Type} [BEq β] [LawfulBEq β] (l : List α) (f : α → A11yCode) (sp : Span) (k : A11yCode) (s : Span) :
    (l.map (fun a => (f a, sp))).countP (fun p => decide (p = (k, s))) =
      (List.replicate (l.countP (fun a => decide (f a = k))) sp).countP (fun p => decide (p = s)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons, ih]
    by_cases h : f a = k <;> by_cases h' : sp = s <;> simp [h, h', List.countP_replicate]

/-- **Every accessibility code is emitted once for each occurrence of its condition** (before
    `svelte-ignore` comments and the `warningFilter` option). -/
theorem a11yHits_count (ren : RendererModule) (orc : JsText) (c : Component) (k : A11yCode) (s : Span) :
    (a11yHits ren orc c).countP (fun p => decide (p = (k, s))) =
      (a11yOcc ren orc c k).countP (fun p => decide (p = s)) := by
  unfold a11yHits a11yOcc
  split
  · rfl
  · induction checkedElements c with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.countP_append, List.countP_append, ih,
        count_const (β := A11yCode), elementWarnings_count]

end SvelteStatic.Pkg00Front13
