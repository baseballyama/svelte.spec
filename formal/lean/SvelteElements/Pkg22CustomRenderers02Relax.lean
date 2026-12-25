/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-02": what is accepted in a custom
  renderer component (renderer.restrict.allowed), and the validations that do not apply to it
  (sec-custom-renderer-relaxed-validation).

  The reference point is the same component compiled without the option (`asDom`): a DOM component
  (sec-custom-renderers-terms).

  * `custom_iff`: the diagnostics of a custom renderer component are those of the component as a DOM
    component without the relaxed ones (`relaxed`: the accessibility warnings and the codes of the
    clause), and one error for each restricted construct: nothing else is added or removed.
  * `accepted`: a component of the allowed constructs (`AllowedComponent`, a positive list) that is
    accepted as a DOM component, up to the relaxed codes, is accepted.
  * `no_a11y`, `no_placement`, `no_self_closing_warning`, `no_attribute_name_warnings`,
    `textarea_no_error`: the codes never occur.
-/
import SvelteElements.Pkg22CustomRenderers02Restrict

namespace SvelteElements.Pkg22CustomRenderers02

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.A11y (RendererModule)
open SvelteElements.Pkg22CustomRenderers01

/-! ## The allowed constructs -/

/-- The element forms that `bind:` is allowed on (renderer.restrict.allowed): components. -/
def isComponentForm : ElementForm → Bool
  | .component | .special .component | .special .self => true
  | _ => false

/-- The items of a start tag that renderer.restrict.allowed names: attributes and spreads,
    attachments, `use:`, `class:`, `style:` and `let:` directives, and `bind:` on components. -/
def allowedItem (f : ElementForm) : AttrItem → Bool
  | .directive d => match d.kind with
    | .use | .class_ | .style | .let_ => true
    | .bind => isComponentForm f
    | _ => false
  | _ => true

/-- The element forms that renderer.restrict.allowed names: regular elements, components,
    `<svelte:element>` and `<svelte:boundary>`, and the legacy forms `<svelte:component>`,
    `<svelte:self>` and `<svelte:fragment>` (Annex B). -/
def allowedForm : ElementForm → Bool
  | .regular | .component => true
  | .special .element | .special .boundary | .special .component | .special .self
  | .special .fragment => true
  | _ => false

/-- The constructs that renderer.restrict.allowed names: text, comments, expression tags, elements of
    the allowed forms with allowed items, every block, snippets, and every template tag other than
    the HTML tag. -/
def allowedNode : Node → Bool
  | .text _ | .comment _ | .expressionTag _ => true
  | .ifBlock _ | .eachBlock _ | .awaitBlock _ | .keyBlock _ | .snippetBlock _ => true
  | .renderTag _ | .constTag _ | .debugTag _ | .declarationTag _ => true
  | .htmlTag _ => false
  | .element e => allowedForm e.form && e.attributes.all (allowedItem e.form)

/-- A component of allowed constructs: every node of the template, at any depth, is allowed, and
    `<svelte:options>` has no `css` attribute. The scripts, the style sheet and the mode are not
    restricted. -/
structure AllowedComponent (c : Component) : Prop where
  css : optAttr c "css" = none
  nodes : ∀ n, Occurs n c.fragment → allowedNode n = true

/-- The allowed constructs are not restricted. -/
theorem allowed_not_restricted {c : Component} (h : AllowedComponent c) (s : Span) :
    ¬ Restricted c s := by
  have item : ∀ {e : Element} {d : Directive}, Occurs (.element e) c.fragment →
      AttrItem.directive d ∈ e.attributes → allowedItem e.form (.directive d) = true := by
    intro e d ho hd
    have := h.nodes _ ho
    simp only [allowedNode, Bool.and_eq_true, List.all_eq_true] at this
    exact this.2 _ hd
  intro hr
  cases hr with
  | bindElement ho hf hd hk =>
    have := item ho hd
    rcases hf with hf | hf <;> simp [allowedItem, hk, hf, isComponentForm] at this
  | transition ho hd hk =>
    have := item ho hd
    rcases hk with hk | hk | hk <;> simp [allowedItem, hk] at this
  | animate ho hd hk => have := item ho hd; simp [allowedItem, hk] at this
  | on ho hd hk => have := item ho hd; simp [allowedItem, hk] at this
  | special ho hf =>
    have := h.nodes _ ho
    rcases hf with hf | hf | hf | hf <;> simp [allowedNode, allowedForm, hf] at this
  | cssAttribute ha => rw [h.css] at ha; cases ha
  | html ho => have := h.nodes _ ho; simp [allowedNode] at this

/-! ## The rules for a custom renderer component and for a DOM component -/

section rules
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (base : List OptProp) (async : OptValue)
  (o : ROpt) (filename : String) (c : Component)

theorem not_ok_inc {s : Span} {d : XDiagnostic} (h : d = xdiag .incompatible_with_custom_renderer s) :
    Clean.ok d.code = false := by subst h; rfl

/-- The groups of rules that do not depend on whether the component is a custom renderer component. -/
theorem mem_rules_split (co : OptValue) (d : XDiagnostic) (hd : Clean.ok d.code = true) :
    d ∈ (ctxOf syn st jc co c).rules ↔
      d ∈ (ctxOf syn st jc co c).checkCompileOptions ∨
      d ∈ Clean.customElementDiags (ctxOf syn st jc co c) ∨
      d ∈ (ctxOf syn st jc co c).checkCustomElementProps ∨
      d ∈ (ctxOf syn st jc co c).checkTags ∨
      d ∈ (ctxOf syn st jc co c).checkStructure ++ (ctxOf syn st jc co c).checkPlacement ++
        (ctxOf syn st jc co c).checkAutoClosed ++ (ctxOf syn st jc co c).checkElements ++
        (ctxOf syn st jc co c).checkBindings ++ (ctxOf syn st jc co c).checkRuneUsage ++
        (ctxOf syn st jc co c).checkTypeScript ++ (ctxOf syn st jc co c).checkBidi ++
        (ctxOf syn st jc co c).checkIgnoreWords ++
        (ctxOf syn st jc co c).x.c.styles.flatMap (fun s => Css.sheetDiags s.sheet) := by
  have hdis : d ∉ Clean.disabledDiags (ctxOf syn st jc co c) := by
    unfold Clean.disabledDiags
    split
    · split
      · simp
      · rintro h
        rw [List.mem_singleton] at h
        subst h
        cases hd
    · simp
  have hcr : d ∉ (ctxOf syn st jc co c).checkCustomRenderer := by
    have key : ∀ x ∈ (ctxOf syn st jc co c).checkCustomRenderer, Clean.ok x.code = false := by
      unfold XCtx.checkCustomRenderer
      split
      · simp
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · split at hx
          · rw [List.mem_singleton] at hx; subst hx; rfl
          · cases hx
        · obtain ⟨v, _, hx⟩ := List.mem_flatMap.mp hx
          obtain ⟨n, _, hx⟩ := List.mem_flatMap.mp hx
          split at hx
          · rcases List.mem_append.mp hx with hx | hx
            · split at hx <;> first | (rw [List.mem_singleton] at hx; subst hx; rfl) | cases hx
            · obtain ⟨i, hi, hx⟩ := List.mem_filterMap.mp hx
              clear hi
              split at hx
              · rename_i dir
                cases hk : dir.kind <;> simp [hk, xdiag] at hx
                all_goals first
                  | (rw [← hx.2]; rfl)
                  | (rw [← hx]; rfl)
              · cases hx
          · cases hx
    intro h
    rw [key d h] at hd
    cases hd
  unfold XCtx.rules
  rw [Clean.checkOptionsAttributes_eq]
  simp only [List.mem_append, hdis, hcr, or_false]
  constructor
  · intro h; grind
  · intro h; grind

/-- The diagnostics of the tags do not depend on the renderer, except those of the HTML tag. -/
theorem mem_checkTags_co (co co' : OptValue)
    (hx : (ctxOf syn st jc co c).x = (ctxOf syn st jc co' c).x) (d : XDiagnostic)
    (hd : Clean.ok d.code = true) :
    d ∈ (ctxOf syn st jc co c).checkTags → d ∈ (ctxOf syn st jc co' c).checkTags := by
  unfold ctxOf at *
  dsimp only at hx
  unfold XCtx.checkTags
  rw [hx]
  have hrd := fun t => renderDiags_co (mkCtx syn st (CheckOptions.ofCompile co') c) jc co co' t
  have hdd := fun t => debugDiags_co (mkCtx syn st (CheckOptions.ofCompile co') c) jc co co' t
  intro h
  obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
  rcases List.mem_append.mp h with h | h
  · refine List.mem_append.mpr (.inl ?_)
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
    refine List.mem_flatMap.mpr ⟨n, hn, ?_⟩
    cases n with
    | renderTag t => simpa only [hrd] using h
    | debugTag t => simpa only [hdd] using h
    | htmlTag t =>
      dsimp only at h
      split at h
      · rw [List.mem_singleton] at h; subst h; cases hd
      · cases h
    | _ => exact h
  · exact List.mem_append.mpr (.inr h)

/-- **The rules other than those for custom renderers read the same for a custom renderer component
    and for the component without the option.** -/
theorem mem_rules_dom {m : RendererModule} (h : (rendererModuleOf syn o filename c).2 = .ok m)
    (d : XDiagnostic) (hd : Clean.ok d.code = true) :
    d ∈ (ctxOf syn st jc (compileOptions base async o filename) c).rules ↔
      d ∈ (ctxOf syn st jc (compileOptions base async (.value .undefined) filename) c).rules := by
  have hco := ofCompile_eq base async o filename (.value .undefined)
  have hx : (ctxOf syn st jc (compileOptions base async o filename) c).x =
      (ctxOf syn st jc (compileOptions base async (.value .undefined) filename) c).x := by
    unfold ctxOf; rw [hco]
  have h1 := checkCompileOptions_congr syn st jc base async o (.value .undefined) filename c
    (accepted_of_ok syn o filename c h) (.inl rfl)
    (by rw [resultDiags_ok syn o filename c h]; unfold resultDiags; simp [ROpt.at])
  have hce : (ctxOf syn st jc (compileOptions base async o filename) c).ceOption =
      (ctxOf syn st jc (compileOptions base async (.value .undefined) filename) c).ceOption := by
    unfold XCtx.ceOption
    simp only [ctxOf]
    rw [get_other base async o filename (.value .undefined) "customElement" (by decide)]
  have h2 : Clean.customElementDiags (ctxOf syn st jc (compileOptions base async o filename) c) =
      Clean.customElementDiags
        (ctxOf syn st jc (compileOptions base async (.value .undefined) filename) c) := by
    unfold Clean.customElementDiags
    rw [hce]
    unfold ctxOf
    rw [hco]
    rfl
  have h3 : (ctxOf syn st jc (compileOptions base async o filename) c).checkCustomElementProps =
      (ctxOf syn st jc (compileOptions base async (.value .undefined) filename) c).checkCustomElementProps := by
    unfold XCtx.checkCustomElementProps XCtx.isCustomElement
    rw [hce]
    unfold ctxOf
    rw [hco]
    rfl
  rw [mem_rules_split syn st jc c _ d hd, mem_rules_split syn st jc c _ d hd, h1, h2, h3]
  refine or_congr_right (or_congr_right (or_congr_right (or_congr ?_ ?_)))
  · exact ⟨mem_checkTags_co syn st jc c _ _ hx d hd, mem_checkTags_co syn st jc c _ _ hx.symm d hd⟩
  · unfold ctxOf
    rw [hco]
    rfl

/-- `checkAll` of a custom renderer component, for a code other than the two codes of custom
    renderers: the diagnostics of the component without the option, without the exempt codes. -/
theorem mem_checkAll_dom {r : String} (h : (rendererModuleOf syn o filename c).2 = .ok (.module r))
    (filtered : List String) (d : XDiagnostic) (hd : Clean.ok d.code = true) :
    d ∈ checkAll syn st jc (compileOptions base async o filename) filtered c ↔
      d ∈ checkAll syn st jc (compileOptions base async (.value .undefined) filename) filtered c ∧
        XCtx.rendererExempt d.code = false := by
  have hco := ofCompile_eq base async o filename (.value .undefined)
  have hr := mem_rules_dom syn st jc base async o filename c h d hd
  have hc1 : (ctxOf syn st jc (compileOptions base async o filename) c).isCustomRenderer = true :=
    isCustomRenderer_eq syn st jc base async o filename c h
  have hc2 : (ctxOf syn st jc (compileOptions base async (.value .undefined) filename)
      c).isCustomRenderer = false := by
    unfold XCtx.isCustomRenderer
    simp only [ctxOf, get_customRenderer]
    rfl
  unfold ctxOf at hr hc1 hc2
  unfold checkAll
  dsimp only
  rw [ite_eq_left hc1, ite_eq_right (by rw [hc2]; decide)]
  simp only [List.mem_filter, List.mem_append, hr]
  rw [hco]
  cases XCtx.rendererExempt d.code <;> simp

/-- The error of a disabled attribute (options.element.custom-renderer-disabled) does not occur when
    the option is enabled. -/
theorem no_disabled (co : OptValue) (filtered : List String)
    (h : optAttr c "customRenderer" = none ∨
      ((co.get "experimental").get "customRenderer").truthy = true) (s : Span) :
    xdiag .svelte_options_customrenderer_disabled s ∉ checkAll syn st jc co filtered c := by
  have no : ∀ {l : List XDiagnostic}, Clean.XClean l →
      ¬ xdiag .svelte_options_customrenderer_disabled s ∈ l := by
    intro l hl h; have := hl _ h; cases this
  have hdis : Clean.disabledDiags (ctxOf syn st jc co c) = [] := by
    unfold Clean.disabledDiags
    rw [ctxOf_optionsAttr]
    rcases h with h | h
    · rw [h]
    · have : (((ctxOf syn st jc co c).co.get "experimental").get "customRenderer").truthy = true := h
      rw [this]
      split <;> simp
  have hcss : ¬ xdiag .svelte_options_customrenderer_disabled s ∈
      (ctxOf syn st jc co c).x.c.styles.flatMap (fun s => Css.sheetDiags s.sheet) :=
    no (Clean.flatMap (fun _ => Clean.nodesDiags_clean _ _ _))
  have hinc : ∀ l : List XDiagnostic, (∀ x ∈ l, x.code = .ext .incompatible_with_custom_renderer ∨
      Clean.ok x.code = true) → ¬ xdiag .svelte_options_customrenderer_disabled s ∈ l := by
    intro l hl h
    rcases hl _ h with h | h <;> cases h
  have hrules : xdiag .svelte_options_customrenderer_disabled s ∉ (ctxOf syn st jc co c).rules := by
    have ht : xdiag .svelte_options_customrenderer_disabled s ∉ (ctxOf syn st jc co c).checkTags := by
      apply hinc
      have hrd : ∀ t, Clean.XClean ((ctxOf syn st jc co c).renderDiags t) := by
        intro t; unfold XCtx.renderDiags; xclean
      have hdd : ∀ t, Clean.XClean ((ctxOf syn st jc co c).debugDiags t) := by
        intro t; unfold XCtx.debugDiags; xclean
      unfold XCtx.checkTags
      intro x hx
      obtain ⟨v, _, hx⟩ := List.mem_flatMap.mp hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, _, hx⟩ := List.mem_flatMap.mp hx
        split at hx
        · exact .inr (hrd _ _ hx)
        · exact .inr (hdd _ _ hx)
        · exact .inr ((show Clean.XClean _ by xclean) _ hx)
        · exact .inr ((show Clean.XClean _ by xclean) _ hx)
        · split at hx
          · rw [List.mem_singleton] at hx; subst hx; exact .inl rfl
          · cases hx
        · cases hx
      · exact .inr ((show Clean.XClean _ by xclean) _ hx)
    have hc : xdiag .svelte_options_customrenderer_disabled s ∉
        (ctxOf syn st jc co c).checkCustomRenderer := by
      unfold XCtx.checkCustomRenderer
      intro hx
      split at hx
      · cases hx
      · rcases List.mem_append.mp hx with hx | hx
        · split at hx <;> simp [xdiag] at hx
        · obtain ⟨v, _, hx⟩ := List.mem_flatMap.mp hx
          obtain ⟨n, _, hx⟩ := List.mem_flatMap.mp hx
          split at hx
          · rcases List.mem_append.mp hx with hx | hx
            · split at hx <;> simp [xdiag] at hx
            · obtain ⟨i, _, hx⟩ := List.mem_filterMap.mp hx
              split at hx
              · dsimp only at hx
                split at hx <;> simp [xdiag] at hx
              · cases hx
          · cases hx
    unfold XCtx.rules
    rw [Clean.checkOptionsAttributes_eq, hdis]
    simp only [List.mem_append, List.append_nil, no (Clean.checkCompileOptions_clean _),
      no (Clean.customElementDiags_clean _), no (Clean.checkCustomElementProps_clean _),
      no (Clean.checkStructure_clean _), no (Clean.checkPlacement_clean _),
      no (Clean.checkAutoClosed_clean _), no (Clean.checkElements_clean _),
      no (Clean.checkBindings_clean _), no (Clean.checkRuneUsage_clean _),
      no (Clean.checkTypeScript_clean _), no (Clean.checkBidi_clean _),
      no (Clean.checkIgnoreWords_clean _), hcss, ht, hc, or_false, not_false_eq_true]
  have hbase : ¬ xdiag .svelte_options_customrenderer_disabled s ∈
      (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  unfold ctxOf at hrules
  unfold checkAll
  dsimp only
  split <;> simp [List.mem_filter, List.mem_append, hbase, hrules]

end rules

/-! ## The unified check -/

/-- The input of the unified check for the same component compiled without the option
    `experimental.customRenderer`, so as a DOM component (sec-custom-renderers-terms). -/
def asDom (u : UInput) (base : List OptProp) (async : OptValue) (filename : String) : UInput :=
  { u with compileOptions := compileOptions base async (.value .undefined) filename
           renderer := .unset }

/-- The diagnostics that sec-custom-renderer-relaxed-validation removes: the accessibility warnings
    (renderer.static.no-a11y), and the codes of renderer.static.no-placement,
    renderer.static.no-self-closing-warning, renderer.static.no-attribute-name-warnings and
    renderer.static.textarea. -/
def relaxed : UCode → Bool
  | .a11y _ => true
  | .ext .node_invalid_placement | .ext .node_invalid_placement_ssr => true
  | .ext .element_invalid_self_closing_tag => true
  | .base .attribute_avoid_is | .ext .attribute_invalid_property_name => true
  | .base .textarea_invalid_content => true
  | _ => false

/-- The two codes that only custom renderers have: `incompatible_with_custom_renderer`, and the error
    of a `customRenderer` attribute without the option (options.element.custom-renderer-disabled). -/
def rendererCode : UCode → Bool
  | .ext .incompatible_with_custom_renderer | .ext .svelte_options_customrenderer_disabled => true
  | _ => false

theorem relaxed_exempt (d : XDiagnostic) :
    relaxed (UDiag.ofX d).code = XCtx.rendererExempt d.code := by
  obtain ⟨k, s⟩ := d
  cases k with
  | base k => cases k <;> rfl
  | ext k => cases k <;> rfl

theorem rendererCode_ok (d : XDiagnostic) :
    rendererCode (UDiag.ofX d).code = !Clean.ok d.code := by
  obtain ⟨k, s⟩ := d
  cases k with
  | base k => cases k <;> rfl
  | ext k => cases k <;> rfl

section unified
variable {u : UInput} {base : List OptProp} {async : OptValue} {o : ROpt} {filename : String}
  {c : Component}

/-- The parts of the unified check. -/
theorem mem_unified (u : UInput) (c : Component) (d : UDiag) :
    d ∈ checkUnifiedFull u c ↔
      (∃ x ∈ checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
        u.compileOptions u.filtered c, UDiag.ofX x = d) ∨
      (∃ x ∈ A11y.a11yReported (fun d => !u.filtered.contains d.code.name)
        (A11y.a11yCheck (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
          (CheckOptions.ofCompile u.compileOptions) u.text.toJsText u.renderer c),
        UDiag.ofA11y x = d) ∨
      d ∈ ((componentDiags (u.ctx c) u.groups).map UDiag.ofE ++
        (componentCreationSpans (u.ctx c) u.side u.groups).map
          (fun s => (⟨.new .legacy_component_creation, s⟩ : UDiag))).filter
          (keepW (u.ctx c) u.filtered) ++
        (Rows.constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
          (CheckOptions.ofCompile u.compileOptions) c).map
          (fun s => (⟨.new .const_tag_invalid_reference, s⟩ : UDiag)) ++
        (tagInvalidSpans u.side.uni (u.ctx c)).map
          (fun s => (⟨.new .tag_invalid_name, s⟩ : UDiag)) := by
  unfold checkUnifiedFull checkUnified UInput.ctx
  dsimp only
  simp only [List.mem_append, List.mem_map (f := UDiag.ofX), List.mem_map (f := UDiag.ofA11y)]
  constructor
  · intro h; grind
  · intro h; grind

/-- The diagnostics of the unified check that come from neither `checkAll` nor the accessibility
    checks have no relaxed code and no code of custom renderers. -/
theorem other_code {l : List UDiag} {d : UDiag}
    (h : ∀ d ∈ l, (∃ k, d.code = .es k) ∨ ∃ k, d.code = .new k) (hd : d ∈ l) :
    relaxed d.code = false ∧ rendererCode d.code = false := by
  rcases h d hd with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [hk, relaxed, rendererCode]

/-- **renderer.static.no-a11y**: the compiler emits no accessibility warning for a custom renderer
    component, whatever its elements, text, mode, `svelte-ignore` comments and `warningFilter` are,
    and whether the option or the attribute selects the renderer. (A component has at most one
    `<svelte:options>`: options.element.duplicate.) -/
theorem no_a11y (hu : Input u base async o filename) (hone : c.options.length ≤ 1) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) :
    ∀ d ∈ checkUnifiedFull u c, ∀ k, d.code ≠ .a11y k := by
  intro d hd k hk
  rcases (mem_unified u c d).mp hd with ⟨x, _, rfl⟩ | ⟨x, hx, _⟩ | h
  · obtain ⟨kx, s⟩ := x
    cases kx <;> cases hk
  · unfold A11y.a11yReported A11y.a11yCheck at hx
    rw [hu.renderer, a11y_rendererModule_eq (uSyn u.groups u.syntax) o filename c hone hm] at hx
    simp [A11y.a11yWarnings] at hx
  · simp only [List.mem_append, List.mem_map, List.mem_filter] at h
    rcases h with (⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, _⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hk

/-- **The diagnostics of a custom renderer component, relative to the same component as a DOM
    component** (sec-custom-renderer-early-errors, sec-custom-renderer-relaxed-validation): for every
    code other than the two codes of custom renderers, a diagnostic is reported if and only if it is
    reported for the component compiled without the option and its code is not relaxed. Nothing else
    differs. -/
theorem custom_iff (hu : Input u base async o filename) (hone : c.options.length ≤ 1) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) (d : UDiag) (hd : rendererCode d.code = false) :
    d ∈ checkUnifiedFull u c ↔
      d ∈ checkUnifiedFull (asDom u base async filename) c ∧ relaxed d.code = false := by
  have hctx : (asDom u base async filename).ctx c = u.ctx c := by
    unfold UInput.ctx asDom
    dsimp only
    rw [hu.options, ofCompile_eq base async (.value .undefined) filename o]
  have hof : CheckOptions.ofCompile (asDom u base async filename).compileOptions =
      CheckOptions.ofCompile u.compileOptions := by
    rw [hu.options]; exact ofCompile_eq base async (.value .undefined) filename o
  rw [mem_unified u c d, mem_unified (asDom u base async filename) c d, hctx, hof]
  have hoth : ∀ d, d ∈ ((componentDiags (u.ctx c) u.groups).map UDiag.ofE ++
        (componentCreationSpans (u.ctx c) u.side u.groups).map
          (fun s => (⟨.new .legacy_component_creation, s⟩ : UDiag))).filter
          (keepW (u.ctx c) u.filtered) ++
        (Rows.constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
          (CheckOptions.ofCompile u.compileOptions) c).map
          (fun s => (⟨.new .const_tag_invalid_reference, s⟩ : UDiag)) ++
        (tagInvalidSpans u.side.uni (u.ctx c)).map
          (fun s => (⟨.new .tag_invalid_name, s⟩ : UDiag)) →
      relaxed d.code = false := by
    intro d h
    simp only [List.mem_append, List.mem_map, List.mem_filter] at h
    rcases h with (⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, _⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | h)
    · rw [rendererCode_ok] at hd
      rw [hu.options] at hx
      have := (mem_checkAll_dom _ _ _ base async o filename c hm u.filtered x (by simpa using hd)).mp hx
      exact ⟨.inl ⟨x, this.1, rfl⟩, by rw [relaxed_exempt]; exact this.2⟩
    · exact absurd rfl (no_a11y hu hone hm (UDiag.ofA11y x)
        ((mem_unified u c _).mpr (.inr (.inl ⟨x, hx, rfl⟩))) x.code)
    · exact ⟨.inr (.inr h), hoth d h⟩
  · rintro ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | h, hrel⟩
    · rw [rendererCode_ok] at hd
      rw [relaxed_exempt] at hrel
      refine .inl ⟨x, ?_, rfl⟩
      rw [hu.options]
      exact (mem_checkAll_dom _ _ _ base async o filename c hm u.filtered x (by simpa using hd)).mpr
        ⟨hx, hrel⟩
    · cases hrel
    · exact .inr (.inr h)

/-- The relaxed codes never occur in a custom renderer component. -/
theorem no_relaxed (hu : Input u base async o filename) (hone : c.options.length ≤ 1) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) :
    ∀ d ∈ checkUnifiedFull u c, relaxed d.code = false := by
  intro d hd
  cases hr : rendererCode d.code with
  | false => exact ((custom_iff hu hone hm d hr).mp hd).2
  | true =>
    unfold rendererCode at hr
    split at hr
    · rename_i hc; rw [hc]; rfl
    · rename_i hc; rw [hc]; rfl
    · cases hr

/-- **renderer.static.no-placement**: neither the error `node_invalid_placement` nor the warning
    `node_invalid_placement_ssr` is reported, whatever the elements, texts and expression tags of the
    template and their parents are. -/
theorem no_placement (hu : Input u base async o filename) (hone : c.options.length ≤ 1) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r)) :
    ∀ d ∈ checkUnifiedFull u c, d.code ≠ .ext .node_invalid_placement ∧
      d.code ≠ .ext .node_invalid_placement_ssr := by
  intro d hd
  have := no_relaxed hu hone hm d hd
  constructor <;> intro h <;> rw [h] at this <;> cases this

/-- **renderer.static.no-self-closing-warning**: `element_invalid_self_closing_tag` is not reported. -/
theorem no_self_closing_warning (hu : Input u base async o filename) (hone : c.options.length ≤ 1)
    {r : String} (hm : moduleOf u o filename c = .ok (.module r)) :
    ∀ d ∈ checkUnifiedFull u c, d.code ≠ .ext .element_invalid_self_closing_tag := by
  intro d hd h
  have := no_relaxed hu hone hm d hd
  rw [h] at this; cases this

/-- **renderer.static.no-attribute-name-warnings**: neither `attribute_avoid_is` nor
    `attribute_invalid_property_name` is reported. -/
theorem no_attribute_name_warnings (hu : Input u base async o filename)
    (hone : c.options.length ≤ 1) {r : String} (hm : moduleOf u o filename c = .ok (.module r)) :
    ∀ d ∈ checkUnifiedFull u c, d.code ≠ .base .attribute_avoid_is ∧
      d.code ≠ .ext .attribute_invalid_property_name := by
  intro d hd
  have := no_relaxed hu hone hm d hd
  constructor <;> intro h <;> rw [h] at this <;> cases this

/-- **renderer.static.textarea**, the error: `textarea_invalid_content` is not reported, whatever
    attributes and children a `textarea` has. -/
theorem textarea_no_error (hu : Input u base async o filename) (hone : c.options.length ≤ 1)
    {r : String} (hm : moduleOf u o filename c = .ok (.module r)) :
    ∀ d ∈ checkUnifiedFull u c, d.code ≠ .base .textarea_invalid_content := by
  intro d hd h
  have := no_relaxed hu hone hm d hd
  rw [h] at this; cases this

/-- The mode of a component does not depend on the renderer (sec-determinecomponentmode), so legacy
    mode remains available in a custom renderer component. -/
theorem same_mode (hu : Input u base async o filename) :
    (u.ctx c).mode = ((asDom u base async filename).ctx c).mode := by
  unfold UInput.ctx asDom
  dsimp only
  rw [hu.options, ofCompile_eq base async o filename (.value .undefined)]

/-- **renderer.restrict.allowed**: a component whose template has only the constructs of the list
    (`AllowedComponent`), in runes mode or in legacy mode, is accepted as a custom renderer component
    if it is accepted as a DOM component, relaxed codes and the error of the attribute without the
    option aside: the compiler reports no error. The option is truthy, or the option selects the
    renderer (the empty String is implementation-defined, Annex E). -/
theorem accepted (hu : Input u base async o filename) (hone : c.options.length ≤ 1) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r))
    (hen : optAttr c "customRenderer" = none ∨ (o.at filename).truthy = true)
    (hall : AllowedComponent c)
    (hdom : ∀ d ∈ checkUnifiedFull (asDom u base async filename) c, d.severity = .error →
      relaxed d.code = true ∨ d.code = .ext .svelte_options_customrenderer_disabled) :
    ∀ d ∈ checkUnifiedFull u c, d.severity ≠ .error := by
  intro d hd hs
  obtain ⟨k, s⟩ := d
  cases hr : rendererCode k with
  | false =>
    have := (custom_iff hu hone hm ⟨k, s⟩ hr).mp hd
    rcases hdom _ this.1 hs with h | h
    · rw [this.2] at h; cases h
    · dsimp only at h; rw [h] at hr; cases hr
  | true =>
    unfold rendererCode at hr
    split at hr
    · exact allowed_not_restricted hall s ((incompatible_iff hu hm s).mp hd).2
    · refine no_disabled _ _ _ c u.compileOptions u.filtered ?_ s ((unified_ext_iff u c _ s).mp hd)
      rwa [hu.options, get_customRenderer]
    · cases hr

/-- **renderer.restrict.allowed**, in terms of the restrictions: a custom renderer component that is
    accepted as a DOM component is rejected exactly when it has a restricted construct, so nothing
    else is an error in custom renderer components. -/
theorem rejected_iff (hu : Input u base async o filename) (hone : c.options.length ≤ 1) {r : String}
    (hm : moduleOf u o filename c = .ok (.module r))
    (hen : optAttr c "customRenderer" = none ∨ (o.at filename).truthy = true)
    (hdom : ∀ d ∈ checkUnifiedFull (asDom u base async filename) c, d.severity = .error →
      relaxed d.code = true ∨ d.code = .ext .svelte_options_customrenderer_disabled) :
    (∃ d ∈ checkUnifiedFull u c, d.severity = .error) ↔ ∃ s, Restricted c s := by
  constructor
  · rintro ⟨⟨k, s⟩, hd, hs⟩
    cases hr : rendererCode k with
    | false =>
      have := (custom_iff hu hone hm ⟨k, s⟩ hr).mp hd
      rcases hdom _ this.1 hs with h | h
      · rw [this.2] at h; cases h
      · dsimp only at h; rw [h] at hr; cases hr
    | true =>
      unfold rendererCode at hr
      split at hr
      · exact ⟨s, ((incompatible_iff hu hm s).mp hd).2⟩
      · refine absurd ((unified_ext_iff u c _ s).mp hd) (no_disabled _ _ _ c _ _ ?_ s)
        rwa [hu.options, get_customRenderer]
      · cases hr
  · rintro ⟨s, h⟩
    obtain ⟨d, hd, _, _, hs⟩ := restricted_error hu hm h
    exact ⟨d, hd, hs⟩

end unified

end SvelteElements.Pkg22CustomRenderers02
