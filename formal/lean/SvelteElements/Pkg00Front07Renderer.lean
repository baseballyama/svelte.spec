/-
  Annex D.12 (SvelteElements), package "00-front-07": the custom renderers profile
  (conformance.profile.custom-renderers, conformance.profile.custom-renderers.gated).
-/
import SvelteElements.Pkg00Front07Ce

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.A11y (RendererModule)
open SvelteElements.Pkg22CustomRenderers01
open SvelteElements.Pkg22CustomRenderers02 (Restricted unified_ext_iff no_disabled mem_rules_dom
  checkAll_incompatible_iff AllowedComponent allowed_not_restricted Clean.ok Clean.disabledDiags
  Clean.checkOptionsAttributes_eq)

section
variable (u : UInput) (c : Component)

theorem disabled_other (s : Span) :
    isAwaitDiag ⟨.ext .svelte_options_customrenderer_disabled, s⟩ = false :=
  (by decide +kernel : awaitCodes.contains
    (UCode.ext .svelte_options_customrenderer_disabled).name = false)

theorem incompatible_other (s : Span) :
    isAwaitDiag ⟨.ext .incompatible_with_custom_renderer, s⟩ = false :=
  (by decide +kernel : awaitCodes.contains
    (UCode.ext .incompatible_with_custom_renderer).name = false)

theorem disabled_mem_iff (s : Span) :
    (⟨.ext .svelte_options_customrenderer_disabled, s⟩ : UDiag) ∈ (compile u c).diagnostics ↔
      xdiag .svelte_options_customrenderer_disabled s ∈ checkAll (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c := by
  unfold compile
  dsimp only
  rw [checkAsync_other _ _ _ (disabled_other s), unified_ext_iff]

/-- **conformance.profile.custom-renderers.gated**: a component whose `<svelte:options>` has the
    attribute `customRenderer`, with any value, is rejected with
    `svelte_options_customrenderer_disabled` at the attribute if and only if the option
    `experimental.customRenderer` does not enable the profile (it is missing, `undefined`, or another
    value that is not truthy; every other option is arbitrary). -/
theorem renderer_disabled_iff {a : Attribute} (ha : optAttr c "customRenderer" = some a) :
    (⟨.ext .svelte_options_customrenderer_disabled, a.span⟩ : UDiag) ∈ (compile u c).diagnostics ↔
      ((u.compileOptions.get "experimental").get "customRenderer").truthy = false := by
  rw [disabled_mem_iff]
  constructor
  · intro h
    cases ht : ((u.compileOptions.get "experimental").get "customRenderer").truthy with
    | false => rfl
    | true => exact absurd h (no_disabled _ _ _ _ _ _ (.inr ht) _)
  · intro ht
    refine (mem_checkAll_error _ _ _ _ _ _ rfl).mpr ⟨.inr ?_, fun _ => rfl⟩
    have : xdiag .svelte_options_customrenderer_disabled a.span ∈
        (rulesCtx u c).checkOptionsAttributes := by
      rw [Clean.checkOptionsAttributes_eq, List.mem_append]
      refine .inr ?_
      unfold Clean.disabledDiags
      have h1 : (rulesCtx u c).optionsAttr "customRenderer" = some a := ha
      have h2 : (((rulesCtx u c).co.get "experimental").get "customRenderer").truthy = false := ht
      rw [h1]
      dsimp only
      rw [h2]
      exact List.mem_singleton_self _
    unfold XCtx.rules
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr this)))))))))))))

/-- The component is rejected (conformance.profile.custom-renderers.gated). -/
theorem renderer_gated {a : Attribute} (ha : optAttr c "customRenderer" = some a)
    (ho : ((u.compileOptions.get "experimental").get "customRenderer").truthy = false) :
    RejectedWith u c "svelte_options_customrenderer_disabled" a.span ∧ ¬Accepted u c := by
  have h : RejectedWith u c "svelte_options_customrenderer_disabled" a.span :=
    ⟨_, (renderer_disabled_iff u c ha).mpr ho, rfl,
      (by decide +kernel : (UCode.ext .svelte_options_customrenderer_disabled).name =
        "svelte_options_customrenderer_disabled"), rfl⟩
  exact ⟨h, h.not_accepted⟩

end

/-! ## The errors that `checkAll` does not give -/

/-- The errors of the check other than those of `checkAll` (the rules over the syntax trees, the
    references to const tags, the tag names, and the rules for `await`). -/
def Rest (u : UInput) (c : Component) (d : UDiag) : Prop :=
  (((∃ x ∈ Es.componentDiags (u.ctx c) u.groups, UDiag.ofE x = d) ∨
      (∃ s ∈ Rows.constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c, (⟨.new .const_tag_invalid_reference, s⟩ : UDiag) = d) ∨
      (∃ s ∈ tagInvalidSpans u.side.uni (u.ctx c), (⟨.new .tag_invalid_name, s⟩ : UDiag) = d)) ∧
    isAwaitDiag d = false) ∨
  d ∈ awaitDiags (asyncOption u.compileOptions) (decide ((u.ctx c).mode = .legacy))
    (runesOf (u.ctx c)) (srcsOf u c)

theorem mem_compile_error (u : UInput) (c : Component) {d : UDiag} (hd : d.severity = .error) :
    d ∈ (compile u c).diagnostics ↔
      (∃ x ∈ checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
        u.compileOptions u.filtered c, UDiag.ofX x = d ∧ isAwaitDiag d = false) ∨ Rest u c d := by
  unfold compile Rest
  dsimp only
  rw [mem_checkAsync, mem_full_error u c hd, or_and_right, or_assoc]
  refine or_congr_left ?_
  constructor
  · rintro ⟨⟨x, h1, h2⟩, h3⟩; exact ⟨x, h1, h2, h3⟩
  · rintro ⟨x, h1, h2, h3⟩; exact ⟨⟨x, h1, h2⟩, h3⟩

/-! ## With the option -/

section
variable {u : UInput} (c : Component) {base : List OptProp} {async : OptValue} {o : ROpt}
  {filename : String}

/-- The input without the option. -/
def without (u : UInput) (base : List OptProp) (async : OptValue) (filename : String) : UInput :=
  withCo u (compileOptions base async (.value .undefined) filename)

theorem ok_false {k : XCode} (h : Clean.ok (.ext k) = false) :
    k = .svelte_options_customrenderer_disabled ∨ k = .incompatible_with_custom_renderer := by
  cases k <;> first | exact .inl rfl | exact .inr rfl | cases h

/-- The errors of `checkAll` of a component whose renderer module is `m`, for the codes other than the
    two of custom renderers. -/
theorem checkAll_without (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (filtered : List String)
    {m : RendererModule} (h : (rendererModuleOf syn o filename c).2 = .ok m) {d : XDiagnostic}
    (hd : d.severity = .error) (hok : Clean.ok d.code = true) :
    d ∈ checkAll syn st jc (compileOptions base async o filename) filtered c ↔
      d ∈ checkAll syn st jc (compileOptions base async (.value .undefined) filename) filtered c ∧
        (isCustom m = true → XCtx.rendererExempt d.code = false) := by
  have hco := ofCompile_eq base async o filename (.value .undefined)
  have hr := mem_rules_dom syn st jc base async o filename c h d hok
  have hc1 := isCustomRenderer_eq syn st jc base async o filename c h
  have hc2 : (ctxOf syn st jc (compileOptions base async (.value .undefined) filename)
      c).isCustomRenderer = false := by
    unfold XCtx.isCustomRenderer
    simp only [ctxOf, get_customRenderer]
    rfl
  rw [mem_checkAll_error _ _ _ _ _ _ hd, mem_checkAll_error _ _ _ _ _ _ hd, hco]
  have e1 : (Pkg19CustomElements02.xctx syn st jc (compileOptions base async o filename) c) =
    ctxOf syn st jc (compileOptions base async o filename) c := rfl
  have e2 : (Pkg19CustomElements02.xctx syn st jc (compileOptions base async (.value .undefined)
    filename) c) = ctxOf syn st jc (compileOptions base async (.value .undefined) filename) c := rfl
  rw [e1, e2, hc1, hc2, hr]
  simp

/-- **conformance.profile.custom-renderers**: with the option enabled (`rendererModuleOf` gives the
    renderer module `m`; for a component with the attribute this is the value of the attribute, for
    every accepted option, `select_attribute`), the component is accepted if and only if it has no
    construct that sec-custom-renderer-early-errors restricts, when `m` is the module of a custom
    renderer, and every error of the same component without the option is
    `svelte_options_customrenderer_disabled`, or, when `m` is the module of a custom renderer, one that
    a custom renderer component is exempt from. So the attribute itself is accepted, and enabling the
    option adds no other error. -/
theorem renderer_accepted_iff {m : RendererModule}
    (hu : u.compileOptions = compileOptions base async o filename)
    (hm : (rendererModuleOf (uSyn u.groups u.syntax) o filename c).2 = .ok m)
    (ht : optAttr c "customRenderer" = none ∨ (o.at filename).truthy = true) :
    Accepted u c ↔
      (isCustom m = true → ∀ s, ¬Restricted c s) ∧
      ∀ d ∈ (compile (without u base async filename) c).diagnostics, d.severity = .error →
        d.code = .ext .svelte_options_customrenderer_disabled ∨
        (isCustom m = true ∧ ∃ x, UDiag.ofX x = d ∧ XCtx.rendererExempt x.code = true) := by
  have hrest : ∀ d, Rest (without u base async filename) c d ↔ Rest u c d := by
    intro d
    have hco := ofCompile_eq base async o filename (.value .undefined)
    have hctx : (without u base async filename).ctx c = u.ctx c := by
      unfold without withCo UInput.ctx
      dsimp only
      rw [hu, hco]
    have ha : asyncOption (without u base async filename).compileOptions =
        asyncOption u.compileOptions := by
      unfold asyncOption without withCo
      dsimp only
      rw [hu, get_async, get_async]
    have ho : CheckOptions.ofCompile (without u base async filename).compileOptions =
        CheckOptions.ofCompile u.compileOptions := by
      unfold without withCo
      dsimp only
      rw [hu, hco]
    unfold Rest srcsOf
    rw [hctx, ha, ho]
    exact Iff.rfl
  rw [accepted_iff_no_error]
  constructor
  · intro h
    constructor
    · intro hc s hr
      refine h ⟨.ext .incompatible_with_custom_renderer, s⟩ ?_ rfl
      refine (mem_compile_error u c rfl).mpr (.inl ⟨xdiag .incompatible_with_custom_renderer s, ?_,
        rfl, incompatible_other s⟩)
      rw [hu]
      refine (checkAll_incompatible_iff _ _ _ _ _ _ _).mpr ⟨?_, hr⟩
      rw [isCustomRenderer_eq _ _ _ base async o filename c hm]; exact hc
    · intro d hd he
      rcases (mem_compile_error _ c he).mp hd with ⟨x, hx, rfl, hw⟩ | hr
      · cases hok : Clean.ok x.code with
        | false =>
          obtain ⟨k, s⟩ := x
          cases k with
          | base k => cases hok
          | ext k =>
            rcases ok_false hok with rfl | rfl
            · exact .inl rfl
            · have := ((checkAll_incompatible_iff _ _ _ _ _ _ _).mp hx).1
              unfold XCtx.isCustomRenderer at this
              simp only [ctxOf, without, withCo, get_customRenderer] at this
              cases this
        | true =>
          have he' : x.severity = .error := by rw [← UDiag.severity_ofX]; exact he
          refine .inr ?_
          have hex : ¬(isCustom m = true → XCtx.rendererExempt x.code = false) := by
            intro hn
            refine h _ ((mem_compile_error u c he).mpr (.inl ⟨x, ?_, rfl, hw⟩)) he
            rw [hu]
            exact (checkAll_without c _ _ _ _ hm he' hok).mpr ⟨hx, hn⟩
          simp only [Classical.not_imp, Bool.not_eq_false] at hex
          exact ⟨hex.1, x, rfl, hex.2⟩
      · exact absurd he (h d ((mem_compile_error u c he).mpr (.inr ((hrest d).mp hr))))
  · rintro ⟨h1, h2⟩ d hd he
    rcases (mem_compile_error _ c he).mp hd with ⟨x, hx, rfl, hw⟩ | hr
    · rw [hu] at hx
      cases hok : Clean.ok x.code with
      | false =>
        obtain ⟨k, s⟩ := x
        cases k with
        | base k => cases hok
        | ext k =>
          rcases ok_false hok with rfl | rfl
          · refine no_disabled _ _ _ _ _ _ ?_ _ hx
            rw [get_customRenderer]; exact ht
          · have := (checkAll_incompatible_iff _ _ _ _ _ _ _).mp hx
            rw [isCustomRenderer_eq _ _ _ base async o filename c hm] at this
            exact h1 this.1 _ this.2
      | true =>
        have he' : x.severity = .error := by rw [← UDiag.severity_ofX]; exact he
        obtain ⟨hx', hn⟩ := (checkAll_without c _ _ _ _ hm he' hok).mp hx
        rcases h2 _ ((mem_compile_error _ c he).mpr (.inl ⟨x, hx', rfl, hw⟩)) he with h | ⟨hc, x', h, h'⟩
        · obtain ⟨k, s⟩ := x
          cases k <;> simp only [UDiag.ofX] at h <;> cases h
          cases hok
        · have hxx : x'.code = x.code := by
            obtain ⟨k, s⟩ := x
            obtain ⟨k', s'⟩ := x'
            cases k <;> cases k' <;> simp only [UDiag.ofX] at h <;> cases h <;> rfl
          rw [hxx, hn hc] at h'
          cases h'
    · have hr' := (hrest d).mpr hr
      rcases h2 _ ((mem_compile_error _ c he).mpr (.inr hr')) he with h | ⟨hc, x', rfl, h'⟩
      · rcases hr with ⟨⟨x, _, rfl⟩ | ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩, _⟩ | hr
        · cases h
        · cases h
        · cases h
        · unfold awaitDiags at hr
          split at hr
          · rw [List.mem_append] at hr
            rcases hr with hr | hr
            · split at hr
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; cases h
              · cases hr
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; cases h
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; cases h
      · obtain ⟨k, s⟩ := x'
        rcases hr with ⟨⟨x, _, h⟩ | ⟨s, _, h⟩ | ⟨s, _, h⟩, _⟩ | hr
        · cases k <;> cases h
        · cases k <;> cases h
        · cases k <;> cases h
        · unfold awaitDiags at hr
          have hbad : ∀ k' s', UDiag.ofX ⟨k, s⟩ = ⟨.base k', s'⟩ → k = .base k' := by
            intro k' s' h; cases k <;> cases h; rfl
          split at hr
          · rw [List.mem_append] at hr
            rcases hr with hr | hr
            · split at hr
              · obtain ⟨_, _, h⟩ := List.mem_map.mp hr; rw [hbad _ _ h.symm] at h'; cases h'
              · cases hr
            · obtain ⟨_, _, h⟩ := List.mem_map.mp hr; rw [hbad _ _ h.symm] at h'; cases h'
          · obtain ⟨_, _, h⟩ := List.mem_map.mp hr; rw [hbad _ _ h.symm] at h'; cases h'

/-- **conformance.profile.custom-renderers**, for a component that uses the constructs of
    renderer.restrict.allowed only and whose attribute names a renderer module: it is accepted with
    every option that enables the profile exactly when, without the option, nothing is wrong but the
    attribute itself and what a custom renderer component is exempt from. -/
theorem renderer_attribute_accepted {a : Attribute} {r : String}
    (hu : u.compileOptions = compileOptions base async o filename)
    (hd : (o.at filename).truthy = true)
    (hacc : Pkg22CustomRenderers01.Accepted (o.at filename))
    (ha : optAttr c "customRenderer" = some a)
    (hv : attrModule (uSyn u.groups u.syntax) a = .ok (.module r)) (hal : AllowedComponent c) :
    Accepted u c ↔
      ∀ d ∈ (compile (without u base async filename) c).diagnostics, d.severity = .error →
        d.code = .ext .svelte_options_customrenderer_disabled ∨
        ∃ x, UDiag.ofX x = d ∧ XCtx.rendererExempt x.code = true := by
  have hdef : (o.at filename).isDefined = true := by
    cases hv : o.at filename <;> simp_all [OptValue.truthy, OptValue.isDefined]
  have hm : (rendererModuleOf (uSyn u.groups u.syntax) o filename c).2 = .ok (.module r) := by
    rw [select_attribute _ o filename c a hdef hacc ha]; exact hv
  rw [renderer_accepted_iff c hu hm (.inr hd)]
  simp only [isCustom, true_and]
  exact and_iff_right fun _ s => allowed_not_restricted hal s

end

end SvelteElements.Pkg00Front07
