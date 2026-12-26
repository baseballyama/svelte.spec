/-
  Annex D.12 (SvelteElements), package 01-source-text-09: the requirements of
  sec-svelte-options-early-errors and sec-svelte-options-warnings, stated for `diagnostics`: every early
  error and warning that the compiler (`Pkg00Front07.compile`) reports for a component and its
  compile options, for every component, all options and all answers of the oracles. The
  subcommand `pkg-01-source-text-09` runs `diagnostics` and `optionsError`.

  * options.element.duplicate, options.element.placement, options.element.content: `duplicate`,
    `duplicate_iff`, `placement_iff`, `content_iff`; the source text is in
    `SvelteStatic/Pkg01SourceText09Source.lean`
  * options.element.attribute-kind, options.element.unknown-attribute, options.element.tag:
    `attribute_kind_iff`, `unknown_attribute_iff`, `tag_iff`
  * options.element.boolean, options.element.namespace-value, options.element.css-value,
    options.element.custom-renderer-value: `boolean_iff`, `namespace_value_iff`, `css_value_iff`,
    `renderer_value_iff`
  * options.element.custom-renderer-disabled: `renderer_disabled_iff`, `not_set_iff`
  * options.element.accessors-runes, options.element.immutable-runes: `accessors_iff`,
    `immutable_iff`
  * options.element.missing-custom-element: `missing_custom_element_iff`,
    `missing_custom_element_null`
  * options.element.check-order: `SvelteStatic.Pkg01SourceText09.check_order`, `first_reported`,
    `optionsError_order`, `optionsError_some`, `optionsError_none`
-/
import SvelteStatic.Pkg01SourceText09
import SvelteStatic.Pkg16SpecialElements01Order
import SvelteStatic.Pkg11Bindings02Clean
import SvelteStatic.Pkg91AnnexBLegacy03
import SvelteElements.Pkg00Front07Renderer

namespace SvelteElements.Pkg01SourceText09

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg01SourceText09
open SvelteStatic.Pkg16SpecialElements01 (OptionsAt MoreThanOneOptions ElemAt DistinctSpans
  validateRootOnly)
open SvelteElements.Pkg00Front07 (compile rulesCtx Accepted RejectedWith)
open SvelteElements.Pkg22CustomRenderers01 (optAttr)

section
variable (u : UInput) (c : Component)

/-- The effective `customElement` compile option (sec-resolvecomponentoptions step 6): `false` when it
    is absent, a Boolean, or the Boolean that a function returns; `none` for every other value, which
    is the error `options_invalid_value`. -/
def effectiveOption (co : OptValue) : Option Bool :=
  match co.get "customElement" with
  | .undefined => some false
  | .bool b => some b
  | .function (.bool b) => some b
  | _ => none

/-- The code `options_missing_custom_element` (options.element.missing-custom-element). -/
def missing : UCode := .ext .options_missing_custom_element

/-- options.element.missing-custom-element: a warning at each `customElement` attribute of
    `<svelte:options>` that ReadCustomElementOption accepts, when the effective option is `false`. -/
def missingDiags : List UDiag :=
  if effectiveOption u.compileOptions = some false then
    c.options.flatMap fun e => e.attributes.filterMap fun
      | .attribute a =>
        if a.name = "customElement" then match (rulesCtx u c).readCustomElement a with
          | .ok _ => some ⟨missing, a.span⟩
          | .error _ => none
        else none
      | _ => none
  else []

/-- The diagnostics of a component: those of `compile`, with `options_missing_custom_element` computed
    by `missingDiags`. (`XCtx.ceOption`, which `compile` uses for this warning, compares values of
    options with the derived equality test of `OptValue`, a `partial` function about which nothing can
    be proved.) A `svelte-ignore` comment of a script that covers the place and `warningFilter` drop
    the warning, as every other one. -/
def diagnostics : List UDiag :=
  (compile u c).diagnostics.filter (fun d => decide (d.code ≠ missing)) ++
    (missingDiags u c).filter (fun d => !u.filtered.contains missing.name &&
      !((u.ctx c).scriptIgnoreCodes d.span).contains missing.name)

/-- The compiler reports the code `k` at the source position `sp`. -/
def Reports (k : UCode) (sp : Span) : Prop := (⟨k, sp⟩ : UDiag) ∈ diagnostics u c

theorem missingDiags_code {d : UDiag} (h : d ∈ missingDiags u c) : d.code = missing := by
  unfold missingDiags at h
  split at h
  · obtain ⟨e, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨it, _, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h
      · split at h <;> cases h; rfl
      · cases h
    · cases h
  · cases h

/-- For every other code, the diagnostics are those of `compile`. -/
theorem reports_iff {k : UCode} (hk : k ≠ missing) (sp : Span) :
    Reports u c k sp ↔ (⟨k, sp⟩ : UDiag) ∈ (compile u c).diagnostics := by
  unfold Reports diagnostics
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact absurd (missingDiags_code u c h.1) hk
  · exact fun h => .inl ⟨h, by simpa using hk⟩

/-- A reported error rejects the component (sec-diagnostic-codes). -/
theorem Reports.rejected {u : UInput} {c : Component} {k : UCode} {sp : Span} (h : Reports u c k sp)
    (hs : k.severity = .error) : RejectedWith u c k.name sp ∧ ¬Accepted u c := by
  have hk : k ≠ missing := by rintro rfl; cases hs
  have h : RejectedWith u c k.name sp := ⟨_, (reports_iff u c hk sp).mp h, hs, rfl, rfl⟩
  exact ⟨h, h.not_accepted⟩

/-- An error of `check` is reported exactly when `check` reports it. -/
theorem base_iff {k : Code} (hs : k.severity = .error) (ht : k ≠ .textarea_invalid_content)
    (ha : awaitCodes.contains (UCode.base k).name = false) (sp : Span) :
    Reports u c (.base k) sp ↔ diag k sp ∈ check (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c := by
  rw [reports_iff u c (by unfold missing; simp)]
  unfold compile
  dsimp only
  rw [checkAsync_other u c ⟨.base k, sp⟩ ha, SvelteStatic.Pkg11Bindings02.mem_unified_iff u c k sp hs ht]

/-! ## The attributes -/

theorem watched_facts {k : Code} (hw : watched k = true) : k.severity = .error ∧
    k ≠ .textarea_invalid_content ∧ awaitCodes.contains (UCode.base k).name = false := by
  cases k <;> first | (cases hw; done) | exact ⟨rfl, by decide, by decide +kernel⟩

/-- **The attributes of `<svelte:options>`** (sec-svelte-options-early-errors): each of the four
    codes is reported exactly at the items of the start tag that have the error. -/
theorem attr_iff {k : Code} (hw : watched k = true) (sp : Span) :
    Reports u c (.base k) sp ↔ ∃ e ∈ c.options, ∃ it ∈ e.attributes,
      ItemError (rulesCtx u c) it (.base k) ∧ itemSpan it = sp := by
  obtain ⟨h1, h2, h3⟩ := watched_facts hw
  rw [base_iff u c h1 h2 h3 sp, mem_check_iff _ _ _ _ _ hw]
  exact mem_checkOptionsElement_iff (rulesCtx u c) (diag k sp) hw

/-- **options.element.attribute-kind**: `svelte_options_invalid_attribute` is reported exactly at the
    directives, spread attributes and attachments of the start tag. -/
theorem attribute_kind_iff (sp : Span) :
    Reports u c (.base .svelte_options_invalid_attribute) sp ↔ ∃ e ∈ c.options,
      (∃ d, AttrItem.directive d ∈ e.attributes ∧ d.span = sp) ∨
      (∃ x, AttrItem.spread x sp ∈ e.attributes) ∨ ∃ x, AttrItem.attach x sp ∈ e.attributes := by
  rw [attr_iff u c rfl]
  refine exists_congr fun e => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨it, hi, h, rfl⟩
    cases h with
    | directive d => exact .inl ⟨d, hi, rfl⟩
    | spread x s => exact .inr (.inl ⟨x, hi⟩)
    | attach x s => exact .inr (.inr ⟨x, hi⟩)
  · rintro (⟨d, h, rfl⟩ | ⟨x, h⟩ | ⟨x, h⟩)
    · exact ⟨_, h, .directive d, rfl⟩
    · exact ⟨_, h, .spread x sp, rfl⟩
    · exact ⟨_, h, .attach x sp, rfl⟩

/-- **options.element.unknown-attribute**: `svelte_options_unknown_attribute` is reported exactly at
    the attributes whose name is none of the nine names. -/
theorem unknown_attribute_iff (sp : Span) :
    Reports u c (.base .svelte_options_unknown_attribute) sp ↔ ∃ e ∈ c.options, ∃ a,
      AttrItem.attribute a ∈ e.attributes ∧ a.name ∉ optionNames ∧ a.span = sp := by
  rw [attr_iff u c rfl]
  refine exists_congr fun e => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨it, hi, h, rfl⟩
    cases h with
    | unknown h => exact ⟨_, hi, h, rfl⟩
  · rintro ⟨a, h, hn, rfl⟩; exact ⟨_, h, .unknown hn, rfl⟩

/-- **options.element.tag**: `svelte_options_deprecated_tag` is reported exactly at the attributes
    named `tag`, whatever their value. -/
theorem tag_iff (sp : Span) :
    Reports u c (.base .svelte_options_deprecated_tag) sp ↔ ∃ e ∈ c.options, ∃ a,
      AttrItem.attribute a ∈ e.attributes ∧ a.name = "tag" ∧ a.span = sp := by
  rw [attr_iff u c rfl]
  refine exists_congr fun e => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨it, hi, h, rfl⟩
    cases h with
    | tag h => exact ⟨_, hi, h, rfl⟩
  · rintro ⟨a, h, hn, rfl⟩; exact ⟨_, h, .tag hn, rfl⟩

/-- Different items of the start tags of `<svelte:options>` elements are at different positions, as in
    every abstract syntax that comes from a source text. An error is reported at a position, so a
    statement about one attribute needs this for its "only if" half. -/
def DistinctItems (c : Component) : Prop :=
  ∀ e ∈ c.options, ∀ e' ∈ c.options, ∀ it ∈ e.attributes, ∀ it' ∈ e'.attributes,
    itemSpan it = itemSpan it' → it = it'

/-- `svelte_options_invalid_attribute_value` for one attribute: it is reported at the attribute
    exactly when the attribute has the error. -/
theorem invalid_value_iff (hd : DistinctItems c) {e : Element} (he : e ∈ c.options) {a : Attribute}
    (ha : AttrItem.attribute a ∈ e.attributes) :
    Reports u c (.base .svelte_options_invalid_attribute_value) a.span ↔
      ItemError (rulesCtx u c) (.attribute a) (.base .svelte_options_invalid_attribute_value) := by
  rw [attr_iff u c rfl]
  constructor
  · rintro ⟨e', he', it, hi, h, hs⟩
    rw [hd e he e' he' _ ha it hi hs.symm]; exact h
  · exact fun h => ⟨e, he, _, ha, h, rfl⟩

/-- **options.element.boolean**: for a `runes`, `immutable`, `accessors` or `preserveWhitespace`
    attribute, `svelte_options_invalid_attribute_value` is reported at the attribute exactly when
    its StaticOptionValue is not a Boolean. -/
theorem boolean_iff (hd : DistinctItems c) {e : Element} (he : e ∈ c.options) {a : Attribute}
    (ha : AttrItem.attribute a ∈ e.attributes) (hn : a.name ∈ booleanNames) :
    Reports u c (.base .svelte_options_invalid_attribute_value) a.span ↔
      ∃ l, StaticValue (uSyn u.groups u.syntax) a.value l ∧ ∀ b, l ≠ .boolean b := by
  rw [invalid_value_iff u c hd he ha]
  constructor
  · intro h
    cases h with
    | boolean _ h1 h2 => exact ⟨_, h1, h2⟩
    | «namespace» h | css h | renderer h => simp [h, booleanNames] at hn
  · rintro ⟨l, h1, h2⟩; exact .boolean hn h1 h2

/-- **options.element.namespace-value**: for a `namespace` attribute,
    `svelte_options_invalid_attribute_value` is reported at the attribute exactly when its
    StaticOptionValue is none of the five Strings. -/
theorem namespace_value_iff (hd : DistinctItems c) {e : Element} (he : e ∈ c.options) {a : Attribute}
    (ha : AttrItem.attribute a ∈ e.attributes) (hn : a.name = "namespace") :
    Reports u c (.base .svelte_options_invalid_attribute_value) a.span ↔
      ∃ l, StaticValue (uSyn u.groups u.syntax) a.value l ∧ ∀ s ∈ namespaceValues, l ≠ .string s := by
  rw [invalid_value_iff u c hd he ha]
  constructor
  · intro h
    cases h with
    | «namespace» _ h1 h2 => exact ⟨_, h1, h2⟩
    | boolean h => simp [hn, booleanNames] at h
    | css h | renderer h => rw [hn] at h; simp at h
  · rintro ⟨l, h1, h2⟩; exact .namespace hn h1 h2

/-- **options.element.css-value**: for a `css` attribute, `svelte_options_invalid_attribute_value` is
    reported at the attribute exactly when its StaticOptionValue is not the String `injected`. -/
theorem css_value_iff (hd : DistinctItems c) {e : Element} (he : e ∈ c.options) {a : Attribute}
    (ha : AttrItem.attribute a ∈ e.attributes) (hn : a.name = "css") :
    Reports u c (.base .svelte_options_invalid_attribute_value) a.span ↔
      ∃ l, StaticValue (uSyn u.groups u.syntax) a.value l ∧ l ≠ .string "injected" := by
  rw [invalid_value_iff u c hd he ha]
  constructor
  · intro h
    cases h with
    | css _ h1 h2 => exact ⟨_, h1, h2⟩
    | boolean h => simp [hn, booleanNames] at h
    | «namespace» h | renderer h => rw [hn] at h; simp at h
  · rintro ⟨l, h1, h2⟩; exact .css hn h1 h2

/-- **options.element.custom-renderer-value**: for a `customRenderer` attribute,
    `svelte_options_invalid_attribute_value` is reported at the attribute exactly when its value is
    neither a single text nor a single expression tag whose expression is a string literal or
    `null` (`RendererValue`; a boolean attribute has no such value). -/
theorem renderer_value_iff (hd : DistinctItems c) {e : Element} (he : e ∈ c.options) {a : Attribute}
    (ha : AttrItem.attribute a ∈ e.attributes) (hn : a.name = "customRenderer") :
    Reports u c (.base .svelte_options_invalid_attribute_value) a.span ↔
      ∀ r, ¬RendererValue (uSyn u.groups u.syntax) a.value r := by
  rw [invalid_value_iff u c hd he ha]
  constructor
  · intro h
    cases h with
    | renderer _ h => exact h
    | boolean h => simp [hn, booleanNames] at h
    | «namespace» h | css h => rw [hn] at h; simp at h
  · exact fun h => .renderer hn h

/-- `svelte_options_invalid_attribute_value` is reported for nothing else than an attribute of
    `<svelte:options>` with one of the seven names of the four rules. -/
theorem invalid_value_source {sp : Span}
    (h : Reports u c (.base .svelte_options_invalid_attribute_value) sp) :
    ∃ e ∈ c.options, ∃ a, AttrItem.attribute a ∈ e.attributes ∧ a.span = sp ∧
      (a.name ∈ booleanNames ∨ a.name = "namespace" ∨ a.name = "css" ∨ a.name = "customRenderer") := by
  obtain ⟨e, he, it, hi, hk, rfl⟩ := (attr_iff u c rfl sp).mp h
  cases hk with
  | boolean hn => exact ⟨e, he, _, hi, rfl, .inl hn⟩
  | «namespace» hn => exact ⟨e, he, _, hi, rfl, .inr (.inl hn)⟩
  | css hn => exact ⟨e, he, _, hi, rfl, .inr (.inr (.inl hn))⟩
  | renderer hn => exact ⟨e, he, _, hi, rfl, .inr (.inr (.inr hn))⟩

/-! ## The element -/

/-- The three codes of the element in `diagnostics` and in `check`. -/
theorem meta_iff {k : Code} (hw : SvelteStatic.Pkg16SpecialElements01.watched k = true) (sp : Span) :
    Reports u c (.base k) sp ↔ diag k sp ∈ check (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c :=
  base_iff u c (SvelteStatic.Pkg16SpecialElements01.severity_of_watched (d := diag k sp) hw)
    (by rintro rfl; cases hw)
    (by
      show awaitCodes.contains (UCode.base k).name = false
      clear sp; cases k <;> first | (cases hw; done) | decide +kernel) sp

/-- **options.element.duplicate**: if there are `<svelte:options>` elements at two different places
    (at the top level or in the template), `svelte_meta_duplicate` is reported at one of them, so the
    component is rejected (`Reports.rejected`). -/
theorem duplicate {l l' : Nat ⊕ List Nat} {e e' : Element} (hne : l ≠ l') (h : OptionsAt c l e)
    (h' : OptionsAt c l' e') : Reports u c (.base .svelte_meta_duplicate) e.span ∨
      Reports u c (.base .svelte_meta_duplicate) e'.span := by
  rw [meta_iff u c rfl, meta_iff u c rfl]
  rcases (SvelteStatic.Pkg16SpecialElements01.rep_allOptions _ _ _ c).two h h' hne with h | h
  · exact .inl ((SvelteStatic.Pkg16SpecialElements01.mem_check_iff _ _ _ _ _ rfl).mpr
      (.inr (.inr (.inl ⟨_, h, rfl⟩))))
  · exact .inr ((SvelteStatic.Pkg16SpecialElements01.mem_check_iff _ _ _ _ _ rfl).mpr
      (.inr (.inr (.inl ⟨_, h, rfl⟩))))

/-- **options.element.duplicate, both directions**: a `<svelte:options>` element with
    `svelte_meta_duplicate` exists exactly when the component contains more than one of them. -/
theorem duplicate_iff (hd : DistinctSpans c) :
    (∃ l e, OptionsAt c l e ∧ Reports u c (.base .svelte_meta_duplicate) e.span) ↔
      MoreThanOneOptions c := by
  constructor
  · rintro ⟨l, e, hl, h⟩
    rcases SvelteStatic.Pkg16SpecialElements01.duplicate_source _ _ _ c e.span
      ((meta_iff u c rfl _).mp h) with ⟨k, -, p, q, e1, e1', -, h1, -, h3, -, hs⟩ |
      ⟨l, l', e1, e1', hne, h1, h2, -⟩
    · exfalso
      cases l with
      | inl i => exact hd.2 p e1 h1 e (List.mem_of_getElem? hl) hs
      | inr r =>
        have := hd.1 _ _ _ _ h1 hl.1 hs
        subst this
        have := h1.unique hl.1
        subst this
        rw [hl.2] at h3; cases h3
    · exact ⟨l, l', e1, e1', hne, h1, h2⟩
  · rintro ⟨l, l', e, e', hne, h, h'⟩
    rcases duplicate u c hne h h' with h1 | h1
    · exact ⟨l, e, h, h1⟩
    · exact ⟨l', e', h', h1⟩

/-- **options.element.placement**: `svelte_meta_invalid_placement` is reported at a `<svelte:options>`
    element exactly when it is an element of the template (`Component.fragment`); the ones at the top
    level of the component are not (`Component.options`, `Build.component`;
    `SvelteStatic.Pkg01SourceText09.options_nested`: the position of one in the template is
    below a node of the root fragment). -/
theorem placement_iff (hd : DistinctSpans c) {l : Nat ⊕ List Nat} {e : Element}
    (h : OptionsAt c l e) :
    Reports u c (.base .svelte_meta_invalid_placement) e.span ↔ ∃ p, l = .inr p := by
  rw [meta_iff u c rfl]
  constructor
  · intro hr
    obtain ⟨p, e', hp, hs, -⟩ := SvelteStatic.Pkg16SpecialElements01.placement_source _ _ _ c e.span hr
    cases l with
    | inl i => exact absurd hs (hd.2 p e' hp e (List.mem_of_getElem? h))
    | inr p => exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact (SvelteStatic.Pkg16SpecialElements01.mem_check_iff _ _ _ _ _ rfl).mpr
      (.inl ⟨p, e, h.1, .options h.2⟩)

/-- **options.element.content**: `svelte_meta_invalid_content` is reported at a `<svelte:options>`
    element exactly when it has a node of any kind in its content (`options_content` of
    `SvelteStatic/Pkg01SourceText09Source.lean`: also white space text and a comment). -/
theorem content_iff (hd : DistinctSpans c) (hd' : ∀ e ∈ c.options, ∀ e' ∈ c.options,
    e.span = e'.span → e = e') {e : Element} (he : e ∈ c.options) :
    Reports u c (.base .svelte_meta_invalid_content) e.span ↔ e.children ≠ [] := by
  rw [meta_iff u c rfl]
  constructor
  · intro h
    rcases SvelteStatic.Pkg16SpecialElements01.no_content_source _ _ _ c e.span h with
      ⟨_, _, p, e', hp, _, _, hs⟩ | ⟨e', he', hc, hs⟩
    · exact absurd hs (hd.2 p e' hp e he)
    · rw [← hd' e' he' e he hs]; exact hc
  · intro h
    exact (SvelteStatic.Pkg16SpecialElements01.mem_check_iff _ _ _ _ _ rfl).mpr
      (.inr (.inr (.inr ⟨e, he, h, rfl⟩)))

/-! ## The warnings -/

/-- The two warnings about legacy attributes are the ones of `Pkg91AnnexBLegacy03.checkReported`. -/
theorem deprecated_same {k : Code}
    (hk : k = .options_deprecated_accessors ∨ k = .options_deprecated_immutable) (sp : Span) :
    Reports u c (.base k) sp ↔ SvelteStatic.Pkg91AnnexBLegacy03.Reported u c k sp := by
  have ha : isAwaitDiag ⟨.base k, sp⟩ = false := by
    rcases hk with rfl | rfl
    · exact (by decide +kernel :
        awaitCodes.contains (UCode.base .options_deprecated_accessors).name = false)
    · exact (by decide +kernel :
        awaitCodes.contains (UCode.base .options_deprecated_immutable).name = false)
  rw [reports_iff u c (by unfold missing; simp)]
  unfold compile SvelteStatic.Pkg91AnnexBLegacy03.Reported
    SvelteStatic.Pkg91AnnexBLegacy03.checkReported
  dsimp only
  rw [checkAsync_other _ _ _ ha, List.mem_append, List.mem_filter]
  constructor
  · intro h
    refine .inl ⟨h, ?_⟩
    rcases hk with rfl | rfl <;>
      simp [SvelteStatic.Pkg91AnnexBLegacy03.recomputed, SvelteStatic.Pkg91AnnexBLegacy03.coveredLabel]
  · rintro (h | h)
    · exact h.1
    · exfalso
      obtain ⟨d, hd, he⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      cases he
      rcases List.mem_append.mp hd with hd | hd
      · rw [SvelteStatic.Pkg91AnnexBLegacy03.moduleDependencies_code hd] at hk
        rcases hk with hk | hk <;> cases hk
      · rw [SvelteStatic.Pkg91AnnexBLegacy03.unusedProps_code hd] at hk
        rcases hk with hk | hk <;> cases hk

/-- **options.element.accessors-runes**: at a place of the source text, `options_deprecated_accessors`
    is reported exactly in runes mode and at the `accessors` attribute of `<svelte:options>`,
    whatever its value (`OptionAttribute`), unless `warningFilter` or a `svelte-ignore` comment that
    covers the place drops it (`Kept`). The warning about the compile option has no place
    (`noSpan`). -/
theorem accessors_iff (sp : Span) (hs : sp ≠ noSpan) :
    Reports u c (.base .options_deprecated_accessors) sp ↔ (compile u c).mode = .runes ∧
      SvelteStatic.Pkg91AnnexBLegacy03.OptionAttribute c "accessors" sp ∧
      SvelteStatic.Pkg91AnnexBLegacy03.Kept u c .options_deprecated_accessors sp := by
  rw [deprecated_same u c (.inl rfl),
    SvelteStatic.Pkg91AnnexBLegacy03.accessors_deprecated_iff u c sp hs]
  exact Iff.rfl

/-- **options.element.immutable-runes**, as `accessors_iff`. -/
theorem immutable_iff (sp : Span) (hs : sp ≠ noSpan) :
    Reports u c (.base .options_deprecated_immutable) sp ↔ (compile u c).mode = .runes ∧
      SvelteStatic.Pkg91AnnexBLegacy03.OptionAttribute c "immutable" sp ∧
      SvelteStatic.Pkg91AnnexBLegacy03.Kept u c .options_deprecated_immutable sp := by
  rw [deprecated_same u c (.inr rfl),
    SvelteStatic.Pkg91AnnexBLegacy03.immutable_deprecated_iff u c sp hs]
  exact Iff.rfl

/-- **options.element.missing-custom-element**: `options_missing_custom_element` is reported exactly
    at a `customElement` attribute of `<svelte:options>` with an accepted value (`ValidValue`: a
    tag name, `null` or a valid object literal) when the effective option is `false`, unless
    `warningFilter` or a `svelte-ignore` comment that covers the place drops it. -/
theorem missing_custom_element_iff (sp : Span) :
    Reports u c missing sp ↔
      (∃ e ∈ c.options, ∃ a, AttrItem.attribute a ∈ e.attributes ∧ a.name = "customElement" ∧
        Pkg00Front07.ValidValue (uSyn u.groups u.syntax) a.value ∧ a.span = sp) ∧
      effectiveOption u.compileOptions = some false ∧
      missing.name ∉ u.filtered ∧ missing.name ∉ (u.ctx c).scriptIgnoreCodes sp := by
  have h1 : (⟨missing, sp⟩ : UDiag) ∈ missingDiags u c ↔
      (∃ e ∈ c.options, ∃ a, AttrItem.attribute a ∈ e.attributes ∧ a.name = "customElement" ∧
        Pkg00Front07.ValidValue (uSyn u.groups u.syntax) a.value ∧ a.span = sp) ∧
      effectiveOption u.compileOptions = some false := by
    unfold missingDiags
    split
    · rename_i ho
      simp only [ho, and_true, List.mem_flatMap, List.mem_filterMap]
      refine exists_congr fun e => and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨it, hi, h⟩
        split at h
        · rename_i a
          split at h
          · rename_i hn
            split at h
            · rename_i r hr
              cases h
              exact ⟨a, hi, hn, (Pkg00Front07.readCustomElement_iff (rulesCtx u c) a).mp ⟨r, hr⟩, rfl⟩
            · cases h
          · cases h
        · cases h
      · rintro ⟨a, hi, hn, hv, rfl⟩
        obtain ⟨r, hr⟩ := (Pkg00Front07.readCustomElement_iff (rulesCtx u c) a).mpr hv
        refine ⟨_, hi, ?_⟩
        dsimp only
        rw [ite_eq_left hn, hr]
    · rename_i ho
      simp [ho]
  unfold Reports diagnostics
  rw [List.mem_append, List.mem_filter, List.mem_filter, h1]
  simp [and_assoc]

/-- "with any accepted value, including `null`" (options.element.missing-custom-element): the warning
    for `customElement={null}`, which configures nothing. -/
theorem missing_custom_element_null {e : Element} (he : e ∈ c.options) {a : Attribute}
    (ha : AttrItem.attribute a ∈ e.attributes) (hn : a.name = "customElement") {x : Js} {s : Span}
    (hv : a.value.chunkList = [.expression x s])
    (hx : (uSyn u.groups u.syntax).bareShape x = .literal .null)
    (ho : effectiveOption u.compileOptions = some false) (hf : missing.name ∉ u.filtered)
    (hi : missing.name ∉ (u.ctx c).scriptIgnoreCodes a.span) : Reports u c missing a.span :=
  (missing_custom_element_iff u c a.span).mpr
    ⟨⟨e, he, a, ha, hn, .null (by rw [hv]; rfl) hx, rfl⟩, ho, hf, hi⟩

/-- **options.element.custom-renderer-disabled**, "not set" in `Pkg00Front07.renderer_disabled_iff`:
    of the values that the validation of the option accepts
    (options.compile.custom-renderer-value) and the absent option, only the absent option and
    the empty String are not set. -/
theorem not_set_iff (v : OptValue)
    (h : v = .undefined ∨ Options.accepts .customRenderer v = true) :
    v.truthy = false ↔ v = .undefined ∨ v = .string "" := by
  rcases h with rfl | h
  · simp [OptValue.truthy]
  · cases v with
    | bool b => cases b <;> simp_all [Options.accepts, OptValue.truthy]
    | _ => simp_all [Options.accepts, OptValue.truthy]

/-- **options.element.custom-renderer-disabled**: at a `customRenderer` attribute of
    `<svelte:options>`, with any value, `svelte_options_customrenderer_disabled` is reported exactly
    when the option is not set: its value is not truthy (`not_set_iff`: absent or the empty
    String, for the values that the validation accepts). -/
theorem renderer_disabled_iff {a : Attribute} (ha : optAttr c "customRenderer" = some a) :
    Reports u c (.ext .svelte_options_customrenderer_disabled) a.span ↔
      ((u.compileOptions.get "experimental").get "customRenderer").truthy = false := by
  rw [reports_iff u c (by unfold missing; simp)]
  exact Pkg00Front07.renderer_disabled_iff u c ha

/-! ## The order of the checks -/

/-- The start tag has no two attributes with one name; two are an error of the markup
    (attr.duplicate, `attribute_duplicate`). -/
def NoDuplicateNames (e : Element) : Prop := ((XCtx.plainAttrs e).map (·.name)).Nodup

theorem find_of_nodup {l : List Attribute} {a : Attribute} (h : (l.map (·.name)).Nodup) (ha : a ∈ l) :
    l.find? (·.name == a.name) = some a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · have hne : (b.name == a.name) = false := by
        rw [beq_eq_false_iff_ne]
        intro he; exact h.1 (he ▸ List.mem_map_of_mem ha)
      rw [List.find?_cons, hne]; exact ih h.2 ha

/-- **options.element.check-order**: the error that SvelteOptionsRecord throws for the element
    (`check_order`: that of the first item with an error, or else that of the content) is an error that
    the compiler reports, so the component is rejected. -/
theorem first_reported {e : Element} {es : List Element} (hc : c.options = e :: es)
    (hn : NoDuplicateNames e) {d : XDiagnostic} (h : optionsRecord (rulesCtx u c) e = .error d) :
    Reports u c (UDiag.ofX d).code (UDiag.ofX d).span ∧ ¬Accepted u c := by
  have he : e ∈ c.options := by rw [hc]; exact List.mem_cons_self
  have key : Reports u c (UDiag.ofX d).code (UDiag.ofX d).span ∧ (UDiag.ofX d).severity = .error := by
    rcases (check_order _ e d).mp h with ⟨pre, it, post, k, hs, -, hk, rfl⟩ | ⟨-, hch, rfl⟩
    · have hi : it ∈ e.attributes := by rw [hs]; simp
      have base : ∀ k', k = .base k' → watched k' = true →
          Reports u c (UDiag.ofX ⟨k, itemSpan it⟩).code (itemSpan it) ∧
            (UDiag.ofX ⟨k, itemSpan it⟩).severity = .error := by
        rintro k' rfl hw
        exact ⟨(attr_iff u c hw _).mpr ⟨e, he, it, hi, hk, rfl⟩, (watched_facts hw).1⟩
      cases hk with
      | element ha hr =>
        rename_i a k
        obtain ⟨f1, f2, f3⟩ := Pkg00Front07.valueCode_facts (a := a)
          (Pkg00Front07.readCustomElement_code _ _ hr)
        have hf : (rulesCtx u c).optionsAttr "customElement" = some a := by
          show c.options.head?.bind _ = _
          rw [hc]
          show (XCtx.plainAttrs e).find? _ = _
          rw [← ha]
          exact find_of_nodup hn (List.mem_filterMap.mpr ⟨_, hi, rfl⟩)
        refine ⟨?_, by rw [UDiag.severity_ofX]; exact f1⟩
        refine (reports_iff u c (fun h => ?_) _).mpr ?_
        · have : k = .options_missing_custom_element := by simpa [UDiag.ofX, missing] using h
          rw [this] at f1; cases f1
        unfold compile
        dsimp only
        show UDiag.ofX (xdiag k a.span) ∈ _
        rw [checkAsync_other _ _ _ f3, Pkg00Front07.mem_full_error _ _ (by rw [UDiag.severity_ofX]; exact f1)]
        refine .inl ⟨_, (Pkg00Front07.mem_checkAll_error _ _ _ _ _ _ (d := xdiag k a.span) f1).mpr
          ⟨.inr ?_, fun _ => f2⟩, rfl⟩
        have : xdiag k a.span ∈ (rulesCtx u c).checkOptionsAttributes := by
          unfold XCtx.checkOptionsAttributes
          rw [hf]
          dsimp only
          rw [hr]
          simp
        unfold XCtx.rules
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr this)))))))))))))
      | _ => exact base _ rfl rfl
    · refine ⟨(meta_iff u c (k := .svelte_meta_invalid_content) rfl e.span).mpr ?_, rfl⟩
      exact (SvelteStatic.Pkg16SpecialElements01.mem_check_iff _ _ _ _ _ rfl).mpr
        (.inr (.inr (.inr ⟨e, he, hch, rfl⟩)))
  exact ⟨key.1, (Reports.rejected key.1 key.2).2⟩

/-- **The error of `<svelte:options>` that a component is rejected with**, if any: a duplicate or
    misplaced root-only element (sec-validaterootonlyspecialelement; the parser finds it before it
    reads the attributes), then the error of SvelteOptionsRecord (options.element.check-order), then
    options.element.custom-renderer-disabled, which needs the compile options. -/
def optionsError (u : UInput) (c : Component) : Option XDiagnostic :=
  match validateRootOnly (uSt u.groups u.syntax u.static) c with
  | some d => some (.ofBase d)
  | none => match c.options with
    | [] => none
    | e :: _ => match optionsRecord (rulesCtx u c) e with
      | .error d => some d
      | .ok _ => match optAttr c "customRenderer" with
        | some a => if ((u.compileOptions.get "experimental").get "customRenderer").truthy then none
          else some (xdiag .svelte_options_customrenderer_disabled a.span)
        | none => none

/-- **options.element.check-order, for the whole component**: when no root-only element is duplicated or
    misplaced, the component is rejected with the error `d` of `<svelte:options>` exactly when `d` is
    the error of the first item in source order that has one; or no item has one, there is content and
    `d` is the error of the content; or there is neither, and `d` is the error about the option
    `experimental.customRenderer`. -/
theorem optionsError_order (hv : validateRootOnly (uSt u.groups u.syntax u.static) c = none)
    {e : Element} {es : List Element} (hc : c.options = e :: es) (d : XDiagnostic) :
    optionsError u c = some d ↔
      (∃ pre it post k, e.attributes = pre ++ it :: post ∧
        (∀ i ∈ pre, ∀ k, ¬ItemError (rulesCtx u c) i k) ∧
        ItemError (rulesCtx u c) it k ∧ d = ⟨k, itemSpan it⟩) ∨
      ((∀ i ∈ e.attributes, ∀ k, ¬ItemError (rulesCtx u c) i k) ∧ e.children ≠ [] ∧
        d = ⟨.base .svelte_meta_invalid_content, e.span⟩) ∨
      ((∀ i ∈ e.attributes, ∀ k, ¬ItemError (rulesCtx u c) i k) ∧ e.children = [] ∧
        ∃ a, optAttr c "customRenderer" = some a ∧
          ((u.compileOptions.get "experimental").get "customRenderer").truthy = false ∧
          d = xdiag .svelte_options_customrenderer_disabled a.span) := by
  rw [← or_assoc, ← check_order, ← and_assoc, ← record_ok_iff]
  unfold optionsError
  rw [hv, hc]
  dsimp only
  cases hr : optionsRecord (rulesCtx u c) e with
  | error d' => simp
  | ok r =>
    cases ha : optAttr c "customRenderer" with
    | none => simp
    | some a =>
      cases ht : ((u.compileOptions.get "experimental").get "customRenderer").truthy <;>
        simp [eq_comm]

/-- The error of `optionsError` is one that the compiler reports (options.element.check-order). -/
theorem optionsError_some (hn : ∀ e ∈ c.options, NoDuplicateNames e) {d : XDiagnostic}
    (h : optionsError u c = some d) :
    (∃ sp, Reports u c (UDiag.ofX d).code sp) ∧ ¬Accepted u c := by
  unfold optionsError at h
  split at h
  · rename_i d0 hv
    cases h
    obtain ⟨⟨⟨k, sp⟩, hd, hk⟩, _, e, _, -, -, -, hr⟩ :=
      SvelteStatic.Pkg16SpecialElements01.validate_some (uSyn u.groups u.syntax) _
        (CheckOptions.ofCompile u.compileOptions) c hv
    have hw : SvelteStatic.Pkg16SpecialElements01.watched k = true := by
      dsimp only at hk
      rw [hk]
      rcases hr with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
    have h1 : Reports u c (.base k) sp := (meta_iff u c hw sp).mpr hd
    exact ⟨⟨sp, by cases d0; dsimp only at hk; rw [hk] at h1; exact h1⟩, (h1.rejected
      (SvelteStatic.Pkg16SpecialElements01.severity_of_watched (d := ⟨k, sp⟩) hw)).2⟩
  · split at h
    · cases h
    · rename_i e es hc
      split at h
      · rename_i hr
        cases h
        obtain ⟨h1, h2⟩ := first_reported u c hc (hn e (by rw [hc]; exact List.mem_cons_self)) hr
        exact ⟨⟨_, h1⟩, h2⟩
      · split at h
        · rename_i a ha
          split at h
          · cases h
          · rename_i ho
            cases h
            have ho := Bool.eq_false_iff.mpr ho
            exact ⟨⟨_, (renderer_disabled_iff u c ha).mpr ho⟩,
              (Pkg00Front07.renderer_gated u c ha ho).2⟩
        · cases h

/-- Without an error of `optionsError`, the compiler reports none of the codes of
    sec-svelte-options-early-errors for `<svelte:options>`: no attribute has an error, there is no
    duplicate, misplaced or non-empty `<svelte:options>`, and the `customRenderer` attribute is
    allowed. -/
theorem optionsError_none (h : optionsError u c = none) (sp : Span) :
    (∀ k, watched k = true → ¬Reports u c (.base k) sp) ∧
    ¬Reports u c (.base .svelte_meta_duplicate) sp ∧
    ¬Reports u c (.base .svelte_meta_invalid_placement) sp ∧
    (∀ e ∈ c.options, e.children = []) ∧
    ¬Reports u c (.ext .svelte_options_customrenderer_disabled) sp := by
  unfold optionsError at h
  split at h
  · cases h
  · rename_i hv
    have hno := (SvelteStatic.Pkg16SpecialElements01.validate_none_iff (uSyn u.groups u.syntax) _
      (CheckOptions.ofCompile u.compileOptions) c).mp hv
    have h2 : ¬Reports u c (.base .svelte_meta_duplicate) sp :=
      fun h => (hno _ ((meta_iff u c rfl sp).mp h)).1 rfl
    have h3 : ¬Reports u c (.base .svelte_meta_invalid_placement) sp :=
      fun h => (hno _ ((meta_iff u c rfl sp).mp h)).2 rfl
    have hone : ∀ e es, c.options = e :: es → ∀ e' ∈ c.options, e' = e := by
      intro e es hc e' he'
      apply Classical.byContradiction
      intro hne
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
      have h0 : OptionsAt c (.inl 0) e := by show c.options[0]? = _; rw [hc]; rfl
      have hi0 : i ≠ 0 := by rintro rfl; rw [hc] at hi; exact hne (by simpa using hi.symm)
      rcases duplicate u c (l := .inl i) (l' := .inl 0) (fun h => hi0 (Sum.inl.inj h)) hi h0 with h | h
      · exact (hno _ ((meta_iff u c rfl _).mp h)).1 rfl
      · exact (hno _ ((meta_iff u c rfl _).mp h)).1 rfl
    have hdis : ∀ {P : Prop}, optAttr c "customRenderer" = none ∨
        ((u.compileOptions.get "experimental").get "customRenderer").truthy = true →
        Reports u c (.ext .svelte_options_customrenderer_disabled) sp → P := by
      intro P ho hr
      exact absurd ((Pkg00Front07.disabled_mem_iff u c sp).mp ((reports_iff u c (by unfold missing; simp) sp).mp hr))
        (SvelteElements.Pkg22CustomRenderers02.no_disabled _ _ _ _ _ _ ho _)
    split at h
    · rename_i hc
      refine ⟨fun k hw hr => ?_, h2, h3, by rw [hc]; simp, hdis (.inl (by unfold optAttr; rw [hc]; rfl))⟩
      obtain ⟨e, he, -⟩ := (attr_iff u c hw sp).mp hr
      rw [hc] at he; cases he
    · rename_i e es hc
      split at h
      · cases h
      · rename_i r hr
        obtain ⟨h4, h5⟩ := (record_ok_iff _ e).mp ⟨r, hr⟩
        refine ⟨fun k hw hr => ?_, h2, h3, fun e' he' => by rw [hone e es hc e' he']; exact h5, ?_⟩
        · obtain ⟨e', he', it, hi, hk, -⟩ := (attr_iff u c hw sp).mp hr
          rw [hone e es hc e' he'] at hi
          exact h4 it hi _ hk
        · split at h
          · split at h
            · rename_i ht; exact hdis (.inr ht)
            · cases h
          · rename_i ha; exact hdis (.inl ha)

end

end SvelteElements.Pkg01SourceText09
