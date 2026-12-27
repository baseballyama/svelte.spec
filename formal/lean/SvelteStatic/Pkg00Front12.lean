/-
  Annex D.5 (SvelteStatic), package 00-front-12: the compiler accepts and rejects exactly what the
  clauses say (conformance.compiler.accept, conformance.compiler.reject,
  conformance.compiler.error-code, conformance.extensions.no-extra-syntax).

  This file: the compile errors of a component that `check` decides on the abstract syntax. For each
  group of codes, `*Err` is the condition under which the clauses require the code (the relations of
  the packages of the chapters), and `*_iff` says that `check` reports the code exactly under it, for
  every component. The other files add the codes that need the ECMAScript syntax trees.
-/
import SvelteStatic.Pkg13Transitions01
import SvelteStatic.Pkg14ElementDirectives01
import SvelteStatic.Pkg15Components02
import SvelteStatic.Pkg16SpecialElements01
import SvelteStatic.Pkg16SpecialElements02
import SvelteStatic.Pkg91AnnexBLegacy01
import SvelteStatic.Pkg91AnnexBLegacy02Check
import SvelteStatic.Pkg10TemplateTags05Snippets
import SvelteStatic.Pkg09ControlFlow04
import SvelteStatic.Pkg11Bindings02
import SvelteStatic.Pkg01SourceText02
import SvelteStatic.Pkg01SourceText03
import SvelteStatic.Pkg01SourceText09
import SvelteStatic.Pkg03Scoping02Names
import SvelteStatic.Pkg03Scoping02Clean
import SvelteStatic.Pkg03Scoping02Duplicate
import SvelteStatic.Pkg03Scoping04Diags
import SvelteStatic.Pkg04State01Component
import SvelteStatic.Pkg91AnnexBLegacy01Scope
import SvelteStatic.Pkg91AnnexBLegacy02Slots
import SvelteStatic.LateCommand

namespace SvelteStatic.Pkg00Front12

open SvelteCore
open SvelteStatic.Pkg03Scoping04 (Views checkCtx)

/-! ## From `check` to the groups of rules -/

/-- An error of `check` is an error of the groups of rules, for the component or for the component
    with the name of a class expression as one more reference (scope.dollar.class-expression), or it
    is `dollar_prefix_invalid` for such a name that has no other error. -/
theorem mem_check_error (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {d : Diagnostic} (hd : d.severity = .error) :
    d ∈ check syn st o c ↔ (∃ y, Views (mkCtx syn st o c) y d.span ∧ d ∈ y.base) ∨
      (d.code = .dollar_prefix_invalid ∧ ∃ r ∈ classRefOccs syn st c, r.ref.span = d.span ∧
        ∀ e ∈ ((mkCtx syn st o c).withRef r).base, e.severity = .error → e.span ≠ d.span) := by
  have hf : d ∈ check syn st o c ↔ d ∈ (mkCtx syn st o c).base ∨
      d ∈ (mkCtx syn st o c).checkClassNames := by
    unfold check
    simp only [List.mem_filter, List.mem_append]
    refine and_iff_left ?_
    unfold Ctx.suppressed
    rw [hd]; rfl
  rw [hf]
  unfold Ctx.checkClassNames
  simp only [List.mem_flatMap]
  constructor
  · rintro (h | ⟨r, hr, h⟩)
    · exact .inl ⟨_, .inl rfl, h⟩
    · unfold Ctx.classNameDiags at h
      dsimp only at h
      split at h
      · rename_i he
        simp only [List.mem_singleton] at h
        subst h
        refine .inr ⟨rfl, r, hr, rfl, fun e he1 he2 he3 => ?_⟩
        have : e ∈ ((mkCtx syn st o c).withRef r).base.filter
            (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
          rw [List.mem_filter]; refine ⟨he1, ?_⟩; rw [he2]; simp only [diag] at he3; simp [he3]
        rw [List.isEmpty_iff.mp he] at this; cases this
      · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .inl ⟨_, .inr ⟨r, hr, rfl, h.2.2.symm⟩, h.1⟩
  · rintro (⟨y, rfl | ⟨r, hr, rfl, hs⟩, h⟩ | ⟨h1, r, hr, hs, hn⟩)
    · exact .inl h
    · refine .inr ⟨r, hr, ?_⟩
      have hm : d ∈ ((mkCtx syn st o c).withRef r).base.filter
          (fun d => d.severity == .error && decide (d.span = r.ref.span)) := by
        simp [h, hd, hs]
      unfold Ctx.classNameDiags
      dsimp only
      split
      · rename_i he; rw [List.isEmpty_iff.mp he] at hm; cases hm
      · exact hm
    · refine .inr ⟨r, hr, ?_⟩
      unfold Ctx.classNameDiags
      dsimp only
      split
      · rw [List.mem_singleton]
        cases d; simp only [diag] at *; rw [h1, hs]
      · rename_i he
        exfalso; apply he
        rw [List.isEmpty_iff, List.filter_eq_nil_iff]
        intro e he
        have := hn e he
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
        rw [hs]; exact this

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- `mem_check_error` for a code other than `dollar_prefix_invalid`. -/
theorem mem_check_view {k : Code} {s : Span} (hd : k.severity = .error)
    (hk : k ≠ .dollar_prefix_invalid) :
    diag k s ∈ check syn st o c ↔ ∃ y, Views (mkCtx syn st o c) y s ∧ diag k s ∈ y.base := by
  rw [mem_check_error syn st o c (d := diag k s) hd]
  refine or_iff_left ?_
  rintro ⟨h, _⟩; exact hk h

/-! ## The elements of the template -/

/-- sec-transition-directive-early-errors, sec-animate-directive-early-errors. -/
def transitionCode : Code → Bool
  | .transition_duplicate | .transition_conflict | .animation_invalid_placement
  | .animation_missing_key | .animation_duplicate => true
  | _ => false

/-- The conditions of the codes of `transitionCode`: an element of a fragment of the template has the
    directives that the clause rejects there. -/
def TransitionErr (k : Code) (s : Span) : Prop :=
  ∃ v ∈ fragVisits st c, ∃ e, Node.element e ∈ v.nodes ∧
    Pkg13Transitions01.Reported v.kind e (diag k s)

theorem transition_iff {k : Code} {s : Span} (hk : transitionCode k = true) :
    diag k s ∈ check syn st o c ↔ TransitionErr st c k s := by
  rw [Pkg13Transitions01.mem_check_iff syn st o c _ (by cases k <;> first | rfl | cases hk)
    (by rintro h; simp only [diag] at h; subst h; cases hk)]
  refine or_iff_left ?_
  rintro ⟨_, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h <;> cases hk

/-- The errors that every directive and every attribute may have: sec-element-directives and
    attr.duplicate. -/
def directiveCode : Code → Bool
  | .directive_missing_name | .directive_invalid_value | .style_directive_invalid_modifier
  | .attribute_duplicate => true
  | _ => false

/-- The conditions of the codes of `directiveCode`. -/
def DirectiveErr (k : Code) (s : Span) : Prop :=
  Pkg14ElementDirectives01.Rejected syn st o c (diag k s)

theorem directive_iff {k : Code} {s : Span} (hk : directiveCode k = true) :
    diag k s ∈ check syn st o c ↔ DirectiveErr syn st o c k s :=
  Pkg14ElementDirectives01.mem_check_iff syn st o c _ (by cases k <;> first | rfl | cases hk)

/-- sec-component-early-errors: directives and modifiers of components. -/
def componentCode : Code → Bool
  | .component_invalid_directive | .event_handler_invalid_component_modifier => true
  | _ => false

/-- The conditions of the codes of `componentCode`. -/
def ComponentErr (k : Code) (s : Span) : Prop :=
  ∃ e, Pkg15Components02.InTemplate c e ∧ Pkg15Components02.Reported syn true e (diag k s)

theorem component_iff {k : Code} {s : Span} (hk : componentCode k = true) :
    diag k s ∈ check syn st o c ↔ ComponentErr syn c k s := by
  have any : ∀ {b : Bool} {e : Element}, Pkg15Components02.Reported syn b e (diag k s) →
      ∀ b', Pkg15Components02.Reported syn b' e (diag k s) := by
    intro b e h b'
    generalize hd : diag k s = d at h ⊢
    cases h with
    | directive h1 h2 h3 => exact .directive h1 h2 h3
    | modifiers h1 h2 h3 h4 => exact .modifiers h1 h2 h3 h4
    | attach h1 h2 h3 => cases hd; cases hk
    | unquoted => cases hd; cases hk
    | sequence => cases hd; cases hk
  rw [Pkg15Components02.mem_check_iff syn st o c _ (by cases k <;> first | rfl | cases hk)]
  constructor
  · rintro (⟨e, h1, h2⟩ | ⟨_, _, _, e, h1, h2⟩) <;> exact ⟨e, h1, any h2 _⟩
  · rintro ⟨e, h1, h2⟩; exact .inl ⟨e, h1, any h2 _⟩

/-- The errors of the special elements (sec-special-elements-early-errors and the clauses of
    `<svelte:window>`, `<svelte:document>`, `<svelte:body>`, `<svelte:head>`, `<svelte:element>` and
    `<svelte:boundary>`). -/
def specialCode : Code → Bool
  | .illegal_element_attribute | .svelte_body_illegal_attribute | .svelte_head_illegal_attribute
  | .title_illegal_attribute | .title_invalid_content | .svelte_element_missing_this
  | .svelte_boundary_invalid_attribute | .svelte_boundary_invalid_attribute_value => true
  | _ => false

/-- The conditions of the codes of `specialCode`. -/
def SpecialErr (k : Code) (s : Span) : Prop :=
  ∃ e a, Pkg16SpecialElements02.Placed c e a ∧ Pkg16SpecialElements02.Reported a e (diag k s)

theorem special_iff {k : Code} {s : Span} (hk : specialCode k = true) :
    diag k s ∈ check syn st o c ↔ SpecialErr c k s :=
  Pkg16SpecialElements02.mem_check_iff syn st o c _ (by cases k <;> first | rfl | cases hk)

/-- The errors of the places, the number and the content of the special elements
    (sec-special-elements-early-errors). -/
def metaCode : Code → Bool
  | .svelte_meta_duplicate | .svelte_meta_invalid_content | .svelte_meta_invalid_placement => true
  | _ => false

/-- The conditions of the codes of `metaCode`. -/
def MetaErr (k : Code) (s : Span) : Prop :=
  (∃ p e, Pkg16SpecialElements01.ElemAt c.fragment p e ∧
    Pkg16SpecialElements01.Reported (1 < p.length) e (diag k s)) ∨
  (∃ f, Pkg16SpecialElements01.RootOnly f ∧
    ∃ e ∈ (Pkg16SpecialElements01.ofKind (mkCtx syn st o c) f).drop 1,
      diag k s = diag .svelte_meta_duplicate e.span) ∨
  (∃ e ∈ (Pkg16SpecialElements01.allOptions (mkCtx syn st o c)).drop 1,
    diag k s = diag .svelte_meta_duplicate e.span) ∨
  ∃ e ∈ c.options, e.children ≠ [] ∧ diag k s = diag .svelte_meta_invalid_content e.span

theorem meta_iff {k : Code} {s : Span} (hk : metaCode k = true) :
    diag k s ∈ check syn st o c ↔ MetaErr syn st o c k s :=
  Pkg16SpecialElements01.mem_check_iff syn st o c _ (by cases k <;> first | rfl | cases hk)

/-- The errors of the modifiers of `on:` directives (sec-legacy-on-early-errors). -/
def modifierCode : Code → Bool
  | .event_handler_invalid_modifier | .event_handler_invalid_modifier_combination
  | .let_directive_invalid_placement => true
  | _ => false

/-- The conditions of the codes of `modifierCode`. -/
def ModifierErr (k : Code) (s : Span) : Prop :=
  ∃ e, Pkg15Components02.InTemplate c e ∧ Pkg91AnnexBLegacy01.Reported true [] e (diag k s)

/-- The errors of `slot` elements and attributes other than the placement of a `slot` attribute, of
    `<svelte:fragment>`, `<svelte:component>` and `<svelte:self>` (sec-legacy-slots-early-errors,
    sec-legacy-svelte-fragment, sec-legacy-svelte-component, sec-legacy-svelte-self). -/
def legacyElementCode : Code → Bool
  | .slot_element_invalid_name | .slot_element_invalid_name_default
  | .slot_element_invalid_attribute | .slot_attribute_invalid | .slot_attribute_duplicate
  | .svelte_fragment_invalid_placement | .svelte_fragment_invalid_attribute
  | .svelte_component_missing_this | .svelte_component_invalid_this
  | .svelte_self_invalid_placement => true
  | _ => false

/-- The conditions of the codes of `legacyElementCode`. -/
def LegacyElementErr (k : Code) (s : Span) : Prop :=
  ∃ up l e, Pkg91AnnexBLegacy02.Occurs c up l e ∧
    Pkg91AnnexBLegacy02.Reported True False (fun _ => False) (Pkg91AnnexBLegacy02.nodesOf up) e
      (diag k s)

theorem legacyElement_iff {k : Code} {s : Span} (hk : legacyElementCode k = true) :
    diag k s ∈ check syn st o c ↔ LegacyElementErr c k s :=
  Pkg91AnnexBLegacy02.mem_check_iff syn st o c _ (by cases k <;> first | rfl | cases hk)
    (by cases k <;> first | rfl | cases hk) (by cases k <;> first | (intro h; cases h; done) | cases hk)

/-- The errors of the snippets of a component (sec-snippet-props-early-errors). -/
def snippetCode : Code → Bool
  | .snippet_conflict | .snippet_shadowing_prop | .let_directive_snippet_conflict => true
  | _ => false

/-- The conditions of the codes of `snippetCode`. -/
def SnippetErr (k : Code) (s : Span) : Prop :=
  ∃ e, Pkg91AnnexBLegacy02.InTree c (.element e) ∧ Pkg10TemplateTags05.Violation e (diag k s)

/-- The errors of the start of a block or tag and of a keyed each block
    (if.opening-whitespace and its siblings, each.key-without-as). -/
def blockCode : Code → Bool
  | .block_unexpected_character | .each_key_without_as => true
  | _ => false

/-- The conditions of the codes of `blockCode`: white space after the `{` that starts the block or tag
    (in runes mode for those that legacy mode permits), and a key without a context. -/
def BlockErr (k : Code) (s : Span) : Prop :=
  (k = .block_unexpected_character ∧ ∃ y, Views (mkCtx syn st o c) y s ∧
    ∃ v ∈ fragVisits st c, ∃ n ∈ v.nodes, nodeSpan n = s ∧
      Pkg09ControlFlow04.SpaceRejected c.source (y.runes = true) n) ∨
  (k = .each_key_without_as ∧ ∃ v ∈ fragVisits st c, ∃ b, Node.eachBlock b ∈ v.nodes ∧ b.span = s ∧
    isKeyedEachBlock syn b.key b.index = true ∧ b.context = none)

variable {syn st o c}

/-- A component with the name of a class expression as a further reference has the same fragments. -/
theorem views_visits {y : Ctx} {s : Span} (h : Views (mkCtx syn st o c) y s) :
    y.visits = fragVisits st c := by
  rcases h with rfl | ⟨_, _, rfl, _⟩ <;> rfl

variable (syn st o c)

theorem modifier_iff {k : Code} {s : Span} (hk : modifierCode k = true) :
    diag k s ∈ check syn st o c ↔ ModifierErr c k s := by
  have hw : Pkg91AnnexBLegacy01.watched k = true := by cases k <;> first | rfl | cases hk
  have hs : k.severity = .error := by cases k <;> first | rfl | cases hk
  have hb : ∀ y : Ctx, y.visits = fragVisits st c → (diag k s ∈ y.base ↔ ModifierErr c k s) := by
    intro y hy
    rw [Pkg91AnnexBLegacy01.mem_base_iff y _ hw, hy]
    constructor
    · rintro (⟨v, hv, i, e, h1, h2⟩ | h)
      · exact ⟨e, (Pkg91AnnexBLegacy01.inTemplate_iff st c e).mpr ⟨v, hv, i, h1⟩, h2.error hs _ _⟩
      · exfalso
        have : ∀ d ∈ y.checkOptionsElement, modifierCode d.code = false := by
          intro d hd
          unfold Ctx.checkOptionsElement at hd
          simp only [List.mem_flatMap] at hd
          obtain ⟨_, _, a, _, hd⟩ := hd
          split at hd
          · (repeat' split at hd) <;> first | (cases hd; done) | (rw [List.mem_singleton] at hd; subst hd; rfl)
          · rw [List.mem_singleton] at hd; subst hd; rfl
          · rw [List.mem_singleton] at hd; subst hd; rfl
          · simp only [List.mem_append, List.mem_singleton] at hd
            rcases hd with (hd | hd) | hd
            · split at hd
              · rw [List.mem_singleton] at hd; subst hd; rfl
              · cases hd
            · split at hd
              · rw [List.mem_singleton] at hd; subst hd; rfl
              · cases hd
            · subst hd; rfl
        have := this _ h
        rw [show (diag k s).code = k from rfl, hk] at this; cases this
    · rintro ⟨e, h1, h2⟩
      obtain ⟨v, hv, i, h1⟩ := (Pkg91AnnexBLegacy01.inTemplate_iff st c e).mp h1
      exact .inl ⟨v, hv, i, e, h1, h2.error hs _ _⟩
  rw [mem_check_view syn st o c hs (by rintro rfl; cases hk)]
  constructor
  · rintro ⟨y, hy, h⟩; exact (hb y (views_visits hy)).mp h
  · intro h; exact ⟨_, .inl rfl, (hb _ rfl).mpr h⟩

theorem snippet_iff {k : Code} {s : Span} (hk : snippetCode k = true) :
    diag k s ∈ check syn st o c ↔ SnippetErr c k s :=
  Pkg10TemplateTags05.check_violation_iff syn st o c _ (by cases k <;> first | rfl | cases hk)

theorem block_iff {k : Code} {s : Span} (hk : blockCode k = true) :
    diag k s ∈ check syn st o c ↔ BlockErr syn st o c k s := by
  have hw : Pkg09ControlFlow04.watched k = true := by cases k <;> first | rfl | cases hk
  have hs : k.severity = .error := by cases k <;> first | rfl | cases hk
  rw [mem_check_view syn st o c hs (by rintro rfl; cases hk)]
  unfold BlockErr
  constructor
  · rintro ⟨y, hy, h⟩
    rw [Pkg09ControlFlow04.mem_base_iff y _ hw, views_visits hy] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨hsyn, _, _, hc⟩ := hy.same
    change _ = syn at hsyn; change _ = c at hc
    cases k <;> first | (cases hk; done) | skip
    · obtain ⟨n, hn, h1, h2⟩ := (Pkg09ControlFlow04.mem_fragmentDiags y v s).mp h
      exact .inl ⟨rfl, y, hy, v, hv, n, hn, h1, hc ▸ h2⟩
    · obtain ⟨b, h1, h2, h3, h4⟩ := (Pkg09ControlFlow04.mem_fragmentDiags_key y v s).mp h
      exact .inr ⟨rfl, v, hv, b, h1, h2, hsyn ▸ h3, h4⟩
  · rintro (⟨rfl, y, hy, v, hv, n, hn, h1, h2⟩ | ⟨rfl, v, hv, b, h1, h2, h3, h4⟩)
    · refine ⟨y, hy, ?_⟩
      rw [Pkg09ControlFlow04.mem_base_iff y _ hw, views_visits hy]
      exact ⟨v, hv, (Pkg09ControlFlow04.mem_fragmentDiags y v s).mpr
        ⟨n, hn, h1, by rw [hy.same.2.2.2]; exact h2⟩⟩
    · refine ⟨_, .inl rfl, ?_⟩
      rw [Pkg09ControlFlow04.mem_base_iff _ _ hw]
      exact ⟨v, hv, (Pkg09ControlFlow04.mem_fragmentDiags_key _ v s).mpr ⟨b, h1, h2, h3, h4⟩⟩

/-! ## The scripts and the options element -/

/-- The errors of the scripts that need no ECMAScript trees: imports, exports other than those of
    states and deriveds, and `export let` in runes mode (sec-script-imports-early-errors,
    sec-script-exports-early-errors). -/
def scriptCode : Code → Bool
  | .module_illegal_default_export | .export_undefined | .snippet_invalid_export
  | .import_svelte_internal_forbidden | .runes_mode_invalid_import | .legacy_export_invalid => true
  | _ => false

/-- The conditions of the codes of `scriptCode`. -/
def ScriptErr (k : Code) (s : Span) : Prop :=
  ∃ y, Views (mkCtx syn st o c) y s ∧ (Pkg01SourceText03.Violation y k s ∨
    (k = .legacy_export_invalid ∧ y.runes = true ∧ Pkg01SourceText03.ExportLet c s))

theorem script_iff {k : Code} {s : Span} (hk : scriptCode k = true) :
    diag k s ∈ check syn st o c ↔ ScriptErr syn st o c k s := by
  have hw : Pkg01SourceText03.watched k = true := by cases k <;> first | rfl | cases hk
  have hs : k.severity = .error := by cases k <;> first | rfl | cases hk
  rw [mem_check_view syn st o c hs (by rintro rfl; cases hk)]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rw [Pkg01SourceText03.mem_base_iff y _ hw, Pkg01SourceText03.mem_checkImportsExports,
    Pkg01SourceText03.mem_checkMode y k s hw, hy.same.2.2.2]
  rfl

/-- The errors of the items of `<svelte:options>` (sec-svelte-options-early-errors). -/
def optionsCode : Code → Bool
  | .svelte_options_invalid_attribute | .svelte_options_unknown_attribute
  | .svelte_options_deprecated_tag | .svelte_options_invalid_attribute_value => true
  | _ => false

/-- The conditions of the codes of `optionsCode`, for the literals `jc` and the options `co`. -/
def OptionsErr (jc : JsCodes) (co : OptValue) (k : Code) (s : Span) : Prop :=
  ∃ e ∈ c.options, ∃ it ∈ e.attributes,
    Pkg01SourceText09.ItemError ⟨mkCtx syn st o c, jc, co⟩ it (.base k) ∧
      Pkg15Components02.itemSpan it = s

theorem options_iff (jc : JsCodes) (co : OptValue) {k : Code} {s : Span}
    (hk : optionsCode k = true) :
    diag k s ∈ check syn st o c ↔ OptionsErr syn st o c jc co k s := by
  have hw : Pkg01SourceText09.watched k = true := by cases k <;> first | rfl | cases hk
  rw [Pkg01SourceText09.mem_check_iff syn st o c _ hw]
  exact Pkg01SourceText09.mem_checkOptionsElement_iff ⟨mkCtx syn st o c, jc, co⟩ _ hw

/-! ## Names -/

/-- The errors of the declarations and names of a component (sec-declarations-early-errors,
    sec-dollar-names). -/
def nameCode : Code → Bool
  | .declaration_duplicate | .declaration_duplicate_module_import | .dollar_binding_invalid
  | .dollar_prefix_invalid | .invalid_arguments_usage => true
  | _ => false

/-- What sec-declarations-early-errors and sec-dollar-names reject, for the names of `x`. -/
inductive NameRule (x : Ctx) : Code → Span → Prop
  /-- scope.duplicate and its siblings: two declarations of a name in one scope -/
  | duplicate {s : Span} : Pkg03Scoping02.TemplateDuplicate x.st x.c s ∨
      Pkg03Scoping02.ImportDuplicate x.c s ∨ Pkg03Scoping02.NamespaceDuplicate x.st x.c s ∨
      Pkg03Scoping02.BodyDuplicate x.syn x.st x.c s → NameRule x .declaration_duplicate s
  /-- a name of a store subscription that a snippet declares -/
  | subscription {s : Span} : Pkg03Scoping02.SubscriptionDuplicate x s →
      NameRule x .declaration_duplicate s
  /-- a name that both scripts declare, where one of them imports it -/
  | moduleImport {s : Span} : Pkg03Scoping02.ImportConflict x.c s →
      NameRule x .declaration_duplicate_module_import s
  /-- scope.dollar.binding, scope.dollar.prefix -/
  | dollar {f : FragOcc} {b : JsBinding} {k : Code} : f ∈ x.frags → b ∈ x.syn.declarations f.js →
      Pkg03Scoping02.Checked x f b → Ctx.checkDeclaredName b.form b.name = some k →
      NameRule x k b.span
  /-- scope.arguments -/
  | arguments {r : RefOcc} : r ∈ x.refs → r.name = "arguments" →
      r.ref.inNonArrowFunction = false → NameRule x .invalid_arguments_usage r.ref.span

/-- The conditions of the codes of `nameCode`. -/
def NameErr (k : Code) (s : Span) : Prop :=
  (∃ y, Views (mkCtx syn st o c) y s ∧ NameRule y k s) ∨
  (k = .dollar_prefix_invalid ∧ ∃ r ∈ classRefOccs syn st c, r.ref.span = s ∧
    ∀ e ∈ ((mkCtx syn st o c).withRef r).base, e.severity = .error → e.span ≠ s)

variable {syn st o c} in
theorem views_mkCtx {y : Ctx} {s : Span} (h : Views (mkCtx syn st o c) y s) :
    ∃ refs mode, y = { mkCtx syn st o c with refs := refs, mode := mode } := by
  rcases h with rfl | ⟨_, _, rfl, _⟩ <;> exact ⟨_, _, rfl⟩

variable {syn st o c} in
theorem mem_names {y : Ctx} {s : Span} (h : Views (mkCtx syn st o c) y s) {k : Code}
    (hk : nameCode k = true) : diag k s ∈ y.base ↔ NameRule y k s := by
  have hw : Pkg03Scoping02.watched k = true := by cases k <;> first | rfl | cases hk
  rw [Pkg03Scoping02.mem_base_iff y (d := diag k s) hw]
  have hdup : diag k s ∈ y.checkDuplicates ↔
      (k = .declaration_duplicate ∧ (Pkg03Scoping02.TemplateDuplicate y.st y.c s ∨
        Pkg03Scoping02.ImportDuplicate y.c s ∨ Pkg03Scoping02.NamespaceDuplicate y.st y.c s ∨
        Pkg03Scoping02.BodyDuplicate y.syn y.st y.c s)) ∨
      (k = .declaration_duplicate_module_import ∧ Pkg03Scoping02.ImportConflict y.c s) := by
    obtain ⟨_, _, rfl⟩ := views_mkCtx h
    exact Pkg03Scoping02.mem_checkDuplicates syn st o c (diag k s)
  have hsub := Pkg03Scoping02.mem_checkDollarSnippets y (diag k s)
  have hstore : diag k s ∉ y.checkStores := by
    intro h
    have := Pkg03Scoping02.code_checkStores h
    cases k <;> first | (cases hk; done) | simp_all [diag]
  unfold Pkg03Scoping02.scopeGroups
  simp only [List.mem_append, hdup, hsub, hstore, or_false, Pkg03Scoping02.mem_checkDollarNames]
  constructor
  · rintro ((((h | ⟨f, hf, b, hb, h1, h2, rfl⟩) | h) | h) | h)
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact .duplicate h
      · exact .moduleImport h
    · exact .dollar hf hb h1 h2
    · have := Pkg03Scoping02.code_checkGlobalRefs h
      cases k <;> first | (cases hk; done) | cases this
    · obtain ⟨r, h1, h2, h3, h4⟩ := (checkArguments_iff y _).mp h
      cases h4; exact .arguments h1 h2 h3
    · obtain ⟨h1, h2⟩ := h; cases h1; exact .subscription h2
  · intro h
    cases h with
    | duplicate h => exact .inl (.inl (.inl (.inl (.inl ⟨rfl, h⟩))))
    | moduleImport h => exact .inl (.inl (.inl (.inl (.inr ⟨rfl, h⟩))))
    | dollar hf hb h1 h2 => exact .inl (.inl (.inl (.inr ⟨_, hf, _, hb, h1, h2, rfl⟩)))
    | arguments h1 h2 h3 =>
      exact .inl (.inr ((checkArguments_iff y _).mpr ⟨_, h1, h2, h3, rfl⟩))
    | subscription h => exact .inr ⟨rfl, h⟩

theorem name_iff {k : Code} {s : Span} (hk : nameCode k = true) :
    diag k s ∈ check syn st o c ↔ NameErr syn st o c k s := by
  have hs : k.severity = .error := by cases k <;> first | rfl | cases hk
  rw [mem_check_error syn st o c (d := diag k s) hs]
  exact or_congr (exists_congr fun y => and_congr_right fun hy => mem_names hy hk) Iff.rfl

end SvelteStatic.Pkg00Front12
