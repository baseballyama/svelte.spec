/-
  Annex D.5 (SvelteStatic), work package 00-front-08: the catalogue of compile codes of Annex C
  (sec-diagnostics-catalogue-compile-errors, sec-diagnostics-catalogue-compile-warnings), the form of
  a code (conformance.diag.code-form), and the codes that the compiler models report
  (conformance.compiler.no-implementation-warnings).

  `compileErrors` and `compileWarnings` are the first columns of the two tables of Annex C.
  tools/lean-packages/00-front-08.js compares them with the annex: the same codes in the same
  order. The theorems say that the checks which `svelte-model` runs for a component
  (`unifiedLate`, command `check-unified`) and for a Svelte module (`moduleFullLate`, command
  `check-module-unified`), and the early phase of a source text (`earlyUnified`), report no code
  outside these tables, whatever the program, the options and the answers of the oracles are; that a
  warning has a code of the warning table and an error a code of the error table; and that the
  errors do not depend on the filter of the warnings.
-/
import SvelteStatic.LateCommand
import SvelteStatic.UnifiedEarly
import SvelteStatic.Pkg00Front08Syntax

namespace SvelteStatic.Pkg00Front08

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y

/-! ## The tables of Annex C -/

/-- The compile error codes of Annex C, in the order of the table
    (sec-diagnostics-catalogue-compile-errors). -/
def compileErrors : List String :=
  ["animation_duplicate", "animation_invalid_placement", "animation_missing_key",
   "attribute_contenteditable_dynamic", "attribute_contenteditable_missing", "attribute_duplicate",
   "attribute_empty_shorthand", "attribute_invalid_event_handler", "attribute_invalid_multiple",
   "attribute_invalid_name", "attribute_invalid_sequence_expression", "attribute_invalid_type",
   "attribute_unquoted_sequence", "bind_group_invalid_expression",
   "bind_group_invalid_snippet_parameter", "bind_invalid_expression", "bind_invalid_name",
   "bind_invalid_parens", "bind_invalid_target", "bind_invalid_value", "bindable_invalid_location",
   "block_duplicate_clause", "block_invalid_continuation_placement", "block_invalid_elseif",
   "block_invalid_placement", "block_unclosed", "block_unexpected_character",
   "block_unexpected_close", "component_invalid_directive", "const_tag_cycle",
   "const_tag_invalid_expression", "const_tag_invalid_placement", "const_tag_invalid_reference",
   "constant_assignment", "constant_binding", "css_empty_declaration", "css_expected_identifier",
   "css_global_block_invalid_combinator", "css_global_block_invalid_declaration",
   "css_global_block_invalid_list", "css_global_block_invalid_modifier",
   "css_global_block_invalid_modifier_start", "css_global_block_invalid_placement",
   "css_global_invalid_placement", "css_global_invalid_selector",
   "css_global_invalid_selector_list", "css_nesting_selector_invalid_placement",
   "css_selector_invalid", "css_type_selector_invalid_placement", "debug_tag_invalid_arguments",
   "declaration_duplicate", "declaration_duplicate_module_import", "declaration_tag_invalid_type",
   "declaration_tag_no_legacy_mode", "derived_invalid_export", "directive_invalid_value",
   "directive_missing_name", "dollar_binding_invalid", "dollar_prefix_invalid",
   "duplicate_class_field", "each_item_invalid_assignment", "each_key_without_as",
   "effect_invalid_placement", "element_invalid_closing_tag",
   "element_invalid_closing_tag_autoclosed", "element_unclosed",
   "event_handler_invalid_component_modifier", "event_handler_invalid_modifier",
   "event_handler_invalid_modifier_combination", "expected_attribute_value", "expected_block_type",
   "expected_identifier", "expected_pattern", "expected_tag", "expected_token",
   "expected_whitespace", "experimental_async", "export_undefined", "global_reference_invalid",
   "host_invalid_placement", "illegal_await_expression", "illegal_element_attribute",
   "import_svelte_internal_forbidden", "incompatible_with_custom_renderer",
   "inspect_trace_generator", "inspect_trace_invalid_placement", "invalid_arguments_usage",
   "js_parse_error", "legacy_await_invalid", "legacy_export_invalid", "legacy_props_invalid",
   "legacy_reactive_statement_invalid", "legacy_rest_props_invalid",
   "let_directive_invalid_placement", "let_directive_snippet_conflict",
   "mixed_event_handler_syntaxes", "module_illegal_default_export", "node_invalid_placement",
   "options_invalid_value", "options_removed", "options_unrecognised", "props_duplicate",
   "props_id_invalid_placement", "props_illegal_name", "props_invalid_identifier",
   "props_invalid_pattern", "props_invalid_placement", "reactive_declaration_cycle",
   "render_tag_invalid_call_expression", "render_tag_invalid_expression",
   "render_tag_invalid_spread_argument", "rune_invalid_arguments", "rune_invalid_arguments_length",
   "rune_invalid_computed_property", "rune_invalid_name", "rune_invalid_spread",
   "rune_invalid_usage", "rune_missing_parentheses", "rune_removed", "rune_renamed",
   "runes_mode_invalid_import", "script_duplicate", "script_invalid_attribute_value",
   "script_invalid_context", "script_reserved_attribute", "slot_attribute_duplicate",
   "slot_attribute_invalid", "slot_attribute_invalid_placement", "slot_default_duplicate",
   "slot_element_invalid_attribute", "slot_element_invalid_name",
   "slot_element_invalid_name_default", "slot_snippet_conflict", "snippet_conflict",
   "snippet_invalid_export", "snippet_invalid_rest_parameter", "snippet_parameter_assignment",
   "snippet_shadowing_prop", "state_field_duplicate", "state_field_invalid_assignment",
   "state_invalid_export", "state_invalid_placement", "store_invalid_scoped_subscription",
   "store_invalid_subscription", "store_invalid_subscription_module",
   "style_directive_invalid_modifier", "style_duplicate", "svelte_body_illegal_attribute",
   "svelte_boundary_invalid_attribute", "svelte_boundary_invalid_attribute_value",
   "svelte_component_invalid_this", "svelte_component_missing_this", "svelte_element_missing_this",
   "svelte_fragment_invalid_attribute", "svelte_fragment_invalid_placement",
   "svelte_head_illegal_attribute", "svelte_meta_duplicate", "svelte_meta_invalid_content",
   "svelte_meta_invalid_placement", "svelte_meta_invalid_tag",
   "svelte_options_customrenderer_disabled", "svelte_options_deprecated_tag",
   "svelte_options_invalid_attribute", "svelte_options_invalid_attribute_value",
   "svelte_options_invalid_customelement", "svelte_options_invalid_customelement_props",
   "svelte_options_invalid_customelement_shadow", "svelte_options_invalid_tagname",
   "svelte_options_reserved_tagname", "svelte_options_unknown_attribute",
   "svelte_self_invalid_placement", "tag_invalid_name", "tag_invalid_placement",
   "textarea_invalid_content", "title_illegal_attribute", "title_invalid_content",
   "transition_conflict", "transition_duplicate", "typescript_invalid_feature", "unexpected_eof",
   "unexpected_reserved_word", "unterminated_string_constant", "void_element_invalid_content"]

/-- The compile warning codes of Annex C, in the order of the table
    (sec-diagnostics-catalogue-compile-warnings). -/
def compileWarnings : List String :=
  ["a11y_accesskey", "a11y_aria_activedescendant_has_tabindex", "a11y_aria_attributes",
   "a11y_autocomplete_valid", "a11y_autofocus", "a11y_click_events_have_key_events",
   "a11y_consider_explicit_label", "a11y_distracting_elements", "a11y_figcaption_index",
   "a11y_figcaption_parent", "a11y_hidden", "a11y_img_redundant_alt",
   "a11y_incorrect_aria_attribute_type", "a11y_incorrect_aria_attribute_type_boolean",
   "a11y_incorrect_aria_attribute_type_id", "a11y_incorrect_aria_attribute_type_idlist",
   "a11y_incorrect_aria_attribute_type_integer", "a11y_incorrect_aria_attribute_type_token",
   "a11y_incorrect_aria_attribute_type_tokenlist", "a11y_incorrect_aria_attribute_type_tristate",
   "a11y_interactive_supports_focus", "a11y_invalid_attribute", "a11y_label_has_associated_control",
   "a11y_media_has_caption", "a11y_misplaced_role", "a11y_misplaced_scope",
   "a11y_missing_attribute", "a11y_missing_content", "a11y_mouse_events_have_key_events",
   "a11y_no_abstract_role", "a11y_no_interactive_element_to_noninteractive_role",
   "a11y_no_noninteractive_element_interactions",
   "a11y_no_noninteractive_element_to_interactive_role", "a11y_no_noninteractive_tabindex",
   "a11y_no_redundant_roles", "a11y_no_static_element_interactions", "a11y_positive_tabindex",
   "a11y_role_has_required_aria_props", "a11y_role_supports_aria_props",
   "a11y_role_supports_aria_props_implicit", "a11y_unknown_aria_attribute", "a11y_unknown_role",
   "attribute_avoid_is", "attribute_global_event_reference", "attribute_illegal_colon",
   "attribute_invalid_property_name", "attribute_quoted", "bidirectional_control_characters",
   "bind_invalid_each_rest", "block_empty", "component_name_lowercase", "css_unused_selector",
   "custom_element_props_identifier", "element_implicitly_closed",
   "element_invalid_self_closing_tag", "event_directive_deprecated", "export_let_unused",
   "legacy_code", "legacy_component_creation", "node_invalid_placement_ssr", "non_reactive_update",
   "options_deprecated_accessors", "options_deprecated_immutable", "options_missing_custom_element",
   "options_removed_enable_sourcemap", "options_removed_hydratable",
   "options_removed_loop_guard_timeout", "options_renamed_ssr_dom", "perf_avoid_inline_class",
   "perf_avoid_nested_class", "reactive_declaration_invalid_placement",
   "reactive_declaration_module_script_dependency", "script_context_deprecated",
   "script_unknown_attribute", "slot_element_deprecated", "state_referenced_locally",
   "store_rune_conflict", "svelte_component_deprecated", "svelte_element_invalid_this",
   "svelte_self_deprecated", "unknown_code"]

/-- The table of a severity (sec-diagnostics-catalogue-compile-errors,
    sec-diagnostics-catalogue-compile-warnings). -/
def table : Severity → List String
  | .error => compileErrors
  | .warning => compileWarnings

/-! ## The form of a code (conformance.diag.code-form) -/

/-- A lower-case ASCII letter. -/
def Lower (c : Char) : Prop := 97 ≤ c.toNat ∧ c.toNat ≤ 122

/-- An ASCII digit. -/
def Digit (c : Char) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

instance (c : Char) : Decidable (Lower c) := inferInstanceAs (Decidable (_ ∧ _))
instance (c : Char) : Decidable (Digit c) := inferInstanceAs (Decidable (_ ∧ _))

/-- **conformance.diag.code-form**: a lower-case ASCII letter followed by lower-case ASCII letters,
    digits and `_` (the regular expression `^[a-z][a-z0-9_]*$`). -/
def CodeForm (s : String) : Prop :=
  ∃ c cs, s.toList = c :: cs ∧ Lower c ∧ ∀ d ∈ cs, Lower d ∨ Digit d ∨ d = '_'

/-- `CodeForm` as a test, for the lists. -/
def codeForm (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => decide (Lower c) && cs.all (fun d => decide (Lower d ∨ Digit d ∨ d = '_'))

theorem codeForm_iff (s : String) : codeForm s = true ↔ CodeForm s := by
  unfold codeForm CodeForm
  cases h : s.toList with
  | nil => simp
  | cons c cs => simp [and_assoc]

/-- The definition rejects the strings that are nearly codes: empty, with an upper-case letter, a
    digit or `_` in front, a hyphen, or a letter outside ASCII. -/
theorem codeForm_rejects : ∀ s ∈ ["", "Block_empty", "blockEmpty", "1st", "_x", "block-empty",
    "block empty", "caf\u00e9"], ¬ CodeForm s := by
  intro s hs
  rw [← codeForm_iff]
  revert s
  decide +kernel

theorem compile_forms : ∀ s ∈ compileErrors ++ compileWarnings, CodeForm s := by
  have h : ∀ s ∈ compileErrors ++ compileWarnings, codeForm s = true := by decide +kernel
  exact fun s hs => (codeForm_iff s).mp (h s hs)

/-- No code is both a compile error and a compile warning, and no code is listed twice. -/
theorem tables_nodup : (compileErrors ++ compileWarnings).Nodup := by decide +kernel

/-! ## The codes of the models -/

theorem code_mem (c : Code) : c.name ∈ table c.severity := by
  have h : ∀ n < 200, (Code.ofNat n).name ∈ table (Code.ofNat n).severity := by decide +kernel
  rw [← Code.ofNat_ctorIdx c]
  exact h _ (by cases c <;> decide)

theorem xcode_mem (c : XCode) : c.name ∈ table c.severity := by
  have h : ∀ n < 100, (XCode.ofNat n).name ∈ table (XCode.ofNat n).severity := by decide +kernel
  rw [← XCode.ofNat_ctorIdx c]
  exact h _ (by cases c <;> decide)

theorem ecode_mem (c : ECode) : c.name ∈ table c.severity := by cases c <;> decide +kernel

theorem a11yCode_mem (c : A11yCode) : c.name ∈ compileWarnings := by
  have h : ∀ n < 60, (A11yCode.ofNat n).name ∈ compileWarnings := by decide +kernel
  rw [← A11yCode.ofNat_ctorIdx c]
  exact h _ (by cases c <;> decide)

theorem ncode_mem (c : NCode) : c.name ∈ table c.severity := by cases c <;> decide +kernel

/-- **Every code that the static models can report is in the table of its severity**: the type
    `UCode` has no code outside Annex C. -/
theorem ucode_mem : ∀ k : UCode, k.name ∈ table k.severity
  | .base c => code_mem c
  | .ext c => xcode_mem c
  | .es c => ecode_mem c
  | .a11y c => a11yCode_mem c
  | .new c => ncode_mem c

theorem syntaxCodes_sub : ∀ c ∈ syntaxCodes, c ∈ compileErrors := by decide +kernel

/-! ## What the checks report -/

/-- The codes of the compile warnings of a component: those of the check that `check-unified` runs,
    and `css_unused_selector` for every element of `unused`, the complex selectors that the
    selector analysis of the library SvelteStyle reports (`SvelteStyle` package 17-styling-05,
    `reported`; css.unused.warning). -/
def componentWarnings {α : Type} (u : UInput) (c : Component) (unused : List α) : List String :=
  ((unifiedLate u c).filter (·.severity == .warning)).map (·.code.name) ++
    unused.map (fun _ => "css_unused_selector")

/-- The codes of the compile warnings of a Svelte module (`check-module-unified`). -/
def moduleWarnings (m : ModuleInput) (side : SideTable) (co : OptValue) (filtered : List String) :
    List String :=
  ((moduleFullLate m side co filtered).filter (·.severity == .warning)).map (·.code.name)

theorem warning_mem {ds : List UDiag} {k : String}
    (h : k ∈ (ds.filter (·.severity == .warning)).map (·.code.name)) : k ∈ compileWarnings := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  have hs := (List.mem_filter.mp hd).2
  have hm := ucode_mem d.code
  have : d.code.severity = .warning := by simpa [UDiag.severity] using hs
  rw [this] at hm
  exact hm

/-- **conformance.compiler.no-implementation-warnings**, for a component: every compile warning
    has a code that Annex C defines as the code of a compile warning, for all inputs. -/
theorem component_warnings_defined {α : Type} (u : UInput) (c : Component) (unused : List α)
    (k : String) (h : k ∈ componentWarnings u c unused) : k ∈ compileWarnings := by
  rcases List.mem_append.mp h with h | h
  · exact warning_mem h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    decide +kernel

/-- **conformance.compiler.no-implementation-warnings**, for a Svelte module. -/
theorem module_warnings_defined (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) (k : String) (h : k ∈ moduleWarnings m side co filtered) :
    k ∈ compileWarnings := warning_mem h

/-- The codes of the result of the early phase (sec-diagnostic-codes): the code of the syntax error,
    or the codes of the diagnostics. -/
def earlyCodes : EarlyU → List String
  | .syntaxError e => [e.code]
  | .checked _ ds => ds.map (·.code.name)

/-- **Every code of the early phase of a source text is a code of Annex C** (conformance.diag.code-form,
    sec-diagnostic-codes): for every source text and all answers of the oracles, the code of a syntax
    error is in the table of the compile errors, and the code of any other diagnostic is in the
    table of its severity. -/
theorem early_codes_defined (input : List Nat) (ts : Bool) (refs : SvelteSyntax.NamedRefs)
    (X XTs : SvelteSyntax.Ext) (D : SvelteSyntax.Full.DeclOracle) (u : UInput) :
    (∀ e, earlyUnified input ts refs X XTs D u = .syntaxError e → e.code ∈ compileErrors) ∧
    (∀ c ds, earlyUnified input ts refs X XTs D u = .checked c ds →
      ∀ d ∈ ds, d.code.name ∈ table d.severity) := by
  constructor
  · intro e h
    unfold earlyUnified at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i e' he
        cases h
        exact syntaxCodes_sub _ (syntaxErrorInt_mem _ _ _ _ _ he)
      · cases h
  · intro c ds _ d _
    exact ucode_mem d.code

/-- The codes of the early phase have the form of conformance.diag.code-form. -/
theorem early_codes_form (input : List Nat) (ts : Bool) (refs : SvelteSyntax.NamedRefs)
    (X XTs : SvelteSyntax.Ext) (D : SvelteSyntax.Full.DeclOracle) (u : UInput) :
    ∀ k ∈ earlyCodes (earlyUnified input ts refs X XTs D u), CodeForm k := by
  have h := early_codes_defined input ts refs X XTs D u
  intro k hk
  cases he : earlyUnified input ts refs X XTs D u with
  | syntaxError e =>
    rw [he] at hk
    obtain rfl := List.mem_singleton.mp hk
    exact compile_forms _ (List.mem_append_left _ (h.1 e he))
  | checked c ds =>
    rw [he] at hk
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hk
    have hm := ucode_mem d.code
    refine compile_forms _ (List.mem_append.mpr ?_)
    cases hs : d.code.severity <;> rw [hs] at hm
    · exact .inl hm
    · exact .inr hm

/-- The codes of the checks that the commands run have the form of conformance.diag.code-form. -/
theorem checks_form (d : UDiag) : CodeForm d.code.name := by
  have hm := ucode_mem d.code
  refine compile_forms _ (List.mem_append.mpr ?_)
  cases hs : d.code.severity <;> rw [hs] at hm
  · exact .inl hm
  · exact .inr hm

/-! ## The errors do not depend on the filter of the warnings -/

theorem checkAll_errors {syn : JsSyntax} {st : JsStatic} {jc : JsCodes} {co : OptValue}
    {c : Component} (f g : List String) {x : XDiagnostic} (h : x.severity = .error) :
    x ∈ checkAll syn st jc co f c ↔ x ∈ checkAll syn st jc co g c := by
  unfold checkAll
  dsimp only
  rw [List.mem_filter, List.mem_filter]
  simp only [h, show (Severity.error == Severity.warning) = false from rfl, Bool.false_and,
    Bool.not_false]

theorem full_errors (u : UInput) (c : Component) (f : List String) (d : UDiag)
    (hd : d.severity = .error) :
    d ∈ checkUnifiedFull { u with filtered := f } c ↔ d ∈ checkUnifiedFull u c := by
  unfold checkUnifiedFull checkUnified
  simp only [List.mem_append]
  refine or_congr (or_congr (or_congr (or_congr ?_ ?_) Iff.rfl) ?_) Iff.rfl
  · simp only [List.mem_map]
    constructor <;>
      (rintro ⟨x, hx, rfl⟩
       rw [UDiag.severity_ofX] at hd
       exact ⟨x, (checkAll_errors _ _ hd).mp hx, rfl⟩)
  · rw [List.mem_filter, List.mem_filter]
    have hk : ∀ x fl, keepW x fl d = true := by
      intro x fl
      simp only [keepW, hd, show (Severity.error == Severity.warning) = false from rfl,
        Bool.false_and, Bool.not_false]
    simp only [hk]
  · simp only [List.mem_map]
    constructor <;>
      (rintro ⟨x, _, rfl⟩
       cases hd)

/-- **Filtering warnings changes no error** (conformance.compiler.accept: a component is accepted
    "whether or not compile warnings are required for it"; options.compile.warning-filter): with
    any two sets of filtered codes, the check of a component reports the same errors, at the same
    spans; so filtering neither accepts a component that is rejected nor rejects one that is
    accepted. -/
theorem errors_unfiltered (u : UInput) (c : Component) (f : List String) (d : UDiag)
    (hd : d.severity = .error) :
    d ∈ unifiedLate { u with filtered := f } c ↔ d ∈ unifiedLate u c := by
  unfold unifiedLate
  rw [List.mem_append, List.mem_append, List.mem_filter, List.mem_filter, full_errors u c f d hd]
  refine or_congr Iff.rfl ?_
  simp only [List.mem_map, List.mem_filter]
  constructor <;>
    (rintro ⟨x, ⟨hx, _⟩, rfl⟩
     refine ⟨x, ⟨hx, ?_⟩, rfl⟩
     have hs : x.severity = .error := hd
     simp only [hs, show (Severity.error == Severity.warning) = false from rfl, Bool.false_and,
       Bool.not_false])

/-- `errors_unfiltered` for a Svelte module. -/
theorem module_errors_unfiltered (m : ModuleInput) (side : SideTable) (co : OptValue)
    (f g : List String) (d : UDiag) (hd : d.severity = .error) :
    d ∈ moduleFullLate m side co f ↔ d ∈ moduleFullLate m side co g := by
  unfold moduleFullLate
  rw [List.mem_append, List.mem_append, List.mem_filter, List.mem_filter]
  refine or_congr (and_congr ?_ Iff.rfl) Iff.rfl
  unfold checkModuleFull
  split
  · exact Iff.rfl
  · dsimp only
    rw [List.mem_filter, List.mem_filter]
    have hs : (d.code.severity == Severity.error) = true := by
      rw [show d.code.severity = .error from hd]; rfl
    simp only [hs, Bool.true_or]

end SvelteStatic.Pkg00Front08
