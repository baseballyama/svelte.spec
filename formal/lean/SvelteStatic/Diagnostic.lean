/-
  Annex D.3 (SvelteStatic): diagnostic codes and diagnostics.
  The codes are the compile error and compile warning codes of Annex C
  (sec-diagnostics-catalogue-compile-errors, sec-diagnostics-catalogue-compile-warnings) that the
  model decides; every other code of Annex C is outside the formalized subset
  (spec/93-annex-d-formal/05-static.md, sec-annex-d-static-coverage).
-/
import SvelteCore

namespace SvelteStatic

open SvelteCore

/-- Whether a diagnostic is a compile error (the source text is rejected) or a compile warning
    (sec-diagnostic-codes). -/
inductive Severity where
  | error
  | warning
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The diagnostic codes that the model decides (Annex C, sec-diagnostics-catalogue). Each
    constructor is the code of the same name with `_` written as in Annex C (see `Code.name`);
    the clause that defines it is cited where the check is defined (`SvelteStatic/Checks.lean`). -/
inductive Code where
  -- compile errors
  | animation_duplicate | animation_invalid_placement | animation_missing_key
  | attribute_invalid_event_handler | attribute_invalid_sequence_expression
  | attribute_unquoted_sequence
  | bind_group_invalid_expression | bind_group_invalid_snippet_parameter
  | bind_invalid_expression | bind_invalid_parens | bind_invalid_value
  | bindable_invalid_location | block_unexpected_character | component_invalid_directive
  | const_tag_invalid_placement | constant_assignment | constant_binding
  | declaration_duplicate | declaration_duplicate_module_import
  | declaration_tag_no_legacy_mode | derived_invalid_export
  | dollar_binding_invalid | dollar_prefix_invalid
  | each_item_invalid_assignment | each_key_without_as | effect_invalid_placement
  | event_handler_invalid_component_modifier | experimental_async | export_undefined
  | global_reference_invalid | host_invalid_placement | illegal_await_expression
  | illegal_element_attribute | import_svelte_internal_forbidden
  | inspect_trace_generator | inspect_trace_invalid_placement | invalid_arguments_usage
  | legacy_await_invalid | legacy_export_invalid | legacy_props_invalid
  | legacy_reactive_statement_invalid | legacy_rest_props_invalid
  | mixed_event_handler_syntaxes | module_illegal_default_export
  | props_duplicate | props_id_invalid_placement | props_illegal_name
  | props_invalid_identifier | props_invalid_pattern | props_invalid_placement
  | rune_invalid_arguments | rune_invalid_arguments_length | rune_invalid_computed_property
  | rune_invalid_name | rune_invalid_spread | rune_missing_parentheses | rune_removed
  | rune_renamed | runes_mode_invalid_import
  | snippet_conflict | snippet_parameter_assignment | snippet_shadowing_prop
  | state_invalid_export | state_invalid_placement
  | store_invalid_scoped_subscription | store_invalid_subscription
  | style_directive_invalid_modifier | svelte_body_illegal_attribute
  | svelte_boundary_invalid_attribute | svelte_boundary_invalid_attribute_value
  | svelte_head_illegal_attribute | svelte_meta_duplicate | svelte_meta_invalid_content
  | svelte_meta_invalid_placement | textarea_invalid_content
  | title_illegal_attribute | title_invalid_content | transition_conflict | transition_duplicate
  -- compile errors of Annex B and of the directives (sec-annex-b-legacy)
  | directive_invalid_value | directive_missing_name
  | event_handler_invalid_modifier | event_handler_invalid_modifier_combination
  | let_directive_invalid_placement | let_directive_snippet_conflict | reactive_declaration_cycle
  | slot_attribute_duplicate | slot_attribute_invalid | slot_attribute_invalid_placement
  | slot_default_duplicate | slot_element_invalid_attribute | slot_element_invalid_name
  | slot_element_invalid_name_default | slot_snippet_conflict | snippet_invalid_export
  | svelte_component_invalid_this | svelte_component_missing_this
  | svelte_fragment_invalid_attribute | svelte_fragment_invalid_placement
  | svelte_self_invalid_placement | svelte_element_missing_this
  | attribute_duplicate | svelte_options_invalid_attribute | svelte_options_unknown_attribute
  | svelte_options_deprecated_tag | svelte_options_invalid_attribute_value
  -- compile warnings
  | attribute_avoid_is | attribute_global_event_reference | block_empty
  | event_directive_deprecated | non_reactive_update
  | options_deprecated_accessors | options_deprecated_immutable
  | script_context_deprecated | script_unknown_attribute | store_rune_conflict
  | svelte_component_deprecated | svelte_element_invalid_this | svelte_self_deprecated
  | export_let_unused | reactive_declaration_invalid_placement
  | reactive_declaration_module_script_dependency | slot_element_deprecated
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

namespace Code

/-- The severity of a code (Annex C groups each code as a compile error or a compile warning). -/
def severity : Code → Severity
  | attribute_avoid_is | attribute_global_event_reference | block_empty
  | event_directive_deprecated | non_reactive_update
  | options_deprecated_accessors | options_deprecated_immutable
  | script_context_deprecated | script_unknown_attribute | store_rune_conflict
  | svelte_component_deprecated | svelte_element_invalid_this | svelte_self_deprecated
  | export_let_unused | reactive_declaration_invalid_placement
  | reactive_declaration_module_script_dependency | slot_element_deprecated =>
    .warning
  | _ => .error

/-- The code as Annex C writes it: the constructor name (derived `ToJson` gives the same string). -/
def name (c : Code) : String :=
  match Lean.toJson c with
  | .str s => s
  | _ => ""

end Code

/-- A diagnostic: a code, reported for the node (or binding, or reference) with the span `span`
    (sec-diagnostic-codes; positions are implementation-defined, the code is normative). -/
structure Diagnostic where
  code : Code
  span : Span
deriving Repr, DecidableEq, Inhabited

namespace Diagnostic

/-- The severity of the diagnostic's code (sec-diagnostics-catalogue-compile-errors,
    sec-diagnostics-catalogue-compile-warnings). -/
def severity (d : Diagnostic) : Severity := d.code.severity

/-- The JSON form of a diagnostic: `{"code": name, "severity": ..., "span": ...}`
    (sec-annex-d-static-executable). -/
def toJson (d : Diagnostic) : Lean.Json :=
  Lean.Json.mkObj [("code", Lean.Json.str d.code.name), ("severity", Lean.toJson d.severity),
    ("span", Lean.toJson d.span)]

end Diagnostic

end SvelteStatic
