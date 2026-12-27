/-
  Annex D.12 (SvelteElements): axiom audit of the package 01-source-text-11, in the form of
  sec-annex-d-lean-checking. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
-/
import SvelteElements.Pkg01SourceText11Examples

/-- info: 'SvelteElements.Pkg01SourceText11.find_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.find_at

/-- info: 'SvelteElements.Pkg01SourceText11.at_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.at_get

/-- info: 'SvelteElements.Pkg01SourceText11.at_of_asFn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.at_of_asFn

/-- info: 'SvelteElements.Pkg01SourceText11.at_not_function' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.at_not_function

/-- info: 'SvelteElements.Pkg01SourceText11.keys_atProps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.keys_atProps

/-- info: 'SvelteElements.Pkg01SourceText11.keys_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.keys_at

/-- info: 'SvelteElements.Pkg01SourceText11.bind_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.bind_ok

/-- info: 'SvelteElements.Pkg01SourceText11.bind_error' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.bind_error

/-- info: 'SvelteElements.Pkg01SourceText11.callsOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.callsOf_append

/-- info: 'SvelteElements.Pkg01SourceText11.evaluate_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.evaluate_eq

/-- info: 'SvelteElements.Pkg01SourceText11.resolveCss_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.resolveCss_result

/-- info: 'SvelteElements.Pkg01SourceText11.resolveRunes_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.resolveRunes_result

/-- info: 'SvelteElements.Pkg01SourceText11.resolveCe_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.resolveCe_result

/-- info: 'SvelteElements.Pkg01SourceText11.resolveRenderer_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.resolveRenderer_result

/-- info: 'SvelteElements.Pkg01SourceText11.css_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.css_calls

/-- info: 'SvelteElements.Pkg01SourceText11.runes_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.runes_calls

/-- info: 'SvelteElements.Pkg01SourceText11.ce_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.ce_calls

/-- info: 'SvelteElements.Pkg01SourceText11.renderer_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.renderer_calls

/-- info: 'SvelteElements.Pkg01SourceText11.callsOf_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.callsOf_runes

/-- info: 'SvelteElements.Pkg01SourceText11.resolve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.resolve_spec

/-- info: 'SvelteElements.Pkg01SourceText11.isOption_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.isOption_ext

/-- info: 'SvelteElements.Pkg01SourceText11.mem_rest_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.mem_rest_not

/-- info: 'SvelteElements.Pkg01SourceText11.option_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.option_mem

/-- info: 'SvelteElements.Pkg01SourceText11.error_codes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.error_codes

/-- info: 'SvelteElements.Pkg01SourceText11.rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.rejects

/-- info: 'SvelteElements.Pkg01SourceText11.rejects_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.rejects_module

/-- info: 'SvelteElements.Pkg01SourceText11.nested_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.nested_unknown

/-- info: 'SvelteElements.Pkg01SourceText11.nested_unknown_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.nested_unknown_inv

/-- info: 'SvelteElements.Pkg01SourceText11.unrecognised_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.unrecognised_iff

/-- info: 'SvelteElements.Pkg01SourceText11.unrecognised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.unrecognised

/-- info: 'SvelteElements.Pkg01SourceText11.unrecognised_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.unrecognised_module

/-- info: 'SvelteElements.Pkg01SourceText11.get_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.get_undefined

/-- info: 'SvelteElements.Pkg01SourceText11.badRenderer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.badRenderer_iff

/-- info: 'SvelteElements.Pkg01SourceText11.mem_rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.mem_rows_iff

/-- info: 'SvelteElements.Pkg01SourceText11.invalid_fault_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.invalid_fault_iff

/-- info: 'SvelteElements.Pkg01SourceText11.invalid_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.invalid_value

/-- info: 'SvelteElements.Pkg01SourceText11.invalid_value_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.invalid_value_module

/-- info: 'SvelteElements.Pkg01SourceText11.renderer_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.renderer_value

/-- info: 'SvelteElements.Pkg01SourceText11.renderer_value_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.renderer_value_module

/-- info: 'SvelteElements.Pkg01SourceText11.removed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.removed_iff

/-- info: 'SvelteElements.Pkg01SourceText11.removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.removed

/-- info: 'SvelteElements.Pkg01SourceText11.invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.invalid_iff

/-- info: 'SvelteElements.Pkg01SourceText11.Invalid.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.Invalid.rejected

/-- info: 'SvelteElements.Pkg01SourceText11.calls_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.calls_eq

/-- info: 'SvelteElements.Pkg01SourceText11.cssMode_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.cssMode_none

/-- info: 'SvelteElements.Pkg01SourceText11.asBool_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.asBool_none

/-- info: 'SvelteElements.Pkg01SourceText11.css_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.css_value

/-- info: 'SvelteElements.Pkg01SourceText11.css_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.css_function

/-- info: 'SvelteElements.Pkg01SourceText11.custom_element_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.custom_element_function

/-- info: 'SvelteElements.Pkg01SourceText11.renderer_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.renderer_function

/-- info: 'SvelteElements.Pkg01SourceText11.get_cons_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.get_cons_ne

/-- info: 'SvelteElements.Pkg01SourceText11.get_cons_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.get_cons_self

/-- info: 'SvelteElements.Pkg01SourceText11.oget_cons_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.oget_cons_ne

/-- info: 'SvelteElements.Pkg01SourceText11.oget_cons_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.oget_cons_self

/-- info: 'SvelteElements.Pkg01SourceText11.validate_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.validate_cons

/-- info: 'SvelteElements.Pkg01SourceText11.compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.compile_eq

/-- info: 'SvelteElements.Pkg01SourceText11.css_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.css_unused

/-- info: 'SvelteElements.Pkg01SourceText11.renderer_function_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.renderer_function_unused

/-- info: 'SvelteElements.Pkg01SourceText11.removed_codes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.removed_codes

/-- info: 'SvelteElements.Pkg01SourceText11.passes_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.passes_warning

/-- info: 'SvelteElements.Pkg01SourceText11.removed_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.removed_warning

/-- info: 'SvelteElements.Pkg01SourceText11.validate_removed_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.validate_removed_cons

/-- info: 'SvelteElements.Pkg01SourceText11.removed_option_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.removed_option_inert

/-- info: 'SvelteElements.Pkg01SourceText11.deprecated_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.deprecated_warning

/-- info: 'SvelteElements.Pkg01SourceText11.deprecated_codes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.deprecated_codes

/-- info: 'SvelteElements.Pkg01SourceText11.filtered_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.filtered_not_reported

/-- info: 'SvelteElements.Pkg01SourceText11.filtered_not_reported_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.filtered_not_reported_module

/-- info: 'SvelteElements.Pkg01SourceText11.option_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.option_error

/-- info: 'SvelteElements.Pkg01SourceText11.validate_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.validate_filter

/-- info: 'SvelteElements.Pkg01SourceText11.validateModule_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.validateModule_filter

/-- info: 'SvelteElements.Pkg01SourceText11.warning_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.warning_filter

/-- info: 'SvelteElements.Pkg01SourceText11.warning_filter_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.warning_filter_module

/-- info: 'SvelteElements.Pkg01SourceText11.staticLit_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.staticLit_of

/-- info: 'SvelteElements.Pkg01SourceText11.attrBool_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.attrBool_of

/-- info: 'SvelteElements.Pkg01SourceText11.attrNs_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.attrNs_of

/-- info: 'SvelteElements.Pkg01SourceText11.effective_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.effective_eq

/-- info: 'SvelteElements.Pkg01SourceText11.element_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.element_wins

/-- info: 'SvelteElements.Pkg01SourceText11.compile_option_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.compile_option_used

/-- info: 'SvelteElements.Pkg01SourceText11.findSome_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.findSome_value

/-- info: 'SvelteElements.Pkg01SourceText11.optionAttribute_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.optionAttribute_eq

/-- info: 'SvelteElements.Pkg01SourceText11.bareShape_literal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.bareShape_literal

/-- info: 'SvelteElements.Pkg01SourceText11.chunk_of_single' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.chunk_of_single

/-- info: 'SvelteElements.Pkg01SourceText11.attrBool_of_staticBool' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.attrBool_of_staticBool

/-- info: 'SvelteElements.Pkg01SourceText11.mode_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.mode_effective

/-- info: 'SvelteElements.Pkg01SourceText11.legacy_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.legacy_effective

/-- info: 'SvelteElements.Pkg01SourceText11.fold_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.fold_ns

/-- info: 'SvelteElements.Pkg01SourceText11.fold_pw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.fold_pw

/-- info: 'SvelteElements.Pkg01SourceText11.render_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.render_effective

/-- info: 'SvelteElements.Pkg01SourceText11.mem_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.mem_bind

/-- info: 'SvelteElements.Pkg01SourceText11.resolve_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.resolve_arg

/-- info: 'SvelteElements.Pkg01SourceText11.compile_calls_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.compile_calls_sub

/-- info: 'SvelteElements.Pkg01SourceText11.calls_filename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.calls_filename

/-- info: 'SvelteElements.Pkg01SourceText11.option_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.option_warnings

/-- info: 'SvelteElements.Pkg01SourceText11.rejected_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.rejected_only

/-- info: 'SvelteElements.Pkg01SourceText11.renderer_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.renderer_result

/-- info: 'SvelteElements.Pkg01SourceText11.css_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.css_effective

/-- info: 'SvelteElements.Pkg01SourceText11.every_warning_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.every_warning_filtered

/-- info: 'SvelteElements.Pkg01SourceText11.filter_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.filter_effective

/-- info: 'SvelteElements.Pkg01SourceText11.source_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText11.source_filter
