/-
  Annex D.12 (SvelteElements), package 00-front-12: axiom audit of the files `SvelteElements/Pkg00Front12*.lean`. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond the standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). Every theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg00Front12Command
import SvelteElements.Pkg00Front12Compile
import SvelteElements.Pkg00Front12Examples
import SvelteElements.Pkg00Front12Ext
import SvelteElements.Pkg00Front12Module
import SvelteElements.Pkg00Front12Verdict

/-- info: 'SvelteElements.Pkg00Front12.verdict_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.verdict_ok

/-- info: 'SvelteElements.Pkg00Front12.moduleOutcome_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.moduleOutcome_ok

/-- info: 'SvelteElements.Pkg00Front12.component_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.component_iff

/-- info: 'SvelteElements.Pkg00Front12.component_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.component_none

/-- info: 'SvelteElements.Pkg00Front12.second_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.second_iff

/-- info: 'SvelteElements.Pkg00Front12.syntax_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.syntax_sound

/-- info: 'SvelteElements.Pkg00Front12.endTag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.endTag_iff

/-- info: 'SvelteElements.Pkg00Front12.codes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.codes_sound

/-- info: 'SvelteElements.Pkg00Front12.codes_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.codes_complete

/-- info: 'SvelteElements.Pkg00Front12.outcome_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.outcome_accepted

/-- info: 'SvelteElements.Pkg00Front12.outcome_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.outcome_rejected

/-- info: 'SvelteElements.Pkg00Front12.unmatched_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.unmatched_required

/-- info: 'SvelteElements.Pkg00Front12.compile_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.compile_accept

/-- info: 'SvelteElements.Pkg00Front12.compile_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.compile_reject

/-- info: 'SvelteElements.Pkg00Front12.compile_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.compile_code

/-- info: 'SvelteElements.Pkg00Front12.compile_code_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.compile_code_only

/-- info: 'SvelteElements.Pkg00Front12.no_extra_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.no_extra_syntax

/-- info: 'SvelteElements.Pkg00Front12.unknown_block_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.unknown_block_rejected

/-- info: 'SvelteElements.Pkg00Front12.moduleCodes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.moduleCodes_sound

/-- info: 'SvelteElements.Pkg00Front12.moduleCodes_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.moduleCodes_complete

/-- info: 'SvelteElements.Pkg00Front12.module_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_accept

/-- info: 'SvelteElements.Pkg00Front12.module_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_reject

/-- info: 'SvelteElements.Pkg00Front12.module_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_code

/-- info: 'SvelteElements.Pkg00Front12.module_code_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_code_only

/-- info: 'SvelteElements.Pkg00Front12.module_no_extra_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_no_extra_syntax

/-- info: 'SvelteElements.Pkg00Front12.call_severity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.call_severity

/-- info: 'SvelteElements.Pkg00Front12.prog_severity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.prog_severity

/-- info: 'SvelteElements.Pkg00Front12.fault_severity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.fault_severity

/-- info: 'SvelteElements.Pkg00Front12.early_severity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.early_severity

/-- info: 'SvelteElements.Pkg00Front12.module_severity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_severity

/-- info: 'SvelteElements.Pkg00Front12.codes_covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.codes_covered

/-- info: 'SvelteElements.Pkg00Front12.ext_codes_covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.ext_codes_covered

/-- info: 'SvelteElements.Pkg00Front12.Examples.ok_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.Examples.ok_of

/-- info: 'SvelteElements.Pkg00Front12.has_ofX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.has_ofX

/-- info: 'SvelteElements.Pkg00Front12.has_ofBase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.has_ofBase

/-- info: 'SvelteElements.Pkg00Front12.mem_drop_one_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.mem_drop_one_filter

/-- info: 'SvelteElements.Pkg00Front12.structure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.structure_iff

/-- info: 'SvelteElements.Pkg00Front12.attribute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.attribute_iff

/-- info: 'SvelteElements.Pkg00Front12.cssOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.cssOk_iff

/-- info: 'SvelteElements.Pkg00Front12.elementOk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.elementOk_iff

/-- info: 'SvelteElements.Pkg00Front12.rendererOk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.rendererOk_iff

/-- info: 'SvelteElements.Pkg00Front12.option_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.option_sound

/-- info: 'SvelteElements.Pkg00Front12.option_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.option_complete

/-- info: 'SvelteElements.Pkg00Front12.tag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.tag_iff

/-- info: 'SvelteElements.Pkg00Front12.attr_finding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.attr_finding

/-- info: 'SvelteElements.Pkg00Front12.attr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.attr_iff

/-- info: 'SvelteElements.Pkg00Front12.placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.placement_iff

/-- info: 'SvelteElements.Pkg00Front12.event_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.event_iff

/-- info: 'SvelteElements.Pkg00Front12.await_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.await_iff

/-- info: 'SvelteElements.Pkg00Front12.asyncDiags_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.asyncDiags_code

/-- info: 'SvelteElements.Pkg00Front12.async_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.async_name

/-- info: 'SvelteElements.Pkg00Front12.async_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.async_iff

/-- info: 'SvelteElements.Pkg00Front12.target_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.target_iff

/-- info: 'SvelteElements.Pkg00Front12.renderer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.renderer_iff

/-- info: 'SvelteElements.Pkg00Front12.usage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.usage_iff

/-- info: 'SvelteElements.Pkg00Front12.invalidConstruct_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.invalidConstruct_iff

/-- info: 'SvelteElements.Pkg00Front12.typescript_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.typescript_iff

/-- info: 'SvelteElements.Pkg00Front12.sheet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.sheet_iff

/-- info: 'SvelteElements.Pkg00Front12.style_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.style_iff

/-- info: 'SvelteElements.Pkg00Front12.elementName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.elementName_iff

/-- info: 'SvelteElements.Pkg00Front12.constReference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.constReference_iff

/-- info: 'SvelteElements.Pkg00Front12.empty_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.empty_options

/-- info: 'SvelteElements.Pkg00Front12.module_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_name_iff

/-- info: 'SvelteElements.Pkg00Front12.mem_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.mem_names

/-- info: 'SvelteElements.Pkg00Front12.scope_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.scope_diags

/-- info: 'SvelteElements.Pkg00Front12.module_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_sound

/-- info: 'SvelteElements.Pkg00Front12.module_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.module_complete

/-- info: 'SvelteElements.Pkg00Front12.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.check_iff

/-- info: 'SvelteElements.Pkg00Front12.mem_codesOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.mem_codesOf

/-- info: 'SvelteElements.Pkg00Front12.mem_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.mem_base

/-- info: 'SvelteElements.Pkg00Front12.mem_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.mem_ext

/-- info: 'SvelteElements.Pkg00Front12.isError_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.isError_iff

/-- info: 'SvelteElements.Pkg00Front12.CompInput.okB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.CompInput.okB_iff

/-- info: 'SvelteElements.Pkg00Front12.early_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.early_sound

/-- info: 'SvelteElements.Pkg00Front12.early_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.early_complete

/-- info: 'SvelteElements.Pkg00Front12.compile_unmatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.compile_unmatched

/-- info: 'SvelteElements.Pkg00Front12.component_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.component_shape

/-- info: 'SvelteElements.Pkg00Front12.other_codes_covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.other_codes_covered

/-- info: 'SvelteElements.Pkg00Front12.carried_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.carried_code

/-- info: 'SvelteElements.Pkg00Front12.unknown_block_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front12.unknown_block_code
