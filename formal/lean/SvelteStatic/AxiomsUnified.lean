/-
  Annex D.5 (SvelteStatic): axiom audit of the theorems of the unified check of rows 01, 02, 03 and
  Annex C (SvelteStatic/UnifiedTree.lean, UnifiedCodes.lean, UnifiedModule.lean, Unified.lean,
  UnifiedNames.lean, UnifiedFull.lean, UnifiedScopes.lean, UnifiedWF.lean, UnifiedEarly.lean;
  sec-annex-d-static-unified). Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  these files is listed here, in its order.
-/
import SvelteStatic.UnifiedCommand

open SvelteStatic.Unified


/-! ## SvelteStatic/UnifiedTree.lean -/

/-- info: 'SvelteStatic.Unified.nodesL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.nodesL_append

/-- info: 'SvelteStatic.Unified.mem_nodesL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.mem_nodesL

/-- info: 'SvelteStatic.Unified.nodes_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.nodes_eq

/-- info: 'SvelteStatic.Unified.sizeOf_lt_of_mem_children' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.sizeOf_lt_of_mem_children

/-- info: 'SvelteStatic.Unified.mem_nodes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.mem_nodes_iff

/-- info: 'SvelteStatic.Unified.mem_nodesL_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.mem_nodesL_iff

/-- info: 'SvelteStatic.Unified.Sub.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Unified.Sub.trans


/-! ## SvelteStatic/UnifiedCodes.lean -/

/-- info: 'SvelteStatic.Unified.UDiag.ofX_ofBase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Unified.UDiag.ofX_ofBase

/-- info: 'SvelteStatic.Unified.UDiag.severity_ofX' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.UDiag.severity_ofX


/-! ## SvelteStatic/UnifiedModule.lean -/

/-- info: 'SvelteStatic.Unified.traceGenOf_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.traceGenOf_some

/-- info: 'SvelteStatic.Unified.traceGen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.traceGen_iff

/-- info: 'SvelteStatic.Unified.mem_awaitHere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.mem_awaitHere

/-- info: 'SvelteStatic.Unified.mem_susp_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.mem_susp_iff

/-- info: 'SvelteStatic.Unified.derivedAwaitOf_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.derivedAwaitOf_some

/-- info: 'SvelteStatic.Unified.derivedAwait_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.derivedAwait_iff

/-- info: 'SvelteStatic.Unified.creationOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.creationOk_iff

/-- info: 'SvelteStatic.Unified.creationOf_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.creationOf_some

/-- info: 'SvelteStatic.Unified.moduleCreation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.moduleCreation_iff

/-- info: 'SvelteStatic.Unified.moduleCreation_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.moduleCreation_innermost

/-- info: 'SvelteStatic.Unified.checkModuleU_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkModuleU_keeps

/-- info: 'SvelteStatic.Unified.checkModuleU_traceGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkModuleU_traceGen

/-- info: 'SvelteStatic.Unified.checkModuleU_derivedAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkModuleU_derivedAwait

/-- info: 'SvelteStatic.Unified.checkModuleU_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkModuleU_creation


/-! ## SvelteStatic/Unified.lean -/

/-- info: 'SvelteStatic.Unified.opt_any_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.opt_any_iff

/-- info: 'SvelteStatic.Unified.compCreationOf_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.compCreationOf_some

/-- info: 'SvelteStatic.Unified.componentCreation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.componentCreation_iff

/-- info: 'SvelteStatic.Unified.checkUnified_checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_checkAll

/-- info: 'SvelteStatic.Unified.checkUnified_check_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_check_errors

/-- info: 'SvelteStatic.Unified.checkUnified_assign_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_assign_constant

/-- info: 'SvelteStatic.Unified.checkUnified_assign_script_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_assign_script_constant

/-- info: 'SvelteStatic.Unified.checkUnified_constRef_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_constRef_iff

/-- info: 'SvelteStatic.Unified.checkUnified_constRef_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_constRef_sync

/-- info: 'SvelteStatic.Unified.checkUnified_es_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_es_errors

/-- info: 'SvelteStatic.Unified.checkUnified_creation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_creation_iff

/-- info: 'SvelteStatic.Unified.componentCreation_of_analysis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.componentCreation_of_analysis

/-- info: 'SvelteStatic.Unified.checkUnified_a11y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_a11y


/-! ## SvelteStatic/UnifiedNames.lean -/

/-- info: 'SvelteStatic.Unified.simpleName_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.simpleName_no

/-- info: 'SvelteStatic.Unified.splitFirst_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.splitFirst_split

/-- info: 'SvelteStatic.Unified.splitFirst_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.splitFirst_none

/-- info: 'SvelteStatic.Unified.splitFirst_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.splitFirst_spec

/-- info: 'SvelteStatic.Unified.bangName_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.bangName_iff

/-- info: 'SvelteStatic.Unified.prefixedName_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.prefixedName_iff

/-- info: 'SvelteStatic.Unified.dashedName_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.dashedName_iff

/-- info: 'SvelteStatic.Unified.validName_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.validName_iff

/-- info: 'SvelteStatic.Unified.isIdPart_ne_dot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.isIdPart_ne_dot

/-- info: 'SvelteStatic.Unified.isIdStart_ne_dot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.isIdStart_ne_dot

/-- info: 'SvelteStatic.Unified.intercalate_dot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.intercalate_dot

/-- info: 'SvelteStatic.Unified.componentName_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.componentName_iff

/-- info: 'SvelteStatic.Unified.tagInvalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.tagInvalid_iff


/-! ## SvelteStatic/UnifiedFull.lean -/

/-- info: 'SvelteStatic.Unified.find_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.find_blank

/-- info: 'SvelteStatic.Unified.get_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.get_blank

/-- info: 'SvelteStatic.Unified.moduleRows_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.moduleRows_names

/-- info: 'SvelteStatic.Unified.foldlM_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.foldlM_congr

/-- info: 'SvelteStatic.Unified.validateModule_componentOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.validateModule_componentOnly

/-- info: 'SvelteStatic.Unified.validateModule_unrecognised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.validateModule_unrecognised

/-- info: 'SvelteStatic.Unified.foldlM_ok_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.foldlM_ok_all

/-- info: 'SvelteStatic.Unified.validateModule_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.validateModule_ok

/-- info: 'SvelteStatic.Unified.moduleConst_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.moduleConst_iff

/-- info: 'SvelteStatic.Unified.moduleConst_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.moduleConst_innermost

/-- info: 'SvelteStatic.Unified.checkModuleFull_options_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkModuleFull_options_error

/-- info: 'SvelteStatic.Unified.checkModuleFull_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkModuleFull_errors

/-- info: 'SvelteStatic.Unified.checkUnified_no_tagInvalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_no_tagInvalid

/-- info: 'SvelteStatic.Unified.checkUnifiedFull_tagInvalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnifiedFull_tagInvalid

/-- info: 'SvelteStatic.Unified.checkUnifiedFull_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnifiedFull_keeps


/-! ## SvelteStatic/UnifiedScopes.lean -/

/-- info: 'SvelteStatic.Unified.foldl_offsets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.foldl_offsets

/-- info: 'SvelteStatic.Unified.offsetsOf_getD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.offsetsOf_getD

/-- info: 'SvelteStatic.Unified.take_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.take_sum_le

/-- info: 'SvelteStatic.Unified.take_succ_sum' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.take_succ_sum

/-- info: 'SvelteStatic.Unified.scopeNumber_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.scopeNumber_pos

/-- info: 'SvelteStatic.Unified.scopeNumber_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.scopeNumber_le

/-- info: 'SvelteStatic.Unified.derivedNumber_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.derivedNumber_bounds

/-- info: 'SvelteStatic.Unified.derivedNumber_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.derivedNumber_eq_iff

/-- info: 'SvelteStatic.Unified.deriveStatic_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.deriveStatic_scopes

/-- info: 'SvelteStatic.Unified.mem_derivedEntries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.mem_derivedEntries

/-- info: 'SvelteStatic.Unified.find_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.find_entry

/-- info: 'SvelteStatic.Unified.derived_declScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.derived_declScope

/-- info: 'SvelteStatic.Unified.derived_declScope_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.derived_declScope_iff

/-- info: 'SvelteStatic.Unified.checkUnified_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_duplicate


/-! ## SvelteStatic/UnifiedWF.lean -/

/-- info: 'SvelteStatic.Unified.declSpans_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.declSpans_append

/-- info: 'SvelteStatic.Unified.declSpans_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.declSpans_nil

/-- info: 'SvelteStatic.Unified.declSpans_awaitItems' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.declSpans_awaitItems

/-- info: 'SvelteStatic.Unified.declSpans_names' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.declSpans_names

/-- info: 'SvelteStatic.Unified.declSpans_flatMap_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.declSpans_flatMap_nil

/-- info: 'SvelteStatic.Unified.nil_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Unified.nil_sub

/-- info: 'SvelteStatic.Unified.walk_declSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.walk_declSpans

/-- info: 'SvelteStatic.Unified.walkList_declSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.walkList_declSpans

/-- info: 'SvelteStatic.Unified.walkDecls_declSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.walkDecls_declSpans

/-- info: 'SvelteStatic.Unified.analyze_declSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.analyze_declSpans

/-- info: 'SvelteStatic.Unified.nodup_map_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.nodup_map_inj

/-- info: 'SvelteStatic.Unified.nodup_flatMap_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.nodup_flatMap_part

/-- info: 'SvelteStatic.Unified.nodup_flatMap_disj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.nodup_flatMap_disj

/-- info: 'SvelteStatic.Unified.decl_mem_nameSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.decl_mem_nameSpans

/-- info: 'SvelteStatic.Unified.spansNameScopes_of_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.spansNameScopes_of_wf

/-- info: 'SvelteStatic.Unified.checkUnified_duplicate_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_duplicate_wf

/-- info: 'SvelteStatic.Unified.checkUnified_duplicate_of_analysis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.checkUnified_duplicate_of_analysis


/-! ## SvelteStatic/UnifiedEarly.lean -/

/-- info: 'SvelteStatic.Unified.earlyUnified_syntaxError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.earlyUnified_syntaxError_iff

/-- info: 'SvelteStatic.Unified.earlyUnified_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.earlyUnified_checked

/-- info: 'SvelteStatic.Unified.earlyUnified_tagInvalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Unified.earlyUnified_tagInvalid
