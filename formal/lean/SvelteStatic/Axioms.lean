/-
  Annex D.3 (SvelteStatic): axiom audit (sec-annex-d-static-theorems). Each `#guard_msgs` fails the
  build if a theorem of `SvelteStatic/Theorems.lean` depends on anything beyond Lean's standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the
  library is listed here, in the order of SvelteStatic/Theorems.lean, SvelteStatic/Graph.lean,
  SvelteStatic/RuleTheorems.lean and SvelteStatic/FromSource.lean.
-/
import SvelteStatic.Theorems
import SvelteStatic.RuleTheorems
import SvelteStatic.FromSource
import SvelteStatic.LocalConst

open SvelteCore SvelteStatic

/-- info: 'SvelteStatic.resolve_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_sound

/-- info: 'SvelteStatic.resolve_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_complete

/-- info: 'SvelteStatic.resolve_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_iff

/-- info: 'SvelteStatic.Resolves.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Resolves.unique

/-- info: 'SvelteStatic.resolve_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_eq_none_iff

/-- info: 'SvelteStatic.resolve_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_total

/-- info: 'SvelteStatic.resolve_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_innermost

/-- info: 'SvelteStatic.resolve_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_name

/-- info: 'SvelteStatic.resolve_append_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_append_of_none

/-- info: 'SvelteStatic.NestedIn.cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms NestedIn.cons

/-- info: 'SvelteStatic.NestedIn.here' depends on axioms: [propext] -/
#guard_msgs in #print axioms NestedIn.here

/-- info: 'SvelteStatic.visitNodes_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms visitNodes_nested

/-- info: 'SvelteStatic.fragVisits_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fragVisits_env

/-- info: 'SvelteStatic.attrFrags_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms attrFrags_env

/-- info: 'SvelteStatic.nodeFrags_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodeFrags_env

/-- info: 'SvelteStatic.fragOccs_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fragOccs_env

/-- info: 'SvelteStatic.template_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms template_resolve

/-- info: 'SvelteStatic.determineMode_option_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms determineMode_option_true

/-- info: 'SvelteStatic.determineMode_option_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms determineMode_option_false

/-- info: 'SvelteStatic.determineMode_runes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms determineMode_runes_iff

/-- info: 'SvelteStatic.checkDeclaredName_exempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkDeclaredName_exempt

/-- info: 'SvelteStatic.checkDeclaredName_dollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkDeclaredName_dollar

/-- info: 'SvelteStatic.checkDeclaredName_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkDeclaredName_prefix

/-- info: 'SvelteStatic.checkDeclaredName_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkDeclaredName_plain

/-- info: 'SvelteStatic.isStoreSubscription_runes_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isStoreSubscription_runes_false

/-- info: 'SvelteStatic.isStoreSubscription_not_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isStoreSubscription_not_rune

/-- info: 'SvelteStatic.isStoreSubscription_undeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isStoreSubscription_undeclared

/-- info: 'SvelteStatic.resolve_instanceScopeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve_instanceScopeEnv

/-- info: 'SvelteStatic.isStoreSubscription_eq_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isStoreSubscription_eq_candidate

/-- info: 'SvelteStatic.legacy_dollar_isStoreSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legacy_dollar_isStoreSub

/-- info: 'SvelteStatic.validStatePlacement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validStatePlacement_iff

/-- info: 'SvelteStatic.validStatePlacement_constTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validStatePlacement_constTag

/-- info: 'SvelteStatic.placementCode_constTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms placementCode_constTag

/-- info: 'SvelteStatic.runeDiags_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runeDiags_call

/-- info: 'SvelteStatic.suppressed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suppressed_error

/-- info: 'SvelteStatic.mem_check_of_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_check_of_checkRunes

/-- info: 'SvelteStatic.check_constTag_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_constTag_state

/-- info: 'SvelteStatic.argsAllowed_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms argsAllowed_state

/-- info: 'SvelteStatic.argsAllowed_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms argsAllowed_derived

/-- info: 'SvelteStatic.argsAllowed_inspect' depends on axioms: [propext] -/
#guard_msgs in #print axioms argsAllowed_inspect

/-- info: 'SvelteStatic.checkAssignments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkAssignments_iff

/-- info: 'SvelteStatic.isLetPropsId_eq_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isLetPropsId_eq_false

/-- info: 'SvelteStatic.constantForm_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms constantForm_ne

/-- info: 'SvelteStatic.assignCode_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assignCode_constant

/-- info: 'SvelteStatic.assignCode_bind_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assignCode_bind_constant

/-- info: 'SvelteStatic.assignCode_snippetParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assignCode_snippetParam

/-- info: 'SvelteStatic.assignCode_eachItem_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assignCode_eachItem_runes

/-- info: 'SvelteStatic.assignCode_eachItem_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assignCode_eachItem_legacy

/-- info: 'SvelteStatic.mem_check_of_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_check_of_checkAssignments

/-- info: 'SvelteStatic.check_assign_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_assign_constant

/-- info: 'SvelteStatic.check_assign_eachItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_assign_eachItem

/-- info: 'SvelteStatic.checkGlobalRefs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkGlobalRefs_iff

/-- info: 'SvelteStatic.checkArguments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkArguments_iff

/-- info: 'SvelteStatic.rejects_iff_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rejects_iff_errors

/-! ## SvelteStatic/Graph.lean -/

/-- info: 'SvelteStatic.Graph.mem_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.mem_uniq

/-- info: 'SvelteStatic.Graph.nodup_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.nodup_uniq

/-- info: 'SvelteStatic.Graph.length_le_of_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.length_le_of_nodup

/-- info: 'SvelteStatic.Graph.findNew_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.findNew_none

/-- info: 'SvelteStatic.Graph.findNew_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.findNew_some

/-- info: 'SvelteStatic.Graph.saturate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.saturate_sound

/-- info: 'SvelteStatic.Graph.mem_vertices_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Graph.mem_vertices_fst

/-- info: 'SvelteStatic.Graph.mem_vertices_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Graph.mem_vertices_snd

/-- info: 'SvelteStatic.Graph.mem_allPairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Graph.mem_allPairs

/-- info: 'SvelteStatic.Graph.saturate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.saturate_closed

/-- info: 'SvelteStatic.Graph.subset_saturate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.subset_saturate

/-- info: 'SvelteStatic.Graph.transGen_mem' does not depend on any axioms -/
#guard_msgs in #print axioms Graph.transGen_mem

/-- info: 'SvelteStatic.Graph.mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.mem_closure

/-- info: 'SvelteStatic.Graph.hasCycle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.hasCycle_iff

/-! ## SvelteStatic/RuleTheorems.lean -/

/-- info: 'SvelteStatic.mem_check_of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_check_of_base

/-- info: 'SvelteStatic.mem_check_of_checkClassNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_check_of_checkClassNames

/-- info: 'SvelteStatic.errors_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms errors_check

/-- info: 'SvelteStatic.mem_laterDups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_laterDups

/-- info: 'SvelteStatic.check_function_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_function_duplicate

/-- info: 'SvelteStatic.check_attribute_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_attribute_duplicate

/-- info: 'SvelteStatic.mem_classNameDiags' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_classNameDiags

/-- info: 'SvelteStatic.checkClassNames_classRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkClassNames_classRef

/-- info: 'SvelteStatic.mem_reactiveEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_reactiveEdges

/-- info: 'SvelteStatic.check_classRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_classRef

/-- info: 'SvelteStatic.reactiveStatements_of_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reactiveStatements_of_edge

/-- info: 'SvelteStatic.checkLegacy_cycle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkLegacy_cycle_iff

/-- info: 'SvelteStatic.check_reactive_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_reactive_cycle

/-- info: 'SvelteStatic.check_forAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_forAwait

/-- info: 'SvelteStatic.check_bind_arrow_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_bind_arrow_await

/-- info: 'SvelteStatic.check_bind_arrow_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_bind_arrow_legacy

/-- info: 'SvelteStatic.isIdentifierName_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isIdentifierName_ascii

/-! ## SvelteStatic/FromSource.lean -/

/-- info: 'SvelteStatic.early_syntaxError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms early_syntaxError_iff

/-- info: 'SvelteStatic.early_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms early_checked

/-- info: 'SvelteStatic.early_rejects_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms early_rejects_iff

/-- info: 'SvelteStatic.mem_localConstDiags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.mem_localConstDiags

/-- info: 'SvelteStatic.Es.mem_localConstSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Es.mem_localConstSpans
