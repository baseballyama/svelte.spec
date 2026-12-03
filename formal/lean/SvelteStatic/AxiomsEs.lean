/-
  Annex D.5 (SvelteStatic): axiom audit of the theorems about the scope analysis of JavaScript
  fragments and the codes decided over ECMAScript syntax trees (SvelteStatic/EsTheorems.lean,
  SvelteStatic/EsCodesTheorems.lean, SvelteStatic/EsFnTheorems.lean, sec-annex-d-static-es), and
  of the completeness of the checked elements of the accessibility diagnostics
  (SvelteStatic/A11yComplete.lean). Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx` or `Lean.ofReduceBool`. Every theorem of these files is listed here, in
  their order (110 theorems).
-/
import SvelteStatic.EsTheorems
import SvelteStatic.EsCodesTheorems
import SvelteStatic.EsFnTheorems
import SvelteStatic.A11yComplete

open SvelteCore SvelteStatic SvelteStatic.Es

/-- info: 'SvelteStatic.Es.Ok.lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ok.lift

/-- info: 'SvelteStatic.Es.okAll_lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms okAll_lift

/-- info: 'SvelteStatic.Es.okAll_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms okAll_append

/-- info: 'SvelteStatic.Es.okAll_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms okAll_nil

/-- info: 'SvelteStatic.Es.ok_here' depends on axioms: [propext] -/
#guard_msgs in #print axioms ok_here

/-- info: 'SvelteStatic.Es.ok_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms ok_ref

/-- info: 'SvelteStatic.Es.ok_decl' depends on axioms: [propext] -/
#guard_msgs in #print axioms ok_decl

/-- info: 'SvelteStatic.Es.headOk_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms headOk_push

/-- info: 'SvelteStatic.Es.headOk_enter' depends on axioms: [propext] -/
#guard_msgs in #print axioms headOk_enter

/-- info: 'SvelteStatic.Es.step_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms step_push

/-- info: 'SvelteStatic.Es.step_tag' depends on axioms: [propext] -/
#guard_msgs in #print axioms step_tag

/-- info: 'SvelteStatic.Es.headOk_tag' does not depend on any axioms -/
#guard_msgs in #print axioms headOk_tag

/-- info: 'SvelteStatic.Es.headOk_enter_tag' does not depend on any axioms -/
#guard_msgs in #print axioms headOk_enter_tag

/-- info: 'SvelteStatic.Es.step_enter_body' does not depend on any axioms -/
#guard_msgs in #print axioms step_enter_body

/-- info: 'SvelteStatic.Es.step_rune' does not depend on any axioms -/
#guard_msgs in #print axioms step_rune

/-- info: 'SvelteStatic.Es.step_default' does not depend on any axioms -/
#guard_msgs in #print axioms step_default

/-- info: 'SvelteStatic.Es.step_bindable' does not depend on any axioms -/
#guard_msgs in #print axioms step_bindable

/-- info: 'SvelteStatic.Es.modeOk_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms modeOk_base

/-- info: 'SvelteStatic.Es.modeOk_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms modeOk_chain

/-- info: 'SvelteStatic.Es.headOk_chain' does not depend on any axioms -/
#guard_msgs in #print axioms headOk_chain

/-- info: 'SvelteStatic.Es.declOk_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms declOk_of

/-- info: 'SvelteStatic.Es.ok_awaitItems' depends on axioms: [propext] -/
#guard_msgs in #print axioms ok_awaitItems

/-- info: 'SvelteStatic.Es.reach_push_if' does not depend on any axioms -/
#guard_msgs in #print axioms reach_push_if

/-- info: 'SvelteStatic.Es.Reach.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Reach.trans

/-- info: 'SvelteStatic.Es.okAll_reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms okAll_reach

/-- info: 'SvelteStatic.Es.headOk_if_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms headOk_if_push

/-- info: 'SvelteStatic.Es.walk_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_ok

/-- info: 'SvelteStatic.Es.walkList_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkList_ok

/-- info: 'SvelteStatic.Es.walkDecls_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkDecls_ok

/-- info: 'SvelteStatic.Es.wf_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wf_root

/-- info: 'SvelteStatic.Es.isBody_tag' does not depend on any axioms -/
#guard_msgs in #print axioms isBody_tag

/-- info: 'SvelteStatic.Es.Step.wf' depends on axioms: [propext] -/
#guard_msgs in #print axioms Step.wf

/-- info: 'SvelteStatic.Es.Reach.wf' depends on axioms: [propext] -/
#guard_msgs in #print axioms Reach.wf

/-- info: 'SvelteStatic.Es.headOk_root' depends on axioms: [propext] -/
#guard_msgs in #print axioms headOk_root

/-- info: 'SvelteStatic.Es.analyze_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms analyze_ok

/-- info: 'SvelteStatic.Es.analyze_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms analyze_wf

/-- info: 'SvelteStatic.Es.analyze_functionDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms analyze_functionDepth

/-- info: 'SvelteStatic.Es.analyze_chain_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms analyze_chain_outer

/-- info: 'SvelteStatic.Es.analyze_declOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms analyze_declOk

/-- info: 'SvelteStatic.Es.declScopeOf_lex' does not depend on any axioms -/
#guard_msgs in #print axioms declScopeOf_lex

/-- info: 'SvelteStatic.Es.decl_scope_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decl_scope_param

/-- info: 'SvelteStatic.Es.decl_scope_catch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decl_scope_catch

/-- info: 'SvelteStatic.Es.decl_scope_fnName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decl_scope_fnName

/-- info: 'SvelteStatic.Es.varScope_isVar' depends on axioms: [propext] -/
#guard_msgs in #print axioms varScope_isVar

/-- info: 'SvelteStatic.Es.isVar_not_class' does not depend on any axioms -/
#guard_msgs in #print axioms isVar_not_class

/-- info: 'SvelteStatic.Es.decl_scope_class_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decl_scope_class_only

/-- info: 'SvelteStatic.Es.find_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms find_split

/-- info: 'SvelteStatic.Es.not_var_not_body' does not depend on any axioms -/
#guard_msgs in #print axioms not_var_not_body

/-- info: 'SvelteStatic.Es.decl_scope_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decl_scope_var

/-- info: 'SvelteStatic.Es.resolveIn_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveIn_innermost

/-- info: 'SvelteStatic.Es.resolveIn_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveIn_none

/-- info: 'SvelteStatic.Es.lookup_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup_isSome_iff

/-- info: 'SvelteStatic.Es.keys_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms keys_append

/-- info: 'SvelteStatic.Es.keys_setKinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keys_setKinds

/-- info: 'SvelteStatic.Es.mem_keys_append_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_keys_append_left

/-- info: 'SvelteStatic.Es.scan_keys_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_keys_mono

/-- info: 'SvelteStatic.Es.scan_error_of_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_error_of_key

/-- info: 'SvelteStatic.Es.duplicate_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms duplicate_fields

/-- info: 'SvelteStatic.Es.lookup_append_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup_append_fresh

/-- info: 'SvelteStatic.Es.lookup_map_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup_map_self

/-- info: 'SvelteStatic.Es.lookup_setKinds_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup_setKinds_self

/-- info: 'SvelteStatic.Es.accessor_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accessor_pair

/-- info: 'SvelteStatic.Es.static_fields_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms static_fields_ignored

/-- info: 'SvelteStatic.Es.Step.encl_suffix' depends on axioms: [propext] -/
#guard_msgs in #print axioms Step.encl_suffix

/-- info: 'SvelteStatic.Es.Step.fns_suffix' depends on axioms: [propext] -/
#guard_msgs in #print axioms Step.fns_suffix

/-- info: 'SvelteStatic.Es.Reach.encl_suffix' depends on axioms: [propext] -/
#guard_msgs in #print axioms Reach.encl_suffix

/-- info: 'SvelteStatic.Es.Reach.fns_suffix' depends on axioms: [propext] -/
#guard_msgs in #print axioms Reach.fns_suffix

/-- info: 'SvelteStatic.Es.walk_func' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_func

/-- info: 'SvelteStatic.Es.fnParamsCtx_encl' does not depend on any axioms -/
#guard_msgs in #print axioms fnParamsCtx_encl

/-- info: 'SvelteStatic.Es.fnParamsCtx_fns' does not depend on any axioms -/
#guard_msgs in #print axioms fnParamsCtx_fns

/-- info: 'SvelteStatic.Es.fnParamsCtx_chain' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms fnParamsCtx_chain

/-- info: 'SvelteStatic.Es.fnBodyCtx_encl' does not depend on any axioms -/
#guard_msgs in #print axioms fnBodyCtx_encl

/-- info: 'SvelteStatic.Es.fnBodyCtx_fns' depends on axioms: [propext] -/
#guard_msgs in #print axioms fnBodyCtx_fns

/-- info: 'SvelteStatic.Es.fnParamsCtx_headOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fnParamsCtx_headOk

/-- info: 'SvelteStatic.Es.fnParamsCtx_modeOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fnParamsCtx_modeOk

/-- info: 'SvelteStatic.Es.fnBodyCtx_headOk' depends on axioms: [propext] -/
#guard_msgs in #print axioms fnBodyCtx_headOk

/-- info: 'SvelteStatic.Es.item_ctx_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms item_ctx_reach

/-- info: 'SvelteStatic.Es.not_mem_fnNameItems_of_not_decl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_mem_fnNameItems_of_not_decl

/-- info: 'SvelteStatic.Es.func_items_enclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms func_items_enclosed

/-- info: 'SvelteStatic.Es.closestFn_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closestFn_ne

/-- info: 'SvelteStatic.Es.func_closestFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms func_closestFn

/-- info: 'SvelteStatic.Es.refWarns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refWarns_iff

/-- info: 'SvelteStatic.Es.referencedLocally_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms referencedLocally_mem

/-- info: 'SvelteStatic.Es.closure_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closure_no_warning

/-- info: 'SvelteStatic.Es.assign_ident_not_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assign_ident_not_read

/-- info: 'SvelteStatic.Es.assign_array_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assign_array_reads

/-- info: 'SvelteStatic.Es.assign_object_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assign_object_reads

/-- info: 'SvelteStatic.Es.forOf_head_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forOf_head_reads

/-- info: 'SvelteStatic.Es.walk_decl_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_decl_bound

/-- info: 'SvelteStatic.Es.walkList_decl_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkList_decl_bound

/-- info: 'SvelteStatic.Es.func_params_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms func_params_declared

/-- info: 'SvelteStatic.Es.catch_params_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms catch_params_declared

/-- info: 'SvelteStatic.Es.walkDecls_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkDecls_bound

/-- info: 'SvelteStatic.Es.var_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms var_declared

/-- info: 'SvelteStatic.Es.body_perfDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body_perfDepth

/-- info: 'SvelteStatic.Es.params_fns' does not depend on any axioms -/
#guard_msgs in #print axioms params_fns

/-- info: 'SvelteStatic.Es.perfDiags_nested_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms perfDiags_nested_mem

/-- info: 'SvelteStatic.Es.function_class_warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms function_class_warns

/-- info: 'SvelteStatic.Es.not_args_classRules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_args_classRules

/-- info: 'SvelteStatic.Es.not_args_perf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_args_perf

/-- info: 'SvelteStatic.Es.not_args_referencedLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_args_referencedLocally

/-- info: 'SvelteStatic.Es.not_args_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_args_import

/-- info: 'SvelteStatic.Es.not_args_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_args_checkDeclaredName

/-- info: 'SvelteStatic.Es.module_arguments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_arguments_iff

/-- info: 'SvelteStatic.Es.arguments_in_function_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arguments_in_function_ok

/-- info: 'SvelteStatic.A11y.occNodes_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.A11y.occNodes_sub

/-- info: 'SvelteStatic.A11y.occBranch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.A11y.occBranch_eq

/-- info: 'SvelteStatic.A11y.occBranches_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.A11y.occBranches_sub

/-- info: 'SvelteStatic.A11y.occNodes_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.A11y.occNodes_complete

/-- info: 'SvelteStatic.A11y.checkedElements_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.A11y.checkedElements_complete
