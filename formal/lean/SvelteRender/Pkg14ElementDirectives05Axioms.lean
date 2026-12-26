/-
  Annex D.6 (SvelteRender): axiom audit of the package 14-element-directives-05, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg14ElementDirectives05*.lean` is listed here, in file order.
-/

import SvelteRender.Pkg14ElementDirectives05Examples

/-- info: 'SvelteRender.Pkg14ElementDirectives05.split_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.split_ind

/-- info: 'SvelteRender.Pkg14ElementDirectives05.split_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.split_dot

/-- info: 'SvelteRender.Pkg14ElementDirectives05.split_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.split_opt

/-- info: 'SvelteRender.Pkg14ElementDirectives05.split_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.split_plain

/-- info: 'SvelteRender.Pkg14ElementDirectives05.complete_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.complete_plain

/-- info: 'SvelteRender.Pkg14ElementDirectives05.part_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.part_ne

/-- info: 'SvelteRender.Pkg14ElementDirectives05.split_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.split_access

/-- info: 'SvelteRender.Pkg14ElementDirectives05.complete_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.complete_access

/-- info: 'SvelteRender.Pkg14ElementDirectives05.takeWhile_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.takeWhile_all

/-- info: 'SvelteRender.Pkg14ElementDirectives05.complete_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.complete_parts

/-- info: 'SvelteRender.Pkg14ElementDirectives05.firstSegment_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.firstSegment_split

/-- info: 'SvelteRender.Pkg14ElementDirectives05.refExpr_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.refExpr_access

/-- info: 'SvelteRender.Pkg14ElementDirectives05.refExpr_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.refExpr_plain

/-- info: 'SvelteRender.Pkg14ElementDirectives05.refExpr_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.refExpr_empty

/-- info: 'SvelteRender.Pkg14ElementDirectives05.evalRef_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.evalRef_access

/-- info: 'SvelteRender.Pkg14ElementDirectives05.getLast_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.getLast_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.evalRef_dotted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.evalRef_dotted

/-- info: 'SvelteRender.Pkg14ElementDirectives05.name_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.name_member

/-- info: 'SvelteRender.Pkg14ElementDirectives05.refOf_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.refOf_dot

/-- info: 'SvelteRender.Pkg14ElementDirectives05.refOf_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.refOf_opt

/-- info: 'SvelteRender.Pkg14ElementDirectives05.chain_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.chain_ends

/-- info: 'SvelteRender.Pkg14ElementDirectives05.name_computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.name_computed

/-- info: 'SvelteRender.Pkg14ElementDirectives05.isAsciiName_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.isAsciiName_spec

/-- info: 'SvelteRender.Pkg14ElementDirectives05.fold_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.fold_same

/-- info: 'SvelteRender.Pkg14ElementDirectives05.follow_evalRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.follow_evalRef

/-- info: 'SvelteRender.Pkg14ElementDirectives05.refOf_actionRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.refOf_actionRef

/-- info: 'SvelteRender.Pkg14ElementDirectives05.bind_js_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.bind_js_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives05.bind_js_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.bind_js_error

/-- info: 'SvelteRender.Pkg14ElementDirectives05.bind_emit' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.bind_emit

/-- info: 'SvelteRender.Pkg14ElementDirectives05.bind_pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.bind_pure

/-- info: 'SvelteRender.Pkg14ElementDirectives05.pure_evs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.pure_evs

/-- info: 'SvelteRender.Pkg14ElementDirectives05.bind_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.bind_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives05.bind_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.bind_error

/-- info: 'SvelteRender.Pkg14ElementDirectives05.all_pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.all_pure

/-- info: 'SvelteRender.Pkg14ElementDirectives05.all_js' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.all_js

/-- info: 'SvelteRender.Pkg14ElementDirectives05.all_emit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.all_emit

/-- info: 'SvelteRender.Pkg14ElementDirectives05.all_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.all_bind

/-- info: 'SvelteRender.Pkg14ElementDirectives05.all_ite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.all_ite

/-- info: 'SvelteRender.Pkg14ElementDirectives05.all_callL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.all_callL

/-- info: 'SvelteRender.Pkg14ElementDirectives05.all_flag' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.all_flag

/-- info: 'SvelteRender.Pkg14ElementDirectives05.settle_events' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.settle_events

/-- info: 'SvelteRender.Pkg14ElementDirectives05.isApply_of_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.isApply_of_first

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applyUse_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applyUse_events

/-- info: 'SvelteRender.Pkg14ElementDirectives05.flag_falsy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.flag_falsy

/-- info: 'SvelteRender.Pkg14ElementDirectives05.flag_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.flag_get

/-- info: 'SvelteRender.Pkg14ElementDirectives05.settle_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.settle_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives05.argsOf_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.argsOf_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applyUse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applyUse_eq

/-- info: 'SvelteRender.Pkg14ElementDirectives05.callUse_callable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.callUse_callable

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applyUse_callable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applyUse_callable

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applyUse_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applyUse_nullish

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applyUse_not_callable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applyUse_not_callable

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applyUse_param_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applyUse_param_throws

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applyUse_ref_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applyUse_ref_throws

/-- info: 'SvelteRender.Pkg14ElementDirectives05.invokeL_evs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.invokeL_evs

/-- info: 'SvelteRender.Pkg14ElementDirectives05.invokeL_callable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.invokeL_callable

/-- info: 'SvelteRender.Pkg14ElementDirectives05.reeval_evs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.reeval_evs

/-- info: 'SvelteRender.Pkg14ElementDirectives05.reEvs_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.reEvs_fields

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tearUse_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tearUse_none

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tearUse_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tearUse_some

/-- info: 'SvelteRender.Pkg14ElementDirectives05.proj_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.proj_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.proj_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.proj_same

/-- info: 'SvelteRender.Pkg14ElementDirectives05.proj_other' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.proj_other

/-- info: 'SvelteRender.Pkg14ElementDirectives05.Inv.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.Inv.weaken

/-- info: 'SvelteRender.Pkg14ElementDirectives05.lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.lookup_none

/-- info: 'SvelteRender.Pkg14ElementDirectives05.lookup_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.lookup_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.lookup_append_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.lookup_append_new

/-- info: 'SvelteRender.Pkg14ElementDirectives05.setAct_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.setAct_keys

/-- info: 'SvelteRender.Pkg14ElementDirectives05.setAct_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.setAct_other

/-- info: 'SvelteRender.Pkg14ElementDirectives05.setAct_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.setAct_same

/-- info: 'SvelteRender.Pkg14ElementDirectives05.add_proj_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.add_proj_other

/-- info: 'SvelteRender.Pkg14ElementDirectives05.add_proj_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.add_proj_same

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tearAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tearAll_spec

/-- info: 'SvelteRender.Pkg14ElementDirectives05.remove_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.remove_gone

/-- info: 'SvelteRender.Pkg14ElementDirectives05.remove_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.remove_phase

/-- info: 'SvelteRender.Pkg14ElementDirectives05.remove_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.remove_acts

/-- info: 'SvelteRender.Pkg14ElementDirectives05.remove_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.remove_inv

/-- info: 'SvelteRender.Pkg14ElementDirectives05.Inv.handle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.Inv.handle

/-- info: 'SvelteRender.Pkg14ElementDirectives05.fail_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.fail_inv

/-- info: 'SvelteRender.Pkg14ElementDirectives05.fail_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.fail_acts

/-- info: 'SvelteRender.Pkg14ElementDirectives05.mount_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.mount_inv

/-- info: 'SvelteRender.Pkg14ElementDirectives05.mount_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.mount_keys

/-- info: 'SvelteRender.Pkg14ElementDirectives05.mountAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.mountAll_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.number_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.number_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.number_keys' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.number_keys

/-- info: 'SvelteRender.Pkg14ElementDirectives05.number_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.number_nodup

/-- info: 'SvelteRender.Pkg14ElementDirectives05.change_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.change_inv

/-- info: 'SvelteRender.Pkg14ElementDirectives05.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.step_inv

/-- info: 'SvelteRender.Pkg14ElementDirectives05.steps_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.steps_inv

/-- info: 'SvelteRender.Pkg14ElementDirectives05.reached_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.reached_mount

/-- info: 'SvelteRender.Pkg14ElementDirectives05.life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.life

/-- info: 'SvelteRender.Pkg14ElementDirectives05.later_of_reEvs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.later_of_reEvs

/-- info: 'SvelteRender.Pkg14ElementDirectives05.later_of_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.later_of_re

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tear_evs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tear_evs

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tear_isTear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tear_isTear

/-- info: 'SvelteRender.Pkg14ElementDirectives05.later_of_tear' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.later_of_tear

/-- info: 'SvelteRender.Pkg14ElementDirectives05.Inv.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.Inv.shape

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_call

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tearAll_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tearAll_log

/-- info: 'SvelteRender.Pkg14ElementDirectives05.fail_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.fail_spec

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_call_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_call_throws

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_call_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_call_sources

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_member_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_member_called

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_computed_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_computed_called

/-- info: 'SvelteRender.Pkg14ElementDirectives05.quiet_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.quiet_life

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_nullish

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_optional_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_optional_nullish

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_not_callable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_not_callable

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applied_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applied_of_call

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_return_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_return_ignored

/-- info: 'SvelteRender.Pkg14ElementDirectives05.compared_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.compared_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.justified_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.justified_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.lastUpdate_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.lastUpdate_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.re_compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.re_compared

/-- info: 'SvelteRender.Pkg14ElementDirectives05.life_compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.life_compared

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_update_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_update_comparison

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_update_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_update_first

/-- info: 'SvelteRender.Pkg14ElementDirectives05.safeEq_object' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.safeEq_object

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_update_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_update_object

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_update_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_update_only

/-- info: 'SvelteRender.Pkg14ElementDirectives05.unwatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.unwatched

/-- info: 'SvelteRender.Pkg14ElementDirectives05.applyUse_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.applyUse_settle

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_update_absent_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_update_absent_value

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_update_absent_property' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_update_absent_property

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_destroy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_destroy_iff

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_destroy

/-- info: 'SvelteRender.Pkg14ElementDirectives05.steps_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.steps_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.remove_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.remove_log

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_destroy_outros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_destroy_outros

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_destroy_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_destroy_throws

/-- info: 'SvelteRender.Pkg14ElementDirectives05.useDirs_modifiers' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.useDirs_modifiers

/-- info: 'SvelteRender.Pkg14ElementDirectives05.mountAll_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.mountAll_modifiers

/-- info: 'SvelteRender.Pkg14ElementDirectives05.changeAll_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.changeAll_modifiers

/-- info: 'SvelteRender.Pkg14ElementDirectives05.steps_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.steps_modifiers

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_modifiers

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_modifiers_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_modifiers_rules

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tearAll_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tearAll_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives05.remove_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.remove_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives05.fail_unclean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.fail_unclean

/-- info: 'SvelteRender.Pkg14ElementDirectives05.fail_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.fail_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives05.changeAll_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.changeAll_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives05.step_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.step_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives05.steps_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.steps_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives05.only_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.only_other

/-- info: 'SvelteRender.Pkg14ElementDirectives05.only_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.only_same

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tear_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tear_exact

/-- info: 'SvelteRender.Pkg14ElementDirectives05.remove_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.remove_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives05.mountAll_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.mountAll_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives05.mount_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.mount_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives05.changeAll_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.changeAll_skip

/-- info: 'SvelteRender.Pkg14ElementDirectives05.changeAll_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.changeAll_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives05.change_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.change_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives05.step_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.step_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives05.steps_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.steps_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives05.number_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.number_lookup

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_multiple

/-- info: 'SvelteRender.Pkg14ElementDirectives05.reached_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.reached_next

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_applied

/-- info: 'SvelteRender.Pkg14ElementDirectives05.invokeL_invoked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.invokeL_invoked

/-- info: 'SvelteRender.Pkg14ElementDirectives05.invoked_callable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.invoked_callable

/-- info: 'SvelteRender.Pkg14ElementDirectives05.called_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.called_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.called_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.called_none

/-- info: 'SvelteRender.Pkg14ElementDirectives05.called_reEvs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.called_reEvs

/-- info: 'SvelteRender.Pkg14ElementDirectives05.re_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.re_fields

/-- info: 'SvelteRender.Pkg14ElementDirectives05.called_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.called_re

/-- info: 'SvelteRender.Pkg14ElementDirectives05.result_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.result_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_update_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_update_called

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_destroy_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_destroy_read

/-- info: 'SvelteRender.Pkg14ElementDirectives05.steps_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.steps_gone

/-- info: 'SvelteRender.Pkg14ElementDirectives05.torn_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.torn_of_inv

/-- info: 'SvelteRender.Pkg14ElementDirectives05.run_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.run_split

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_destroy_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_destroy_removal

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_destroy_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_destroy_mount

/-- info: 'SvelteRender.Pkg14ElementDirectives05.remove_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.remove_boundary

/-- info: 'SvelteRender.Pkg14ElementDirectives05.fail_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.fail_boundary

/-- info: 'SvelteRender.Pkg14ElementDirectives05.changeAll_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.changeAll_boundary

/-- info: 'SvelteRender.Pkg14ElementDirectives05.step_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.step_boundary

/-- info: 'SvelteRender.Pkg14ElementDirectives05.tearAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.tearAll_append

/-- info: 'SvelteRender.Pkg14ElementDirectives05.use_destroy_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.use_destroy_own

/-- info: 'SvelteRender.Pkg14ElementDirectives05.actionLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.actionLaws

/-- info: 'SvelteRender.Pkg14ElementDirectives05.Examples.reached_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives05.Examples.reached_first
