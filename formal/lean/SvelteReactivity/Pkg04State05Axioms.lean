/-
  Annex D.1, package 04-state-05 (sec-state-runtime-client, sec-state-equality, sec-state-raw): axiom audit of
  the theorems of `Pkg04State05*.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx`. The checks of `Pkg04State05Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg04State05Examples

/-- info: 'SvelteReactivity.Pkg04State05.X.exec_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.X.exec_ok

/-- info: 'SvelteReactivity.Pkg04State05.X.exec_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.X.exec_err

/-- info: 'SvelteReactivity.Pkg04State05.X.lift_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.X.lift_exec

/-- info: 'SvelteReactivity.Pkg04State05.X.pure_exec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.X.pure_exec

/-- info: 'SvelteReactivity.Pkg04State05.svEq_unset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.svEq_unset

/-- info: 'SvelteReactivity.Pkg04State05.setTo_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.setTo_ne

/-- info: 'SvelteReactivity.Pkg04State05.cur_written' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.cur_written

/-- info: 'SvelteReactivity.Pkg04State05.cur_setTo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.cur_setTo

/-- info: 'SvelteReactivity.Pkg04State05.svEq_obj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.svEq_obj

/-- info: 'SvelteReactivity.Pkg04State05.setSrc_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.setSrc_exec

/-- info: 'SvelteReactivity.Pkg04State05.Conv.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Conv.refl

/-- info: 'SvelteReactivity.Pkg04State05.mkProxyO_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.mkProxyO_conv

/-- info: 'SvelteReactivity.Pkg04State05.conv_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.conv_ret

/-- info: 'SvelteReactivity.Pkg04State05.initOf_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.initOf_append

/-- info: 'SvelteReactivity.Pkg04State05.Conv.cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Conv.cur

/-- info: 'SvelteReactivity.Pkg04State05.Conv.fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Conv.fresh

/-- info: 'SvelteReactivity.Pkg04State05.Conv.stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Conv.stable

/-- info: 'SvelteReactivity.Pkg04State05.mayWrite_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.mayWrite_of

/-- info: 'SvelteReactivity.Pkg04State05.checkMutation_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.checkMutation_cases

/-- info: 'SvelteReactivity.Pkg04State05.setVarX_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.setVarX_exec

/-- info: 'SvelteReactivity.Pkg04State05.setVarX_unsafe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.setVarX_unsafe

/-- info: 'SvelteReactivity.Pkg04State05.Evals.then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Evals.then

/-- info: 'SvelteReactivity.Pkg04State05.setsOf_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.setsOf_append

/-- info: 'SvelteReactivity.Pkg04State05.setsOf_setActs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.setsOf_setActs

/-- info: 'SvelteReactivity.Pkg04State05.Stores.value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Stores.value

/-- info: 'SvelteReactivity.Pkg04State05.Stores.value_obj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Stores.value_obj

/-- info: 'SvelteReactivity.Pkg04State05.Stores.others' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Stores.others

/-- info: 'SvelteReactivity.Pkg04State05.read_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.read_exec

/-- info: 'SvelteReactivity.Pkg04State05.read_sets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.read_sets

/-- info: 'SvelteReactivity.Pkg04State05.putVar_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.putVar_exec

/-- info: 'SvelteReactivity.Pkg04State05.putVar_unsafe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.putVar_unsafe

/-- info: 'SvelteReactivity.Pkg04State05.assign_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.assign_exec

/-- info: 'SvelteReactivity.Pkg04State05.write_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.write_state

/-- info: 'SvelteReactivity.Pkg04State05.assignment_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.assignment_value

/-- info: 'SvelteReactivity.Pkg04State05.initVar_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.initVar_exec

/-- info: 'SvelteReactivity.Pkg04State05.decl_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.decl_value

/-- info: 'SvelteReactivity.Pkg04State05.decl_undefined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.decl_undefined

/-- info: 'SvelteReactivity.Pkg04State05.compound_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.compound_exec

/-- info: 'SvelteReactivity.Pkg04State05.update_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.update_exec

/-- info: 'SvelteReactivity.Pkg04State05.logic_takes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.logic_takes

/-- info: 'SvelteReactivity.Pkg04State05.logic_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.logic_short

/-- info: 'SvelteReactivity.Pkg04State05.logic_short_derived' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.logic_short_derived

/-- info: 'SvelteReactivity.Pkg04State05.raw_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.raw_write

/-- info: 'SvelteReactivity.Pkg04State05.raw_decl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.raw_decl

/-- info: 'SvelteReactivity.Pkg04State05.all_trivial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.all_trivial

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.pure

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.throw

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.lift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.lift

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.bind

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.readVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.readVar

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.putVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.putVar

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.at_put' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.at_put

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.initVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.initVar

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.destr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.destr

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.loop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.loop

/-- info: 'SvelteReactivity.Pkg04State05.evalF_keeps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.evalF_keeps

/-- info: 'SvelteReactivity.Pkg04State05.undeclared_local' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.undeclared_local

/-- info: 'SvelteReactivity.Pkg04State05.callN_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.callN_keeps

/-- info: 'SvelteReactivity.Pkg04State05.keeps_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.keeps_slot

/-- info: 'SvelteReactivity.Pkg04State05.SlotKept.exec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.SlotKept.exec

/-- info: 'SvelteReactivity.Pkg04State05.read_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.read_none

/-- info: 'SvelteReactivity.Pkg04State05.read_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.read_before

/-- info: 'SvelteReactivity.Pkg04State05.read_through_call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.read_through_call

/-- info: 'SvelteReactivity.Pkg04State05.read_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.read_after

/-- info: 'SvelteReactivity.Pkg04State05.call_read_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.call_read_before

/-- info: 'SvelteReactivity.Pkg04State05.Leaves.names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Leaves.names

/-- info: 'SvelteReactivity.Pkg04State05.bind_congr' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.bind_congr

/-- info: 'SvelteReactivity.Pkg04State05.prg_bind_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.prg_bind_assoc

/-- info: 'SvelteReactivity.Pkg04State05.prg_bind_ret' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.prg_bind_ret

/-- info: 'SvelteReactivity.Pkg04State05.x_bind_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.x_bind_assoc

/-- info: 'SvelteReactivity.Pkg04State05.x_bind_pure' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.x_bind_pure

/-- info: 'SvelteReactivity.Pkg04State05.putAll_append' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.putAll_append

/-- info: 'SvelteReactivity.Pkg04State05.putAll_kept' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.putAll_kept

/-- info: 'SvelteReactivity.Pkg04State05.destr_eq' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.destr_eq

/-- info: 'SvelteReactivity.Pkg04State05.conv_objs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.conv_objs

/-- info: 'SvelteReactivity.Pkg04State05.putVar_objs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.putVar_objs

/-- info: 'SvelteReactivity.Pkg04State05.put_objs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.put_objs

/-- info: 'SvelteReactivity.Pkg04State05.initVar_objs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.initVar_objs

/-- info: 'SvelteReactivity.Pkg04State05.convertible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.convertible

/-- info: 'SvelteReactivity.Pkg04State05.Conv.stored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Conv.stored

/-- info: 'SvelteReactivity.Pkg04State05.Grown.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Grown.refl

/-- info: 'SvelteReactivity.Pkg04State05.Grown.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Grown.trans

/-- info: 'SvelteReactivity.Pkg04State05.Conv.grown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Conv.grown

/-- info: 'SvelteReactivity.Pkg04State05.StoredAs.grown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.StoredAs.grown

/-- info: 'SvelteReactivity.Pkg04State05.putAll_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.putAll_values

/-- info: 'SvelteReactivity.Pkg04State05.destructuring_assignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.destructuring_assignment

/-- info: 'SvelteReactivity.Pkg04State05.initAll_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.initAll_values

/-- info: 'SvelteReactivity.Pkg04State05.destructuring_declaration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.destructuring_declaration

/-- info: 'SvelteReactivity.Pkg04State05.vGet_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.vGet_plain

/-- info: 'SvelteReactivity.Pkg04State05.for_head_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.for_head_loop

/-- info: 'SvelteReactivity.Pkg04State05.for_head_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.for_head_step

/-- info: 'SvelteReactivity.Pkg04State05.asgPat_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.asgPat_name

/-- info: 'SvelteReactivity.Pkg04State05.for_head_step_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.for_head_step_name

/-- info: 'SvelteReactivity.Pkg04State05.loop_unroll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.loop_unroll

/-- info: 'SvelteReactivity.Pkg04State05.for_head_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.for_head_values

/-- info: 'SvelteReactivity.Pkg04State05.topRun_acts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.topRun_acts

/-- info: 'SvelteReactivity.Pkg04State05.top_acts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.top_acts

/-- info: 'SvelteReactivity.Pkg04State05.set_sched_mono' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.set_sched_mono

/-- info: 'SvelteReactivity.Pkg04State05.setAll_sched_mono' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.setAll_sched_mono

/-- info: 'SvelteReactivity.Pkg04State05.no_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.no_set

/-- info: 'SvelteReactivity.Pkg04State05.changes_machine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.changes_machine

/-- info: 'SvelteReactivity.Pkg04State05.one_set_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.one_set_iff

/-- info: 'SvelteReactivity.Pkg04State05.toM_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.toM_exec

/-- info: 'SvelteReactivity.Pkg04State05.cur_endRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.cur_endRun

/-- info: 'SvelteReactivity.Pkg04State05.equality_strict_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.equality_strict_set

/-- info: 'SvelteReactivity.Pkg04State05.length_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.length_set

/-- info: 'SvelteReactivity.Pkg04State05.assign_sets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.assign_sets

/-- info: 'SvelteReactivity.Pkg04State05.equality_strict_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.equality_strict_variable

/-- info: 'SvelteReactivity.Pkg04State05.equality_strict_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.equality_strict_run

/-- info: 'SvelteReactivity.Pkg04State05.compound_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.compound_schedules

/-- info: 'SvelteReactivity.Pkg04State05.update_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.update_schedules

/-- info: 'SvelteReactivity.Pkg04State05.logic_short_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.logic_short_schedules

/-- info: 'SvelteReactivity.Pkg04State05.equality_nan' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.equality_nan

/-- info: 'SvelteReactivity.Pkg04State05.equality_zeros' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.equality_zeros

/-- info: 'SvelteReactivity.Pkg04State05.psetX_sets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.psetX_sets

/-- info: 'SvelteReactivity.Pkg04State05.psetX_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.psetX_run

/-- info: 'SvelteReactivity.Pkg04State05.proxySetX_sets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.proxySetX_sets

/-- info: 'SvelteReactivity.Pkg04State05.equality_strict_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.equality_strict_property

/-- info: 'SvelteReactivity.Pkg04State05.equality_strict_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.equality_strict_setter

/-- info: 'SvelteReactivity.Pkg04State05.setVal_ho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.setVal_ho

/-- info: 'SvelteReactivity.Pkg04State05.delVal_ho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.delVal_ho

/-- info: 'SvelteReactivity.Pkg04State05.pushVal_ho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.pushVal_ho

/-- info: 'SvelteReactivity.Pkg04State05.muts_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.muts_exec

/-- info: 'SvelteReactivity.Pkg04State05.raw_mutation_not_reactive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.raw_mutation_not_reactive

/-- info: 'SvelteReactivity.Pkg04State05.prop_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.prop_plain

/-- info: 'SvelteReactivity.Pkg04State05.prop_proxy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.prop_proxy

/-- info: 'SvelteReactivity.Pkg04State05.raw_contains_proxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.raw_contains_proxy

/-- info: 'SvelteReactivity.Pkg04State05.const_property' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.const_property

/-- info: 'SvelteReactivity.Pkg04State05.Op.pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.pure

/-- info: 'SvelteReactivity.Pkg04State05.Op.throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.throw

/-- info: 'SvelteReactivity.Pkg04State05.Op.getH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.getH

/-- info: 'SvelteReactivity.Pkg04State05.Op.getS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.getS

/-- info: 'SvelteReactivity.Pkg04State05.Op.peekS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.peekS

/-- info: 'SvelteReactivity.Pkg04State05.Op.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.bind

/-- info: 'SvelteReactivity.Pkg04State05.Op.of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.of_mem

/-- info: 'SvelteReactivity.Pkg04State05.Op.checkMutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.checkMutation

/-- info: 'SvelteReactivity.Pkg04State05.Op.proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.proxify

/-- info: 'SvelteReactivity.Pkg04State05.Op.vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.vGet

/-- info: 'SvelteReactivity.Pkg04State05.Op.getVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.getVar

/-- info: 'SvelteReactivity.Pkg04State05.Op.setSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.setSrc

/-- info: 'SvelteReactivity.Pkg04State05.Op.conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.conv

/-- info: 'SvelteReactivity.Pkg04State05.Op.setVarX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.setVarX

/-- info: 'SvelteReactivity.Pkg04State05.Op.objs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.objs

/-- info: 'SvelteReactivity.Pkg04State05.Op.objSet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.objSet

/-- info: 'SvelteReactivity.Pkg04State05.Op.objDel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.objDel

/-- info: 'SvelteReactivity.Pkg04State05.Op.callSetter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.callSetter

/-- info: 'SvelteReactivity.Pkg04State05.Op.psetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.psetX

/-- info: 'SvelteReactivity.Pkg04State05.Op.setVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.setVal

/-- info: 'SvelteReactivity.Pkg04State05.Op.delVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.delVal

/-- info: 'SvelteReactivity.Pkg04State05.Op.pushVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Op.pushVal

/-- info: 'SvelteReactivity.Pkg04State05.After.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.After.refl

/-- info: 'SvelteReactivity.Pkg04State05.After.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.After.trans

/-- info: 'SvelteReactivity.Pkg04State05.sound_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.sound_none

/-- info: 'SvelteReactivity.Pkg04State05.Safe.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.pure

/-- info: 'SvelteReactivity.Pkg04State05.Safe.throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.throw

/-- info: 'SvelteReactivity.Pkg04State05.Safe.lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.lift

/-- info: 'SvelteReactivity.Pkg04State05.Safe.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.bind

/-- info: 'SvelteReactivity.Pkg04State05.Safe.bind_lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.bind_lift

/-- info: 'SvelteReactivity.Pkg04State05.Safe.readVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.readVar

/-- info: 'SvelteReactivity.Pkg04State05.Safe.putVar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.putVar

/-- info: 'SvelteReactivity.Pkg04State05.Safe.at_put_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.at_put_self

/-- info: 'SvelteReactivity.Pkg04State05.Safe.initVar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.initVar

/-- info: 'SvelteReactivity.Pkg04State05.Safe.destr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.destr

/-- info: 'SvelteReactivity.Pkg04State05.Safe.loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Safe.loop

/-- info: 'SvelteReactivity.Pkg04State05.evalF_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.evalF_safe

/-- info: 'SvelteReactivity.Pkg04State05.callN_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.callN_safe

/-- info: 'SvelteReactivity.Pkg04State05.eval_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.eval_safe

/-- info: 'SvelteReactivity.Pkg04State05.Evals.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Evals.sound

/-- info: 'SvelteReactivity.Pkg04State05.decl_value_tame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.decl_value_tame

/-- info: 'SvelteReactivity.Pkg04State05.raw_decl_tame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.raw_decl_tame

/-- info: 'SvelteReactivity.Pkg04State05.assign_tame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.assign_tame

/-- info: 'SvelteReactivity.Pkg04State05.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Ext.refl

/-- info: 'SvelteReactivity.Pkg04State05.Ext.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Ext.trans

/-- info: 'SvelteReactivity.Pkg04State05.Ext.cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Ext.cur

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.pure

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.throw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.throw

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.getS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.getS

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.bind

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.of_mem

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.newSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.newSrc

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.addSource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.addSource

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.allocObj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.allocObj

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.createProp

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.mkProxyO

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.proxifyO

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.tGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.tGet

/-- info: 'SvelteReactivity.Pkg04State05.QuietOp.vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.QuietOp.vGet

/-- info: 'SvelteReactivity.Pkg04State05.Given.names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Given.names

/-- info: 'SvelteReactivity.Pkg04State05.StoredAt.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.StoredAt.ext

/-- info: 'SvelteReactivity.Pkg04State05.Conv.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Conv.ext

/-- info: 'SvelteReactivity.Pkg04State05.Conv.storedAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Conv.storedAt

/-- info: 'SvelteReactivity.Pkg04State05.X.bind_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.X.bind_ok

/-- info: 'SvelteReactivity.Pkg04State05.lift_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.lift_ok

/-- info: 'SvelteReactivity.Pkg04State05.destr_assign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.destr_assign

/-- info: 'SvelteReactivity.Pkg04State05.destructuring_assignment_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.destructuring_assignment_run

/-- info: 'SvelteReactivity.Pkg04State05.destr_declare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.destr_declare

/-- info: 'SvelteReactivity.Pkg04State05.destructuring_declaration_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.destructuring_declaration_run

/-- info: 'SvelteReactivity.Pkg04State05.Examples.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.strict

/-- info: 'SvelteReactivity.Pkg04State05.Examples.acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.acyclic

/-- info: 'SvelteReactivity.Pkg04State05.Examples.std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.std

/-- info: 'SvelteReactivity.Pkg04State05.Examples.fl_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.fl_reachable

/-- info: 'SvelteReactivity.Pkg04State05.Examples.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.reachable

/-- info: 'SvelteReactivity.Pkg04State05.Examples.dep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.dep_sound

/-- info: 'SvelteReactivity.Pkg04State05.Examples.dep_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.dep_complete

/-- info: 'SvelteReactivity.Pkg04State05.Examples.fns_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.fns_ok

/-- info: 'SvelteReactivity.Pkg04State05.Examples.fns_ok_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.fns_ok_local

/-- info: 'SvelteReactivity.Pkg04State05.Examples.leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.leaves

/-- info: 'SvelteReactivity.Pkg04State05.Examples.env_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.env_op

/-- info: 'SvelteReactivity.Pkg04State05.Examples.op_alloc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.op_alloc

/-- info: 'SvelteReactivity.Pkg04State05.Examples.op_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.op_bin

/-- info: 'SvelteReactivity.Pkg04State05.Examples.op_print' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.op_print

/-- info: 'SvelteReactivity.Pkg04State05.Examples.tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.tame

/-- info: 'SvelteReactivity.Pkg04State05.Examples.setup_tame' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.setup_tame

/-- info: 'SvelteReactivity.Pkg04State05.Examples.fresh0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.fresh0

/-- info: 'SvelteReactivity.Pkg04State05.Examples.pat_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State05.Examples.pat_quiet
