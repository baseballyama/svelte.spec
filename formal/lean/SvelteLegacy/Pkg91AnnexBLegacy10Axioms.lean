/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy10*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy10Command
import SvelteLegacy.Pkg91AnnexBLegacy10Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.each_ind'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.each_ind

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.andThen_ind'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.andThen_ind

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.each_append'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.each_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.steps_meths'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.steps_meths

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.steps_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.steps_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.mem_listeners'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.mem_listeners

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dce_rule0'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dce_rule0

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.target_rule'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.target_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.meths_rule'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.meths_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.listen_rule'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.listen_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.host_rule'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.host_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.path_rule'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.path_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.loop_rule'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.loop_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.cmd_rule'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.cmd_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.cmds_rule'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.cmds_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.run_rule'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.run_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.run_cmd_rule'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.run_cmd_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Ev.Le.refl'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Ev.Le.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Ev.Le.trans'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Ev.Le.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Method.on_le'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Method.on_le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Grow.refl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Grow.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Grow.trans'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Grow.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Entry.atLeast_mono'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Entry.atLeast_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Grow.mono'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Grow.mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Grow.push'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Grow.push

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.grow_meth'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.grow_meth

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.grow_fire'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.grow_fire

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.grow_enter'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.grow_enter

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.grow_rule'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.grow_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.only_true'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.only_true

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.run_grow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.run_grow

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.cmd_grow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.cmd_grow

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.still_rule'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.still_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Direct.refl'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Direct.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Direct.trans'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Direct.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Direct.unique'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Direct.unique

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Direct.of_grow'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Direct.of_grow

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Direct.of_log'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Direct.of_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Direct.push'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Direct.push

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.meths_log'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.meths_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.meths_ev'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.meths_ev

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.run_call_dir'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.run_call_dir

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Calls.dir'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Calls.dir

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Calls.length'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Calls.length

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Calls.get'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Calls.get

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.target_seg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.target_seg

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.grow_dir_exists'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.grow_dir_exists

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dce_grow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dce_grow

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.run_listen_seg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.run_listen_seg

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.listen_still'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.listen_still

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dce_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dce_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.host_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.host_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.upd_self'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.upd_self

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.upd_ne'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.upd_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.initMap_key'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.initMap_key

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.good_start'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.good_start

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Good.congr'
  depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Good.congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.good_add'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.good_add

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.good_remove'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.good_remove

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.good_rule'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.good_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.cmd_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.cmd_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.callsVia_append'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.callsVia_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.callsVia_push'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.callsVia_push

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.callsVia_call'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.callsVia_call

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dead_rule'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dead_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.OnceS.trans'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.OnceS.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.once_rule'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.once_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.step_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.step_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.step_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.step_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.exec_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.exec_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.child_listeners'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.child_listeners

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.root_listeners'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.root_listeners

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.readOpts_log'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.readOpts_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.calls_direct'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.calls_direct

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.root_no_dir'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.root_no_dir

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.root_dispatch'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.root_dispatch

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.mount_events'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.mount_events

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.kept_rule'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.kept_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.later_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.later_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.later_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.later_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.fixed_rule'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.fixed_rule

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.later_fixed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.later_fixed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.calls_for'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.calls_for

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.on_called'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.on_called

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.on_remover'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.on_remover

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.off_not_called'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.off_not_called

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.mount_on_called'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.mount_on_called

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.inner_component'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.inner_component

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.component_on'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.component_on

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.component_once'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.component_once

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.listener_cases'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.listener_cases

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.expect_bound'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.expect_bound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.expect_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.expect_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.list_eq_map'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.list_eq_map

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.expect_congr'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.expect_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dce_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dce_exact

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_exact

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dce_completes'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dce_completes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.forward_element'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.forward_element

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.calls_forward'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.calls_forward

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.forward_none'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.forward_none

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.path_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.path_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dom_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dom_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dom_not_component'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dom_not_component

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.bubble_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.bubble_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.create_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.create_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.create_in_function'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.create_in_function

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.create_outside'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.create_outside

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.server_render'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.server_render

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.server_dispatcher'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.server_dispatcher

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Fns.dir'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Fns.dir

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.loop_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.loop_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.handlers_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.handlers_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.microtasks'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.microtasks

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.segments_exec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.segments_exec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Examples.all_inits'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Examples.all_inits

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Examples.P_still'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Examples.P_still

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Examples.P_rooted'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Examples.P_rooted

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Examples.P_plain'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Examples.P_plain

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Examples.st1_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Examples.st1_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Calls.at'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Calls.at

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.once_state_cmd'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.once_state_cmd

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.once_state'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.once_state

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.steps_grow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.steps_grow

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.once_dir'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.once_dir

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Fires.refl'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Fires.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Fires.trans'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Fires.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Fires.same'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Fires.same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Fires.push'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Fires.push

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Fires.add'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Fires.add

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.andThen_fires'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.andThen_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.each_fires'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.each_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dce_fires'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dce_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.handlerStep_fires'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.handlerStep_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.host_fires'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.host_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.path_fires'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.path_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.loop_fires'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.loop_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.cmd_fires'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.cmd_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.direct_count'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.direct_count

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.run_fires'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.run_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.step_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.step_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Calls.fired'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Calls.fired

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_fires'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_fires

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.component_once_called'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.component_once_called

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy10.Examples.Q_rooted'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy10.Examples.Q_rooted
