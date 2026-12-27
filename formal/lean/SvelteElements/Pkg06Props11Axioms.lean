/-
  Annex D.12 (SvelteElements), package "06-props-11": axiom audit of the files
  `SvelteElements/Pkg06Props11*.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg06Props11Reqs
import SvelteElements.Pkg06Props11Examples

/-- info: 'SvelteElements.Pkg06Props11.tAt_child' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.tAt_child

/-- info: 'SvelteElements.Pkg06Props11.eraseL_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.eraseL_eq

/-- info: 'SvelteElements.Pkg06Props11.tKids_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.tKids_erase

/-- info: 'SvelteElements.Pkg06Props11.recAt_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.recAt_some

/-- info: 'SvelteElements.Pkg06Props11.NOkL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.NOkL_append

/-- info: 'SvelteElements.Pkg06Props11.EvsOk.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.EvsOk.nil

/-- info: 'SvelteElements.Pkg06Props11.EvsOk.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.EvsOk.append

/-- info: 'SvelteElements.Pkg06Props11.EvsOk.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.EvsOk.one

/-- info: 'SvelteElements.Pkg06Props11.EvsOk.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.EvsOk.cons

/-- info: 'SvelteElements.Pkg06Props11.scriptM_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.scriptM_ok

/-- info: 'SvelteElements.Pkg06Props11.instM_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.instM_ok

/-- info: 'SvelteElements.Pkg06Props11.instLM_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.instLM_ok

/-- info: 'SvelteElements.Pkg06Props11.selM_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.selM_ok

/-- info: 'SvelteElements.Pkg06Props11.markN_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.markN_ok

/-- info: 'SvelteElements.Pkg06Props11.markL_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.markL_ok

/-- info: 'SvelteElements.Pkg06Props11.destroyN_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.destroyN_ok

/-- info: 'SvelteElements.Pkg06Props11.destroyL_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.destroyL_ok

/-- info: 'SvelteElements.Pkg06Props11.destroyBr_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.destroyBr_ok

/-- info: 'SvelteElements.Pkg06Props11.travN_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.travN_ok

/-- info: 'SvelteElements.Pkg06Props11.travL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.travL_ok

/-- info: 'SvelteElements.Pkg06Props11.runN_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.runN_ok

/-- info: 'SvelteElements.Pkg06Props11.runL_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.runL_ok

/-- info: 'SvelteElements.Pkg06Props11.machine_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.machine_ok

/-- info: 'SvelteElements.Pkg06Props11.op_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.op_log

/-- info: 'SvelteElements.Pkg06Props11.scriptM_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.scriptM_log

/-- info: 'SvelteElements.Pkg06Props11.mount_script' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.mount_script

/-- info: 'SvelteElements.Pkg06Props11.srvScript_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.srvScript_ok

/-- info: 'SvelteElements.Pkg06Props11.srv_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.srv_ok

/-- info: 'SvelteElements.Pkg06Props11.srvL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.srvL_ok

/-- info: 'SvelteElements.Pkg06Props11.srvSel_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.srvSel_ok

/-- info: 'SvelteElements.Pkg06Props11.srvLog_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.srvLog_ok

/-- info: 'SvelteElements.Pkg06Props11.Rec.NoHost.proper' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.Rec.NoHost.proper

/-- info: 'SvelteElements.Pkg06Props11.mem_setAttr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.mem_setAttr

/-- info: 'SvelteElements.Pkg06Props11.getAttr_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.getAttr_mem

/-- info: 'SvelteElements.Pkg06Props11.Rec.NoHost.set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.Rec.NoHost.set

/-- info: 'SvelteElements.Pkg06Props11.Rec.NoHost.hostOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.Rec.NoHost.hostOf

/-- info: 'SvelteElements.Pkg06Props11.hides_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.hides_host

/-- info: 'SvelteElements.Pkg06Props11.foldl_noHost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.foldl_noHost

/-- info: 'SvelteElements.Pkg06Props11.addArg_noHost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.addArg_noHost

/-- info: 'SvelteElements.Pkg06Props11.build_noHost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.build_noHost

/-- info: 'SvelteElements.Pkg06Props11.enter_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.enter_below

/-- info: 'SvelteElements.Pkg06Props11.recAt_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.recAt_below

/-- info: 'SvelteElements.Pkg06Props11.recAt_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.recAt_child

/-- info: 'SvelteElements.Pkg06Props11.walk_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.walk_below

/-- info: 'SvelteElements.Pkg06Props11.walkL_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.walkL_below

/-- info: 'SvelteElements.Pkg06Props11.walkSel_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.walkSel_below

/-- info: 'SvelteElements.Pkg06Props11.walk_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.walk_root

/-- info: 'SvelteElements.Pkg06Props11.given_noHost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.given_noHost

/-- info: 'SvelteElements.Pkg06Props11.hosted_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.hosted_record

/-- info: 'SvelteElements.Pkg06Props11.annot_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.annot_unit

/-- info: 'SvelteElements.Pkg06Props11.annot_what' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.annot_what

/-- info: 'SvelteElements.Pkg06Props11.annot_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.annot_host

/-- info: 'SvelteElements.Pkg06Props11.flushLive_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.flushLive_log

/-- info: 'SvelteElements.Pkg06Props11.events_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.events_suffix

/-- info: 'SvelteElements.Pkg06Props11.reached_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.reached_record

/-- info: 'SvelteElements.Pkg06Props11.during_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.during_host

/-- info: 'SvelteElements.Pkg06Props11.filter_annot_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.filter_annot_same

/-- info: 'SvelteElements.Pkg06Props11.filter_annot_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.filter_annot_ne

/-- info: 'SvelteElements.Pkg06Props11.winv_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.winv_new

/-- info: 'SvelteElements.Pkg06Props11.winv_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.winv_set

/-- info: 'SvelteElements.Pkg06Props11.hosted_events_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.hosted_events_ok

/-- info: 'SvelteElements.Pkg06Props11.winv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.winv_step

/-- info: 'SvelteElements.Pkg06Props11.winv_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.winv_runs

/-- info: 'SvelteElements.Pkg06Props11.log_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.log_spec

/-- info: 'SvelteElements.Pkg06Props11.log_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.log_complete

/-- info: 'SvelteElements.Pkg06Props11.host_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.host_value

/-- info: 'SvelteElements.Pkg06Props11.script_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.script_host

/-- info: 'SvelteElements.Pkg06Props11.child_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.child_host

/-- info: 'SvelteElements.Pkg06Props11.regular_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.regular_host

/-- info: 'SvelteElements.Pkg06Props11.Examples.reached_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.Examples.reached_of

/-- info: 'SvelteElements.Pkg06Props11.srvScript_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.srvScript_log

/-- info: 'SvelteElements.Pkg06Props11.app_events_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.app_events_ok

/-- info: 'SvelteElements.Pkg06Props11.attempt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.attempt_ok

/-- info: 'SvelteElements.Pkg06Props11.makeApp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.makeApp_ok

/-- info: 'SvelteElements.Pkg06Props11.app_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.app_record

/-- info: 'SvelteElements.Pkg06Props11.regular_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.regular_entry

/-- info: 'SvelteElements.Pkg06Props11.script_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg06Props11.script_regular
