/-
  Annex D.1, rows 05 and 07 of sec-annex-d-coverage (sec-annex-d-lean-rows-05-07-once): axiom
  audit of `Rows0507OnceExt.lean` (the run-once bound of reactivity.inv.termination in the
  extended machine, sec-annex-d-lean-machine-ext, for effects that create effects at any depth) and
  of `Rows0507OnceExtExamples.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx`. The `#guard` checks of `Rows0507OnceExtExamples.lean` are imported so that
  they are built.
-/
import SvelteReactivity.Rows0507OnceExt
import SvelteReactivity.Rows0507OnceExtExamples

/-- info: 'SvelteReactivity.XM.progless_nw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.progless_nw

/-- info: 'SvelteReactivity.XM.cnt_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.cnt_append

/-- info: 'SvelteReactivity.XM.OI.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.OI.refl

/-- info: 'SvelteReactivity.XM.StepC.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.StepC.trans

/-- info: 'SvelteReactivity.XM.dirtyB_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dirtyB_proj

/-- info: 'SvelteReactivity.XM.OI.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.OI.step

/-- info: 'SvelteReactivity.XM.running_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.running_map

/-- info: 'SvelteReactivity.XM.proj_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.proj_oset

/-- info: 'SvelteReactivity.XM.stepC_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.stepC_of

/-- info: 'SvelteReactivity.XM.StepC.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.StepC.refl

/-- info: 'SvelteReactivity.XM.stepC_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.stepC_same

/-- info: 'SvelteReactivity.XM.drainD_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.drainD_effs

/-- info: 'SvelteReactivity.XM.readE_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.readE_effs

/-- info: 'SvelteReactivity.XM.isDirtyE_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.isDirtyE_effs

/-- info: 'SvelteReactivity.XM.pl_checkDepsE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.pl_checkDepsE

/-- info: 'SvelteReactivity.XM.pl_isDirtyE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.pl_isDirtyE

/-- info: 'SvelteReactivity.XM.checkDepsE_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.checkDepsE_clean

/-- info: 'SvelteReactivity.XM.isDirtyE_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.isDirtyE_clean

/-- info: 'SvelteReactivity.XM.clearKids_stepC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.clearKids_stepC

/-- info: 'SvelteReactivity.XM.detach_stepC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.detach_stepC

/-- info: 'SvelteReactivity.XM.markDead_stepC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markDead_stepC

/-- info: 'SvelteReactivity.XM.abortE_stepC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortE_stepC

/-- info: 'SvelteReactivity.XM.teardownE_stepC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.teardownE_stepC

/-- info: 'SvelteReactivity.XM.readE_stepC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.readE_stepC

/-- info: 'SvelteReactivity.XM.isDirtyE_stepC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.isDirtyE_stepC

/-- info: 'SvelteReactivity.XM.setRq_stepC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setRq_stepC

/-- info: 'SvelteReactivity.XM.attach_stepC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.attach_stepC

/-- info: 'SvelteReactivity.XM.create_stepC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.create_stepC

/-- info: 'SvelteReactivity.XM.schedule_stepC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.schedule_stepC

/-- info: 'SvelteReactivity.XM.ensureBatch_stepC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ensureBatch_stepC

/-- info: 'SvelteReactivity.XM.OI.nostart' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.OI.nostart

/-- info: 'SvelteReactivity.XM.OI.exc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.OI.exc

/-- info: 'SvelteReactivity.XM.OI.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.OI.start

/-- info: 'SvelteReactivity.XM.stk_map_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.stk_map_cons

/-- info: 'SvelteReactivity.XM.startRun_oi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.startRun_oi

/-- info: 'SvelteReactivity.XM.commitRun_oi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commitRun_oi

/-- info: 'SvelteReactivity.XM.abruptRun_oi' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abruptRun_oi

/-- info: 'SvelteReactivity.XM.Q.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Q.refl

/-- info: 'SvelteReactivity.XM.Q.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Q.trans

/-- info: 'SvelteReactivity.XM.StepC.q' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.StepC.q

/-- info: 'SvelteReactivity.XM.cnt_q' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.cnt_q

/-- info: 'SvelteReactivity.XM.stk_nil_of_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.stk_nil_of_map

/-- info: 'SvelteReactivity.XM.go_oncec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_oncec

/-- info: 'SvelteReactivity.XM.RIC.nw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.RIC.nw

/-- info: 'SvelteReactivity.XM.setS_lw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.setS_lw

/-- info: 'SvelteReactivity.XM.wr_lw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wr_lw

/-- info: 'SvelteReactivity.XM.wrList_lw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_lw

/-- info: 'SvelteReactivity.XM.drainD_ric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.drainD_ric

/-- info: 'SvelteReactivity.XM.ric_settle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ric_settle

/-- info: 'SvelteReactivity.XM.mreach_ric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mreach_ric

/-- info: 'SvelteReactivity.XM.flush_once_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_once_nested

/-- info: 'SvelteReactivity.XM.flushSync_once_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flushSync_once_nested

/-- info: 'SvelteReactivity.XM.mount_once_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mount_once_nested

/-- info: 'SvelteReactivity.Once.ExtExamples.nestG_nw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Once.ExtExamples.nestG_nw

/-- info: 'SvelteReactivity.Once.ExtExamples.nestG_acyclic' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Once.ExtExamples.nestG_acyclic
