/-
  Annex D.1, the effects of the extended machine and of the base machine at the end of each flush
  (sec-annex-d-lean-machine-sim): axiom audit. Each `#guard_msgs` fails the build if a theorem of
  `MachineSimExt.lean`, `MachineSimBase.lean`, `MachineSim.lean` or `MachineSimRuns.lean` depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`.
-/
import SvelteReactivity.MachineSimExamples
import SvelteReactivity.MachineSimRuns

/-- info: 'SvelteReactivity.XSim.treadsE_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.treadsE_congr

/-- info: 'SvelteReactivity.XSim.lookup_recordX_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lookup_recordX_some

/-- info: 'SvelteReactivity.XSim.lookup_recordX_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lookup_recordX_isSome

/-- info: 'SvelteReactivity.XSim.path_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.path_reads

/-- info: 'SvelteReactivity.XSim.agrees_oracle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.agrees_oracle

/-- info: 'SvelteReactivity.XSim.path_done_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.path_done_rep

/-- info: 'SvelteReactivity.XSim.rep_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.rep_congr

/-- info: 'SvelteReactivity.XSim.ro_noWrite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.ro_noWrite

/-- info: 'SvelteReactivity.XSim.Frag.noWrites' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.Frag.noWrites

/-- info: 'SvelteReactivity.XSim.VR.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.VR.step

/-- info: 'SvelteReactivity.XSim.si_effs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_effs

/-- info: 'SvelteReactivity.XSim.si_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_d

/-- info: 'SvelteReactivity.XSim.si_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_oset

/-- info: 'SvelteReactivity.XSim.verStep_lw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.verStep_lw

/-- info: 'SvelteReactivity.XSim.setS_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.setS_vs

/-- info: 'SvelteReactivity.XSim.schedule_effs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.schedule_effs

/-- info: 'SvelteReactivity.XSim.foldl_schedule_effs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.foldl_schedule_effs

/-- info: 'SvelteReactivity.XSim.si_schedule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_schedule

/-- info: 'SvelteReactivity.XSim.si_markAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_markAll

/-- info: 'SvelteReactivity.XSim.si_wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_wr

/-- info: 'SvelteReactivity.XSim.get_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.get_val

/-- info: 'SvelteReactivity.XSim.get_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.get_vs

/-- info: 'SvelteReactivity.XSim.get_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.get_fresh

/-- info: 'SvelteReactivity.XSim.readE_tracked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.readE_tracked

/-- info: 'SvelteReactivity.XSim.readE_untracked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.readE_untracked

/-- info: 'SvelteReactivity.XSim.checkDepsE_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.checkDepsE_vs

/-- info: 'SvelteReactivity.XSim.isDirtyE_si' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.isDirtyE_si

/-- info: 'SvelteReactivity.XSim.teardownE_id' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.teardownE_id

/-- info: 'SvelteReactivity.XSim.si_clearKids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_clearKids

/-- info: 'SvelteReactivity.XSim.si_abortE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_abortE

/-- info: 'SvelteReactivity.XSim.si_startRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_startRun

/-- info: 'SvelteReactivity.XSim.startRun_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.startRun_shape

/-- info: 'SvelteReactivity.XSim.commitRun_si' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.commitRun_si

/-- info: 'SvelteReactivity.XSim.si_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_create

/-- info: 'SvelteReactivity.XSim.si_markDead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_markDead

/-- info: 'SvelteReactivity.XSim.tracksTop_frag' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.tracksTop_frag

/-- info: 'SvelteReactivity.XSim.read_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.read_step

/-- info: 'SvelteReactivity.XSim.exc_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.exc_in

/-- info: 'SvelteReactivity.XSim.go_si' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.go_si

/-- info: 'SvelteReactivity.XSim.LK.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.LK.refl

/-- info: 'SvelteReactivity.XSim.LK.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.LK.trans

/-- info: 'SvelteReactivity.XSim.lk_effs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lk_effs

/-- info: 'SvelteReactivity.XSim.lk_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lk_oset

/-- info: 'SvelteReactivity.XSim.lk_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lk_same

/-- info: 'SvelteReactivity.XSim.lk_schedule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lk_schedule

/-- info: 'SvelteReactivity.XSim.lk_startRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lk_startRun

/-- info: 'SvelteReactivity.XSim.lk_commitRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lk_commitRun

/-- info: 'SvelteReactivity.XSim.foldl_schedule_next' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.foldl_schedule_next

/-- info: 'SvelteReactivity.XSim.lk_isDirtyE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lk_isDirtyE

/-- info: 'SvelteReactivity.XSim.live_create' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.live_create

/-- info: 'SvelteReactivity.XSim.lk_create_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.lk_create_ne

/-- info: 'SvelteReactivity.XSim.markDead_live' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.markDead_live

/-- info: 'SvelteReactivity.XSim.go_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.go_live

/-- info: 'SvelteReactivity.XSim.FReach.mreach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.FReach.mreach

/-- info: 'SvelteReactivity.XSim.settle_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.settle_ok

/-- info: 'SvelteReactivity.XSim.si_init' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.si_init

/-- info: 'SvelteReactivity.XSim.freach_si' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.freach_si

/-- info: 'SvelteReactivity.XSim.flush_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.flush_values

/-- info: 'SvelteReactivity.XSim.BP.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.BP.refl

/-- info: 'SvelteReactivity.XSim.BP.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.BP.trans

/-- info: 'SvelteReactivity.XSim.BP.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.BP.same

/-- info: 'SvelteReactivity.XSim.execEff_ro' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.execEff_ro

/-- info: 'SvelteReactivity.XSim.scheduleEffect_bp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.scheduleEffect_bp

/-- info: 'SvelteReactivity.XSim.siStep_bp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.siStep_bp

/-- info: 'SvelteReactivity.XSim.selfInval_bp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.selfInval_bp

/-- info: 'SvelteReactivity.XSim.selfInvalIf_bp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.selfInvalIf_bp

/-- info: 'SvelteReactivity.XSim.recheck_bp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.recheck_bp

/-- info: 'SvelteReactivity.XSim.runEff_bp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.runEff_bp

/-- info: 'SvelteReactivity.XSim.BP.ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.BP.ok

/-- info: 'SvelteReactivity.XSim.runBody_bp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.runBody_bp

/-- info: 'SvelteReactivity.XSim.runEffect_bp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.runEffect_bp

/-- info: 'SvelteReactivity.XSim.isDirtyEff_bp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.isDirtyEff_bp

/-- info: 'SvelteReactivity.XSim.visit_bp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.visit_bp

/-- info: 'SvelteReactivity.XSim.foldl_visit_bp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.foldl_visit_bp

/-- info: 'SvelteReactivity.XSim.step_bp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.step_bp

/-- info: 'SvelteReactivity.XSim.flushLoop_bp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.flushLoop_bp

/-- info: 'SvelteReactivity.XSim.flush_bp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.flush_bp

/-- info: 'SvelteReactivity.XSim.liftE_ro' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.liftE_ro

/-- info: 'SvelteReactivity.XSim.ofBaseM_frag' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.ofBaseM_frag

/-- info: 'SvelteReactivity.XSim.treadsE_lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.treadsE_lift

/-- info: 'SvelteReactivity.XSim.reachesWrite_ro' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.reachesWrite_ro

/-- info: 'SvelteReactivity.XSim.trueVal_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.trueVal_val

/-- info: 'SvelteReactivity.XSim.JReach.base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.JReach.base

/-- info: 'SvelteReactivity.XSim.JReach.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.JReach.ext

/-- info: 'SvelteReactivity.XSim.base_set_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.base_set_fields

/-- info: 'SvelteReactivity.XSim.base_destroyTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.base_destroyTop

/-- info: 'SvelteReactivity.XSim.markAll_fields' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.markAll_fields

/-- info: 'SvelteReactivity.XSim.wr_effs_next' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.wr_effs_next

/-- info: 'SvelteReactivity.XSim.setS_sval' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.setS_sval

/-- info: 'SvelteReactivity.XSim.jreach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.jreach_inv

/-- info: 'SvelteReactivity.XSim.sim_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.sim_flush

/-! ### The runs of a flush (`MachineSimRuns.lean`) -/

/-- info: 'SvelteReactivity.XSim.BRuns.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.BRuns.refl

/-- info: 'SvelteReactivity.XSim.BRuns.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.BRuns.same

/-- info: 'SvelteReactivity.XSim.BRuns.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.BRuns.trans

/-- info: 'SvelteReactivity.XSim.siStep_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.siStep_log

/-- info: 'SvelteReactivity.XSim.selfInval_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.selfInval_log

/-- info: 'SvelteReactivity.XSim.selfInvalIf_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.selfInvalIf_log

/-- info: 'SvelteReactivity.XSim.recheck_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.recheck_log

/-- info: 'SvelteReactivity.XSim.runEff_log' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.runEff_log

/-- info: 'SvelteReactivity.XSim.runBody_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.runBody_log

/-- info: 'SvelteReactivity.XSim.isDirtyEff_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XSim.isDirtyEff_log

/-- info: 'SvelteReactivity.XSim.visit_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.visit_runs

/-- info: 'SvelteReactivity.XSim.foldl_visit_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.foldl_visit_runs

/-- info: 'SvelteReactivity.XSim.step_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.step_runs

/-- info: 'SvelteReactivity.XSim.flushLoop_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.flushLoop_runs

/-- info: 'SvelteReactivity.XSim.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.flush_runs

/-- info: 'SvelteReactivity.XSim.flushLoop_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.flushLoop_zero

/-- info: 'SvelteReactivity.XSim.flush_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.flush_zero

/-- info: 'SvelteReactivity.XSim.bro_noWrite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.bro_noWrite

/-- info: 'SvelteReactivity.XSim.sim_flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XSim.sim_flush_runs
