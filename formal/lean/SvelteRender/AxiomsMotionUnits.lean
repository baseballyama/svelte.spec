/-
  Annex D.6 (SvelteRender): axiom audit of the model of transitions with units
  (`SvelteRender/MotionUnits.lean`, `SvelteRender/MotionUnitsInv.lean`, the command
  `SvelteRender/MotionUnitsCommand.lean`). Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx` (sec-annex-d-lean-checking).
-/
import SvelteRender.MotionUnitsInv
import SvelteRender.MotionUnitsCommand
import SvelteRender.MotionNested

/-- info: 'SvelteRender.MotionU.countP_modify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.countP_modify

/-- info: 'SvelteRender.MotionU.countP_modify_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.countP_modify_none

/-- info: 'SvelteRender.MotionU.BalK.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.BalK.trans

/-- info: 'SvelteRender.MotionU.BalK.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.BalK.mono

/-- info: 'SvelteRender.MotionU.Bal.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Bal.trans

/-- info: 'SvelteRender.MotionU.Bal.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Bal.refl

/-- info: 'SvelteRender.MotionU.Bal.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Bal.of_eq

/-- info: 'SvelteRender.MotionU.cnt_setRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.cnt_setRun

/-- info: 'SvelteRender.MotionU.Bal.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Bal.setRun

/-- info: 'SvelteRender.MotionU.Quiet.of_pend' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Quiet.of_pend

/-- info: 'SvelteRender.MotionU.Bal.abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Bal.abortRun

/-- info: 'SvelteRender.MotionU.Bal.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Bal.abortOpt

/-- info: 'SvelteRender.MotionU.decr_idle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.decr_idle

/-- info: 'SvelteRender.MotionU.decr_pend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.decr_pend

/-- info: 'SvelteRender.MotionU.BalK.closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.BalK.closure

/-- info: 'SvelteRender.MotionU.Good.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Good.of_eq

/-- info: 'SvelteRender.MotionU.setRun_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.setRun_get

/-- info: 'SvelteRender.MotionU.Good.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Good.setRun

/-- info: 'SvelteRender.MotionU.Good.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Good.setMgr

/-- info: 'SvelteRender.MotionU.Good.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Good.abortOpt

/-- info: 'SvelteRender.MotionU.Good.decr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Good.decr

/-- info: 'SvelteRender.MotionU.Good.quiet_intro' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Good.quiet_intro

/-- info: 'SvelteRender.MotionU.BalK.mono'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.BalK.mono'

/-- info: 'SvelteRender.MotionU.Step.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.trans

/-- info: 'SvelteRender.MotionU.Step.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.mono

/-- info: 'SvelteRender.MotionU.Step.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.refl

/-- info: 'SvelteRender.MotionU.Step.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.of_eq

/-- info: 'SvelteRender.MotionU.Step.addLog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.addLog

/-- info: 'SvelteRender.MotionU.Step.ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.ite

/-- info: 'SvelteRender.MotionU.Step.itep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.itep

/-- info: 'SvelteRender.MotionU.Step.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.setMgr

/-- info: 'SvelteRender.MotionU.Step.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.abortOpt

/-- info: 'SvelteRender.MotionU.Step.closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.closure

/-- info: 'SvelteRender.MotionU.Step.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.setRun

/-- info: 'SvelteRender.MotionU.Step.fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.fin

/-- info: 'SvelteRender.MotionU.setRun_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.setRun_self

/-- info: 'SvelteRender.MotionU.Step.finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.finishRun

/-- info: 'SvelteRender.MotionU.Quiet.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Quiet.of_eq

/-- info: 'SvelteRender.MotionU.abortOpt_runs_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.abortOpt_runs_ne

/-- info: 'SvelteRender.MotionU.Step.startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.startRun

/-- info: 'SvelteRender.MotionU.Step.getConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.getConfig

/-- info: 'SvelteRender.MotionU.cnt_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.cnt_push

/-- info: 'SvelteRender.MotionU.Step.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.push

/-- info: 'SvelteRender.MotionU.Step.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.tail

/-- info: 'SvelteRender.MotionU.Step.runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Step.runTransition

/-- info: 'SvelteRender.MotionU.OStep.of_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.OStep.of_step

/-- info: 'SvelteRender.MotionU.OStep.transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.OStep.transitionOut

/-- info: 'SvelteRender.MotionU.OStep.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.OStep.trans

/-- info: 'SvelteRender.MotionU.OStep.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.OStep.fold

/-- info: 'SvelteRender.MotionU.tOfL_mgr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.tOfL_mgr

/-- info: 'SvelteRender.MotionU.tOfU_mgr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.tOfU_mgr

/-- info: 'SvelteRender.MotionU.cnt_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.cnt_new

/-- info: 'SvelteRender.MotionU.pauseUnit_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.pauseUnit_counts

/-- info: 'SvelteRender.MotionU.decr_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.decr_pends

/-- info: 'SvelteRender.MotionU.finishRun_outro_pends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.finishRun_outro_pends

/-- info: 'SvelteRender.MotionU.finishRun_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.finishRun_closure

/-- info: 'SvelteRender.MotionU.getConfig_cached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.getConfig_cached

/-- info: 'SvelteRender.MotionU.abortOpt_failed' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.abortOpt_failed

/-- info: 'SvelteRender.MotionU.destroyEl_failed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.destroyEl_failed

/-- info: 'SvelteRender.MotionU.destroyL_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.destroyL_failed

/-- info: 'SvelteRender.MotionU.destroyU_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.destroyU_failed

/-- info: 'SvelteRender.MotionU.failCheck_cancels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.failCheck_cancels

/-- info: 'SvelteRender.MotionU.unitDone_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.unitDone_eq

/-- info: 'SvelteRender.MotionU.NoNewDone.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.NoNewDone.refl

/-- info: 'SvelteRender.MotionU.NoNewDone.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.NoNewDone.trans

/-- info: 'SvelteRender.MotionU.NoNewDone.of_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.NoNewDone.of_pends

/-- info: 'SvelteRender.MotionU.NoNewDone.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.NoNewDone.cancel

/-- info: 'SvelteRender.MotionU.unitDone_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.unitDone_mono

/-- info: 'SvelteRender.MotionU.destroyEl_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.destroyEl_pends

/-- info: 'SvelteRender.MotionU.destroyL_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.destroyL_mono

/-- info: 'SvelteRender.MotionU.destroyU_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.destroyU_mono

/-- info: 'SvelteRender.MotionU.sweepL_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.sweepL_mono

/-- info: 'SvelteRender.MotionU.sweepU_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.sweepU_mono

/-- info: 'SvelteRender.MotionU.sweepU_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.sweepU_group

/-! ### SvelteRender.MotionNested -/

/-- info: 'SvelteRender.MotionU.fold_units' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.fold_units

/-- info: 'SvelteRender.MotionU.pauseUnit_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.pauseUnit_same

/-- info: 'SvelteRender.MotionU.resumeUnit_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.resumeUnit_same

/-- info: 'SvelteRender.MotionU.slot_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.slot_nested

/-- info: 'SvelteRender.MotionU.fold_units_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.fold_units_of

/-- info: 'SvelteRender.MotionU.each_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.each_nested

/-- info: 'SvelteRender.MotionU.stopRuns_rel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.stopRuns_rel

/-- info: 'SvelteRender.MotionU.stopRuns_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.stopRuns_eq

/-- info: 'SvelteRender.MotionU.stopRuns_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.stopRuns_len

/-- info: 'SvelteRender.MotionU.stopRuns_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.stopRuns_get
