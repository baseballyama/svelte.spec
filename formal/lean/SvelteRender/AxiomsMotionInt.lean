/-
  Annex D.6 (SvelteRender), area motion-int: axiom audit of the invariants of the reachable states
  of the machine of removable units (`SvelteRender/MotionIntBal.lean`,
  `SvelteRender/MotionIntReach.lean`, `SvelteRender/MotionIntTree.lean`). Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking). See
  sec-annex-d-render-motion-int.
-/
import SvelteRender.MotionIntReach
import SvelteRender.MotionIntTree

/-- info: 'SvelteRender.MotionU.Live.pendb_live' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.pendb_live

/-- info: 'SvelteRender.MotionU.Live.remL_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.remL_pos

/-- info: 'SvelteRender.MotionU.Live.HL.of_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.HL.of_pends

/-- info: 'SvelteRender.MotionU.Live.abortOpt_pends' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.abortOpt_pends

/-- info: 'SvelteRender.MotionU.Live.BalK.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.BalK.trans

/-- info: 'SvelteRender.MotionU.Live.BalK.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.BalK.mono

/-- info: 'SvelteRender.MotionU.Live.Bal.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Bal.trans

/-- info: 'SvelteRender.MotionU.Live.Bal.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Bal.refl

/-- info: 'SvelteRender.MotionU.Live.Bal.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Bal.of_eq

/-- info: 'SvelteRender.MotionU.Live.Bal.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Bal.setRun

/-- info: 'SvelteRender.MotionU.Live.Quiet.of_pend' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Quiet.of_pend

/-- info: 'SvelteRender.MotionU.Live.Bal.abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Bal.abortRun

/-- info: 'SvelteRender.MotionU.Live.Bal.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Bal.abortOpt

/-- info: 'SvelteRender.MotionU.Live.decr_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.decr_live

/-- info: 'SvelteRender.MotionU.Live.BalK.closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.BalK.closure

/-- info: 'SvelteRender.MotionU.Live.quiet_intro' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.quiet_intro

/-- info: 'SvelteRender.MotionU.Live.Mon.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Mon.refl

/-- info: 'SvelteRender.MotionU.Live.Mon.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Mon.trans

/-- info: 'SvelteRender.MotionU.Live.outb_mon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.outb_mon

/-- info: 'SvelteRender.MotionU.Live.RunsMono.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RunsMono.refl

/-- info: 'SvelteRender.MotionU.Live.RunsMono.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RunsMono.trans

/-- info: 'SvelteRender.MotionU.Live.RunsMono.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RunsMono.of_eq

/-- info: 'SvelteRender.MotionU.Live.RunsMono.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RunsMono.setRun

/-- info: 'SvelteRender.MotionU.Live.RunsMono.push' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RunsMono.push

/-- info: 'SvelteRender.MotionU.Live.OroSame.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OroSame.refl

/-- info: 'SvelteRender.MotionU.Live.OroSame.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OroSame.trans

/-- info: 'SvelteRender.MotionU.Live.OroSame.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OroSame.of_eq

/-- info: 'SvelteRender.MotionU.Live.OroSame.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OroSame.setMgr

/-- info: 'SvelteRender.MotionU.Live.getConfig_pends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.getConfig_pends

/-- info: 'SvelteRender.MotionU.Live.fold_failed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.fold_failed

/-- info: 'SvelteRender.MotionU.Live.BalK.mono'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.BalK.mono'

/-- info: 'SvelteRender.MotionU.Live.Step.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.trans

/-- info: 'SvelteRender.MotionU.Live.Step.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.mono

/-- info: 'SvelteRender.MotionU.Live.Step.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.refl

/-- info: 'SvelteRender.MotionU.Live.Step.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.of_eq

/-- info: 'SvelteRender.MotionU.Live.Step.addLog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.addLog

/-- info: 'SvelteRender.MotionU.Live.Step.ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.ite

/-- info: 'SvelteRender.MotionU.Live.Step.itep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.itep

/-- info: 'SvelteRender.MotionU.Live.Step.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.setMgr

/-- info: 'SvelteRender.MotionU.Live.Step.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.abortOpt

/-- info: 'SvelteRender.MotionU.Live.Step.closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.closure

/-- info: 'SvelteRender.MotionU.Live.Step.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.setRun

/-- info: 'SvelteRender.MotionU.Live.Step.fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.fin

/-- info: 'SvelteRender.MotionU.Live.setRun_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.setRun_self

/-- info: 'SvelteRender.MotionU.Live.Step.finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.finishRun

/-- info: 'SvelteRender.MotionU.Live.Quiet.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Quiet.of_eq

/-- info: 'SvelteRender.MotionU.Live.abortOpt_runs_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.abortOpt_runs_ne

/-- info: 'SvelteRender.MotionU.Live.Step.startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.startRun

/-- info: 'SvelteRender.MotionU.Live.Step.getConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.getConfig

/-- info: 'SvelteRender.MotionU.Live.cnt_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.cnt_push

/-- info: 'SvelteRender.MotionU.Live.Step.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.push

/-- info: 'SvelteRender.MotionU.Live.Step.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.tail

/-- info: 'SvelteRender.MotionU.Live.Step.runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.runTransition

/-- info: 'SvelteRender.MotionU.Live.decr_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.decr_runs

/-- info: 'SvelteRender.MotionU.Live.abortOpt_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.abortOpt_len

/-- info: 'SvelteRender.MotionU.Live.finishRun_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.finishRun_len

/-- info: 'SvelteRender.MotionU.Live.startRun_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.startRun_len

/-- info: 'SvelteRender.MotionU.Live.runTransition_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.runTransition_facts

/-- info: 'SvelteRender.MotionU.Live.OStep.of_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OStep.of_step

/-- info: 'SvelteRender.MotionU.Live.OStep.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OStep.refl

/-- info: 'SvelteRender.MotionU.Live.OStep.transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OStep.transitionOut

/-- info: 'SvelteRender.MotionU.Live.OStep.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OStep.trans

/-- info: 'SvelteRender.MotionU.Live.OStep.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.OStep.fold

/-- info: 'SvelteRender.MotionU.Live.liftC_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.liftC_none

/-- info: 'SvelteRender.MotionU.Live.liftC_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.liftC_append

/-- info: 'SvelteRender.MotionU.Live.liftC_liftC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.liftC_liftC

/-- info: 'SvelteRender.MotionU.Live.liftC_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.liftC_fst

/-- info: 'SvelteRender.MotionU.Live.mem_liftC_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.mem_liftC_some

/-- info: 'SvelteRender.MotionU.Live.mem_liftC_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.mem_liftC_none

/-- info: 'SvelteRender.MotionU.Live.mem_liftC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.mem_liftC

/-- info: 'SvelteRender.MotionU.Live.uniq_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.uniq_owner

/-- info: 'SvelteRender.MotionU.Live.tOfL_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tOfL_own

/-- info: 'SvelteRender.MotionU.Live.tOfU_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tOfU_own

/-- info: 'SvelteRender.MotionU.Live.Acc.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Acc.perm

/-- info: 'SvelteRender.MotionU.Live.Inv.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Inv.perm

/-- info: 'SvelteRender.MotionU.Live.cnt_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.cnt_pos

/-- info: 'SvelteRender.MotionU.Live.Acc.quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Acc.quiet

/-- info: 'SvelteRender.MotionU.Live.Inv.quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Inv.quiet

/-- info: 'SvelteRender.MotionU.Live.Quiet.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Quiet.mono

/-- info: 'SvelteRender.MotionU.Live.Step.lv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.lv

/-- info: 'SvelteRender.MotionU.Live.NewCp.of_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.NewCp.of_len

/-- info: 'SvelteRender.MotionU.Live.NewCp.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.NewCp.trans

/-- info: 'SvelteRender.MotionU.Live.WStep.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.WStep.trans

/-- info: 'SvelteRender.MotionU.Live.WStep.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.WStep.refl

/-- info: 'SvelteRender.MotionU.Live.WStep.of_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.WStep.of_step

/-- info: 'SvelteRender.MotionU.Live.WStep.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.WStep.abortOpt

/-- info: 'SvelteRender.MotionU.Live.WStep.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.WStep.of_eq

/-- info: 'SvelteRender.MotionU.Live.Struct.of_wstep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Struct.of_wstep

/-- info: 'SvelteRender.MotionU.Live.Acc.of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Acc.of_step

/-- info: 'SvelteRender.MotionU.Live.Inv.of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Inv.of_step

/-- info: 'SvelteRender.MotionU.Live.Inv.of_wstep_failed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Inv.of_wstep_failed

/-- info: 'SvelteRender.MotionU.Live.good_setMgrI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.good_setMgrI

/-- info: 'SvelteRender.MotionU.Live.Step.setMgrI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Step.setMgrI

/-- info: 'SvelteRender.MotionU.Live.Struct.set_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Struct.set_failed

/-- info: 'SvelteRender.MotionU.Live.Quiet.of_eq'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Quiet.of_eq'

/-- info: 'SvelteRender.MotionU.Live.inv_transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_transitionIn

/-- info: 'SvelteRender.MotionU.Live.inv_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_intros

/-- info: 'SvelteRender.MotionU.Live.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.lookup_mem

/-- info: 'SvelteRender.MotionU.Live.DStep.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.DStep.trans

/-- info: 'SvelteRender.MotionU.Live.DStep.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.DStep.refl

/-- info: 'SvelteRender.MotionU.Live.DStep.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.DStep.of_eq

/-- info: 'SvelteRender.MotionU.Live.DStep.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.DStep.abortOpt

/-- info: 'SvelteRender.MotionU.Live.DStep.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.DStep.setMgr

/-- info: 'SvelteRender.MotionU.Live.DStep.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.DStep.cancel

/-- info: 'SvelteRender.MotionU.Live.Inv.of_dstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Inv.of_dstep

/-- info: 'SvelteRender.MotionU.Live.Ab.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Ab.mono

/-- info: 'SvelteRender.MotionU.Live.Acc.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Acc.drop

/-- info: 'SvelteRender.MotionU.Live.DStep.stopRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.DStep.stopRuns

/-- info: 'SvelteRender.MotionU.Live.ab_stopRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ab_stopRuns

/-- info: 'SvelteRender.MotionU.Live.dTail_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dTail_len

/-- info: 'SvelteRender.MotionU.Live.destroy_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.destroy_fold

/-- info: 'SvelteRender.MotionU.Live.destroyEl_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.destroyEl_eq

/-- info: 'SvelteRender.MotionU.Live.dstep_dAnim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dstep_dAnim

/-- info: 'SvelteRender.MotionU.Live.dstep_dTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dstep_dTd

/-- info: 'SvelteRender.MotionU.Live.dstep_dRec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dstep_dRec

/-- info: 'SvelteRender.MotionU.Live.inv_destroyEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_destroyEl

/-- info: 'SvelteRender.MotionU.Live.Z.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Z.mono

/-- info: 'SvelteRender.MotionU.Live.Acc.quietZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Acc.quietZ

/-- info: 'SvelteRender.MotionU.Live.perm_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.perm_of_count

/-- info: 'SvelteRender.MotionU.Live.liftC_ms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.liftC_ms

/-- info: 'SvelteRender.MotionU.Live.inv_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_destroyL

/-- info: 'SvelteRender.MotionU.Live.inv_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_destroyU

/-- info: 'SvelteRender.MotionU.Live.Struct.of_ostep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Struct.of_ostep

/-- info: 'SvelteRender.MotionU.Live.Struct.push_pend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Struct.push_pend

/-- info: 'SvelteRender.MotionU.Live.pauseUnit_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.pauseUnit_fst

/-- info: 'SvelteRender.MotionU.Live.pauseUnit_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.pauseUnit_snd

/-- info: 'SvelteRender.MotionU.Live.inv_pauseUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_pauseUnit

/-- info: 'SvelteRender.MotionU.Live.inv_resumeUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_resumeUnit

/-- info: 'SvelteRender.MotionU.Live.z_of_done' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.z_of_done

/-- info: 'SvelteRender.MotionU.Live.Z.or_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Z.or_some

/-- info: 'SvelteRender.MotionU.Live.inv_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_sweepL

/-- info: 'SvelteRender.MotionU.Live.inv_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_sweepU

/-- info: 'SvelteRender.MotionU.Live.tinv_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_sweep

/-- info: 'SvelteRender.MotionU.Live.Dead.of_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dead.of_step

/-- info: 'SvelteRender.MotionU.Live.Dead.of_dstep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dead.of_dstep

/-- info: 'SvelteRender.MotionU.Live.hl_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.hl_of

/-- info: 'SvelteRender.MotionU.Live.hcp_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.hcp_of

/-- info: 'SvelteRender.MotionU.Live.decr_tree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.decr_tree

/-- info: 'SvelteRender.MotionU.Live.abortOpt_tree' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.abortOpt_tree

/-- info: 'SvelteRender.MotionU.Live.finishRun_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.finishRun_tree

/-- info: 'SvelteRender.MotionU.Live.startRun_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.startRun_tree

/-- info: 'SvelteRender.MotionU.Live.tinv_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_start

/-- info: 'SvelteRender.MotionU.Live.tinv_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_finish

/-- info: 'SvelteRender.MotionU.Live.nextDue_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.nextDue_spec

/-- info: 'SvelteRender.MotionU.Live.tinv_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_settle

/-- info: 'SvelteRender.MotionU.Live.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Ext.refl

/-- info: 'SvelteRender.MotionU.Live.Ext.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Ext.trans

/-- info: 'SvelteRender.MotionU.Live.Ext.len' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Ext.len

/-- info: 'SvelteRender.MotionU.Live.Ext.of_mgrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Ext.of_mgrs

/-- info: 'SvelteRender.MotionU.Live.NO.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.NO.nil

/-- info: 'SvelteRender.MotionU.Live.NO.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.NO.append

/-- info: 'SvelteRender.MotionU.Live.NO.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.NO.perm

/-- info: 'SvelteRender.MotionU.Live.mgr_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.mgr_ext

/-- info: 'SvelteRender.MotionU.Live.Inv.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Inv.ext

/-- info: 'SvelteRender.MotionU.Live.ownU_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ownU_append

/-- info: 'SvelteRender.MotionU.Live.newEl_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.newEl_ext

/-- info: 'SvelteRender.MotionU.Live.newMgrs_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.newMgrs_facts

/-- info: 'SvelteRender.MotionU.Live.UF.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.UF.nil

/-- info: 'SvelteRender.MotionU.Live.UF.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.UF.one

/-- info: 'SvelteRender.MotionU.Live.UF.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.UF.snoc

/-- info: 'SvelteRender.MotionU.Live.IF.slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.IF.slot

/-- info: 'SvelteRender.MotionU.Live.IF.el' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.IF.el

/-- info: 'SvelteRender.MotionU.Live.IF.pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.IF.pre

/-- info: 'SvelteRender.MotionU.Live.newMgrs_ext'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.newMgrs_ext'

/-- info: 'SvelteRender.MotionU.Live.inst_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inst_facts

/-- info: 'SvelteRender.MotionU.Live.inv_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_create

/-- info: 'SvelteRender.MotionU.Live.Inv.of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Inv.of_eq

/-- info: 'SvelteRender.MotionU.Live.Dead.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dead.of_eq

/-- info: 'SvelteRender.MotionU.Live.tinv_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_failCheck

/-- info: 'SvelteRender.MotionU.Live.tinv_finishStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_finishStep

/-- info: 'SvelteRender.MotionU.Live.frame_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.frame_tail

/-- info: 'SvelteRender.MotionU.Live.tinv_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_frame

/-- info: 'SvelteRender.MotionU.Live.getConfig_tree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.getConfig_tree

/-- info: 'SvelteRender.MotionU.Live.runTransition_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.runTransition_tree

/-- info: 'SvelteRender.MotionU.Live.transitionIn_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.transitionIn_tree

/-- info: 'SvelteRender.MotionU.Live.intros_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.intros_tree

/-- info: 'SvelteRender.MotionU.Live.ownL_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ownL_cons

/-- info: 'SvelteRender.MotionU.Live.keep_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.keep_case

/-- info: 'SvelteRender.MotionU.Live.el_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.el_case

/-- info: 'SvelteRender.MotionU.Live.inv_resolveL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_resolveL

/-- info: 'SvelteRender.MotionU.Live.Inv.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Inv.empty

/-- info: 'SvelteRender.MotionU.Live.tinv_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_mount

/-- info: 'SvelteRender.MotionU.Live.tinv_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_resolve

/-- info: 'SvelteRender.MotionU.Live.perm_swap3' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.perm_swap3

/-- info: 'SvelteRender.MotionU.Live.perm_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.perm_mid

/-- info: 'SvelteRender.MotionU.Live.fold_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.fold_units

/-- info: 'SvelteRender.MotionU.Live.ownU_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ownU_one

/-- info: 'SvelteRender.MotionU.Live.mem_snoc_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.mem_snoc_of

/-- info: 'SvelteRender.MotionU.Live.inv_slotUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_slotUpd

/-- info: 'SvelteRender.MotionU.Live.Acc.of_eq'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Acc.of_eq'

/-- info: 'SvelteRender.MotionU.Live.inv_applyAnimation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_applyAnimation

/-- info: 'SvelteRender.MotionU.Live.foldl_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.foldl_inv

/-- info: 'SvelteRender.MotionU.Live.fold_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.fold_keys

/-- info: 'SvelteRender.MotionU.Live.inv_eachUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_eachUpd

/-- info: 'SvelteRender.MotionU.Live.conf_instL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.conf_instL

/-- info: 'SvelteRender.MotionU.Live.sweepU_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.sweepU_mem

/-- info: 'SvelteRender.MotionU.Live.conf_sweepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.conf_sweepL

/-- info: 'SvelteRender.MotionU.Live.el_caseC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.el_caseC

/-- info: 'SvelteRender.MotionU.Live.slot_caseC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.slot_caseC

/-- info: 'SvelteRender.MotionU.Live.keep_caseC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.keep_caseC

/-- info: 'SvelteRender.MotionU.Live.inv_destroyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_destroyOn

/-- info: 'SvelteRender.MotionU.Live.ite_and' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ite_and

/-- info: 'SvelteRender.MotionU.Live.inv_createDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_createDyn

/-- info: 'SvelteRender.MotionU.Live.inv_updDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_updDyn

/-- info: 'SvelteRender.MotionU.Live.inv_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_updL

/-- info: 'SvelteRender.MotionU.Live.tinv_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tinv_flush

/-- info: 'SvelteRender.MotionU.Live.decr_failed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.decr_failed

/-- info: 'SvelteRender.MotionU.Live.abortOpt_failed' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.abortOpt_failed

/-- info: 'SvelteRender.MotionU.Live.finishRun_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.finishRun_failed

/-- info: 'SvelteRender.MotionU.Live.startRun_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.startRun_failed

/-- info: 'SvelteRender.MotionU.Live.shape_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.shape_sweep

/-- info: 'SvelteRender.MotionU.Live.shape_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.shape_settle

/-- info: 'SvelteRender.MotionU.Live.shape_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.shape_failCheck

/-- info: 'SvelteRender.MotionU.Live.shape_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.shape_finish

/-- info: 'SvelteRender.MotionU.Live.shape_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.shape_frame

/-- info: 'SvelteRender.MotionU.Live.shape_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.shape_mount

/-- info: 'SvelteRender.MotionU.Live.shape_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.shape_flush

/-- info: 'SvelteRender.MotionU.Live.conf_resolveL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.conf_resolveL

/-- info: 'SvelteRender.MotionU.Live.shape_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.shape_resolve

/-- info: 'SvelteRender.MotionU.Live.reach_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_all

/-- info: 'SvelteRender.MotionU.Live.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_inv

/-- info: 'SvelteRender.MotionU.Live.reach_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_shape

/-- info: 'SvelteRender.MotionU.Live.inv_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_counts

/-- info: 'SvelteRender.MotionU.Live.reach_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_counts

/-- info: 'SvelteRender.MotionU.Live.inv_done_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_done_quiet

/-- info: 'SvelteRender.MotionU.Live.reach_done_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_done_quiet

/-- info: 'SvelteRender.MotionU.Live.reach_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_failed

/-- info: 'SvelteRender.MotionU.Live.inv_outro_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_outro_pending

/-- info: 'SvelteRender.MotionU.Live.reach_outro_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_outro_pending

/-- info: 'SvelteRender.MotionU.Live.inv_finishRun_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_finishRun_closure

/-- info: 'SvelteRender.MotionU.Live.reach_finishRun_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_finishRun_closure

/-- info: 'SvelteRender.MotionU.Live.inv_sweepU_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.inv_sweepU_group

/-- info: 'SvelteRender.MotionU.Live.Dec.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dec.refl

/-- info: 'SvelteRender.MotionU.Live.Dec.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dec.of_eq

/-- info: 'SvelteRender.MotionU.Live.Dec.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dec.trans

/-- info: 'SvelteRender.MotionU.Live.Dec.cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dec.cl

/-- info: 'SvelteRender.MotionU.Live.Dec.cl'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dec.cl'

/-- info: 'SvelteRender.MotionU.Live.dec_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_finishRun

/-- info: 'SvelteRender.MotionU.Live.dec_abortOpt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_abortOpt

/-- info: 'SvelteRender.MotionU.Live.dec_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_startRun

/-- info: 'SvelteRender.MotionU.Live.dec_runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_runTransition

/-- info: 'SvelteRender.MotionU.Live.dec_getConfig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_getConfig

/-- info: 'SvelteRender.MotionU.Live.getConfig_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.getConfig_eq

/-- info: 'SvelteRender.MotionU.Live.dec_transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_transitionIn

/-- info: 'SvelteRender.MotionU.Live.dec_transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_transitionOut

/-- info: 'SvelteRender.MotionU.Live.dec_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_intros

/-- info: 'SvelteRender.MotionU.Live.dec_applyAnimation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_applyAnimation

/-- info: 'SvelteRender.MotionU.Live.Dec.live_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dec.live_eq

/-- info: 'SvelteRender.MotionU.Live.Dec.pend_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Dec.pend_of

/-- info: 'SvelteRender.MotionU.Live.dec_fold_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.dec_fold_out

/-- info: 'SvelteRender.MotionU.Live.destroyEl_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.destroyEl_pends

/-- info: 'SvelteRender.MotionU.Live.remsU_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.remsU_append

/-- info: 'SvelteRender.MotionU.Live.remsU_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.remsU_one

/-- info: 'SvelteRender.MotionU.Live.remsL_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.remsL_cons

/-- info: 'SvelteRender.MotionU.Live.rems_instL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.rems_instL

/-- info: 'SvelteRender.MotionU.Live.RI.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RI.perm

/-- info: 'SvelteRender.MotionU.Live.RI.of_dec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RI.of_dec

/-- info: 'SvelteRender.MotionU.Live.RI.of_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RI.of_pends

/-- info: 'SvelteRender.MotionU.Live.RI.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RI.drop

/-- info: 'SvelteRender.MotionU.Live.RI.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RI.cancel

/-- info: 'SvelteRender.MotionU.Live.RI.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.RI.push

/-- info: 'SvelteRender.MotionU.Live.permN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.permN

/-- info: 'SvelteRender.MotionU.Live.ri_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_destroyL

/-- info: 'SvelteRender.MotionU.Live.ri_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_destroyU

/-- info: 'SvelteRender.MotionU.Live.ri_pauseUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_pauseUnit

/-- info: 'SvelteRender.MotionU.Live.resumeUnit_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.resumeUnit_snd

/-- info: 'SvelteRender.MotionU.Live.ri_resumeUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_resumeUnit

/-- info: 'SvelteRender.MotionU.Live.done_not_pending' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.done_not_pending

/-- info: 'SvelteRender.MotionU.Live.ri_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_sweepL

/-- info: 'SvelteRender.MotionU.Live.ri_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_sweepU

/-- info: 'SvelteRender.MotionU.Live.ri_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_create

/-- info: 'SvelteRender.MotionU.Live.ri_fold_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_fold_units

/-- info: 'SvelteRender.MotionU.Live.ri_slotUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_slotUpd

/-- info: 'SvelteRender.MotionU.Live.ri_foldl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_foldl

/-- info: 'SvelteRender.MotionU.Live.ri_fold_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_fold_keys

/-- info: 'SvelteRender.MotionU.Live.ri_eachUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_eachUpd

/-- info: 'SvelteRender.MotionU.Live.ri_el_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_el_case

/-- info: 'SvelteRender.MotionU.Live.ri_slot_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_slot_case

/-- info: 'SvelteRender.MotionU.Live.ri_keep_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_keep_case

/-- info: 'SvelteRender.MotionU.Live.ri_destroyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_destroyOn

/-- info: 'SvelteRender.MotionU.Live.ri_createDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_createDyn

/-- info: 'SvelteRender.MotionU.Live.ri_updDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_updDyn

/-- info: 'SvelteRender.MotionU.Live.ri_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_updL

/-- info: 'SvelteRender.MotionU.Live.ri_keep_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_keep_plain

/-- info: 'SvelteRender.MotionU.Live.ri_el_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_el_plain

/-- info: 'SvelteRender.MotionU.Live.ri_resolveL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ri_resolveL

/-- info: 'SvelteRender.MotionU.Live.tri_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tri_sweep

/-- info: 'SvelteRender.MotionU.Live.tri_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tri_settle

/-- info: 'SvelteRender.MotionU.Live.tri_failCheck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tri_failCheck

/-- info: 'SvelteRender.MotionU.Live.tri_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tri_finish

/-- info: 'SvelteRender.MotionU.Live.tri_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tri_frame

/-- info: 'SvelteRender.MotionU.Live.tri_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tri_flush

/-- info: 'SvelteRender.MotionU.Live.tri_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tri_resolve

/-- info: 'SvelteRender.MotionU.Live.tri_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tri_mount

/-- info: 'SvelteRender.MotionU.Live.reach_tri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_tri

/-- info: 'SvelteRender.MotionU.Live.unitDone_agree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.unitDone_agree

/-- info: 'SvelteRender.MotionU.Live.own_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.own_sub

/-- info: 'SvelteRender.MotionU.Live.removable_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.removable_agree

/-- info: 'SvelteRender.MotionU.Live.ownR_sub_rems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.ownR_sub_rems

/-- info: 'SvelteRender.MotionU.Live.blocksL_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.blocksL_own

/-- info: 'SvelteRender.MotionU.Live.blocksU_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.blocksU_own

/-- info: 'SvelteRender.MotionU.Live.Swept.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Swept.agree

/-- info: 'SvelteRender.MotionU.Live.SweptU.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.SweptU.agree

/-- info: 'SvelteRender.MotionU.Live.destroyL_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.destroyL_frame

/-- info: 'SvelteRender.MotionU.Live.destroyU_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.destroyU_frame

/-- info: 'SvelteRender.MotionU.Live.sweepL_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.sweepL_frame

/-- info: 'SvelteRender.MotionU.Live.sweepU_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.sweepU_frame

/-- info: 'SvelteRender.MotionU.Live.sweepL_rems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.sweepL_rems

/-- info: 'SvelteRender.MotionU.Live.sweepU_rems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.sweepU_rems

/-- info: 'SvelteRender.MotionU.Live.kids_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.kids_sub

/-- info: 'SvelteRender.MotionU.Live.kids_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.kids_disjoint

/-- info: 'SvelteRender.MotionU.Live.removable_of_not_done' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.removable_of_not_done

/-- info: 'SvelteRender.MotionU.Live.removable_of_waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.removable_of_waiting

/-- info: 'SvelteRender.MotionU.Live.waiting_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.waiting_of

/-- info: 'SvelteRender.MotionU.Live.swept_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.swept_sweepL

/-- info: 'SvelteRender.MotionU.Live.sweepU_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.sweepU_spec

/-- info: 'SvelteRender.MotionU.Live.Swept.of_pends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.Swept.of_pends

/-- info: 'SvelteRender.MotionU.Live.swept_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.swept_sweep

/-- info: 'SvelteRender.MotionU.Live.tsw_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tsw_sweep

/-- info: 'SvelteRender.MotionU.Live.tsw_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tsw_settle

/-- info: 'SvelteRender.MotionU.Live.tsw_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tsw_finish

/-- info: 'SvelteRender.MotionU.Live.tsw_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tsw_frame

/-- info: 'SvelteRender.MotionU.Live.tsw_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tsw_flush

/-- info: 'SvelteRender.MotionU.Live.tsw_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tsw_resolve

/-- info: 'SvelteRender.MotionU.Live.tsw_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.tsw_mount

/-- info: 'SvelteRender.MotionU.Live.reach_swept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_swept

/-- info: 'SvelteRender.MotionU.Live.remsL_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.remsL_block

/-- info: 'SvelteRender.MotionU.Live.remsU_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.remsU_block

/-- info: 'SvelteRender.MotionU.Live.unitDone_of_pend' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.unitDone_of_pend

/-- info: 'SvelteRender.MotionU.Live.reach_branch_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_branch_gone

/-- info: 'SvelteRender.MotionU.Live.reach_item_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_item_waits

/-- info: 'SvelteRender.MotionU.Live.reach_pending_in_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_pending_in_tree

/-- info: 'SvelteRender.MotionU.Live.reach_outro_in_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_outro_in_tree

/-- info: 'SvelteRender.MotionU.Live.reach_tree_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Live.reach_tree_live
