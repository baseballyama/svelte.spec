/-
  Annex D.6 (SvelteRender), area rows-09-13-21: axiom audit of the animation frame at its clock
  time and the invariants it keeps, of the liveness of outros under frame sequences, frames of a
  fixed length and two frames, and of the timing invariant (with the identity of counterparts) of
  the machine of removable units (`SvelteRender/Rows091321Frame.lean`,
  `SvelteRender/Rows091321Live.lean`, `SvelteRender/Rows091321Timing.lean`,
  `SvelteRender/Rows091321TimingReach.lean`). Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
  for example `sorryAx` (sec-annex-d-lean-checking). See sec-annex-d-render-rows-091321.
-/
import SvelteRender.Rows091321TimingReach

/-- info: 'SvelteRender.MotionU.Rows091321.tickRuns_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tickRuns_eq

/-- info: 'SvelteRender.MotionU.Rows091321.frameF_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.frameF_tail

/-- info: 'SvelteRender.MotionU.Rows091321.AllI.clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.AllI.clock

/-- info: 'SvelteRender.MotionU.Rows091321.alli_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.alli_step

/-- info: 'SvelteRender.MotionU.Rows091321.alli_settleF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.alli_settleF

/-- info: 'SvelteRender.MotionU.Rows091321.alli_frameF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.alli_frameF

/-- info: 'SvelteRender.MotionU.Rows091321.freach_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_all

/-- info: 'SvelteRender.MotionU.Rows091321.alli_settled_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.alli_settled_done

/-- info: 'SvelteRender.MotionU.Rows091321.settleF_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.settleF_step

/-- info: 'SvelteRender.MotionU.Rows091321.settleF_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.settleF_done

/-- info: 'SvelteRender.MotionU.Rows091321.mu_lt_fuelOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.mu_lt_fuelOf

/-- info: 'SvelteRender.MotionU.Rows091321.frameF_nothing_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.frameF_nothing_due

/-- info: 'SvelteRender.MotionU.Rows091321.frameF_starts_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.frameF_starts_all

/-- info: 'SvelteRender.MotionU.Rows091321.frameF_finishes_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.frameF_finishes_all

/-- info: 'SvelteRender.MotionU.Rows091321.freach_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_live

/-- info: 'SvelteRender.MotionU.Rows091321.reach_frames' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.reach_frames

/-- info: 'SvelteRender.MotionU.Rows091321.evo_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.evo_frames

/-- info: 'SvelteRender.MotionU.Rows091321.NoWait.evo' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.NoWait.evo

/-- info: 'SvelteRender.MotionU.Rows091321.Settled.evo' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.Settled.evo

/-- info: 'SvelteRender.MotionU.Rows091321.frames_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.frames_settle

/-- info: 'SvelteRender.MotionU.Rows091321.settled_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.settled_done

/-- info: 'SvelteRender.MotionU.Rows091321.reach_live_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.reach_live_frames

/-- info: 'SvelteRender.MotionU.Rows091321.natF_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.natF_mono

/-- info: 'SvelteRender.MotionU.Rows091321.passes_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.passes_fixed

/-- info: 'SvelteRender.MotionU.Rows091321.reach_live_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.reach_live_fixed

/-- info: 'SvelteRender.MotionU.Rows091321.progressOf_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.progressOf_eq

/-- info: 'SvelteRender.MotionU.Rows091321.progR_keep' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.progR_keep

/-- info: 'SvelteRender.MotionU.Rows091321.tgt_keep' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tgt_keep

/-- info: 'SvelteRender.MotionU.Rows091321.KeepR.unab' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.KeepR.unab

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.keep

/-- info: 'SvelteRender.MotionU.Rows091321.KeepR.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.KeepR.refl

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.of_eq

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.setRun

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.abortRun

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.abortOpt

/-- info: 'SvelteRender.MotionU.Rows091321.abortOpt_now' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.abortOpt_now

/-- info: 'SvelteRender.MotionU.Rows091321.abortOpt_mgrs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.abortOpt_mgrs

/-- info: 'SvelteRender.MotionU.Rows091321.abortOpt_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.abortOpt_get

/-- info: 'SvelteRender.MotionU.Rows091321.setMgr_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.setMgr_get

/-- info: 'SvelteRender.MotionU.Rows091321.setMgr_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.setMgr_fwd

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.setMgr

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.addLog' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.addLog

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.push

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.setPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.setPhase

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.fin

/-- info: 'SvelteRender.MotionU.Rows091321.TK.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TK.refl

/-- info: 'SvelteRender.MotionU.Rows091321.TK.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TK.trans

/-- info: 'SvelteRender.MotionU.Rows091321.TK.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TK.of_eq

/-- info: 'SvelteRender.MotionU.Rows091321.TK.ti' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TK.ti

/-- info: 'SvelteRender.MotionU.Rows091321.tk_addLog' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_addLog

/-- info: 'SvelteRender.MotionU.Rows091321.tk_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_abortOpt

/-- info: 'SvelteRender.MotionU.Rows091321.tk_abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_abortRun

/-- info: 'SvelteRender.MotionU.Rows091321.tk_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_setRun

/-- info: 'SvelteRender.MotionU.Rows091321.decr_now' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.decr_now

/-- info: 'SvelteRender.MotionU.Rows091321.decr_mgrs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.decr_mgrs

/-- info: 'SvelteRender.MotionU.Rows091321.tk_decr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_decr

/-- info: 'SvelteRender.MotionU.Rows091321.tk_cancel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_cancel

/-- info: 'SvelteRender.MotionU.Rows091321.tk_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_finishRun

/-- info: 'SvelteRender.MotionU.Rows091321.finishRun_now' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.finishRun_now

/-- info: 'SvelteRender.MotionU.Rows091321.startRun_now' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.startRun_now

/-- info: 'SvelteRender.MotionU.Rows091321.tk_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_startRun

/-- info: 'SvelteRender.MotionU.Rows091321.tk_setMgr_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_setMgr_keep

/-- info: 'SvelteRender.MotionU.Rows091321.tk_getConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_getConfig

/-- info: 'SvelteRender.MotionU.Rows091321.rt_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.rt_facts

/-- info: 'SvelteRender.MotionU.Rows091321.RId.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.RId.refl

/-- info: 'SvelteRender.MotionU.Rows091321.RId.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.RId.of_eq

/-- info: 'SvelteRender.MotionU.Rows091321.RId.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.RId.trans

/-- info: 'SvelteRender.MotionU.Rows091321.RId.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.RId.setRun

/-- info: 'SvelteRender.MotionU.Rows091321.RId.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.RId.abortOpt

/-- info: 'SvelteRender.MotionU.Rows091321.finishRun_rid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.finishRun_rid

/-- info: 'SvelteRender.MotionU.Rows091321.startRun_rid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.startRun_rid

/-- info: 'SvelteRender.MotionU.Rows091321.rt_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.rt_last

/-- info: 'SvelteRender.MotionU.Rows091321.tk_runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_runTransition

/-- info: 'SvelteRender.MotionU.Rows091321.tk_foldl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_foldl

/-- info: 'SvelteRender.MotionU.Rows091321.tk_inert' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_inert

/-- info: 'SvelteRender.MotionU.Rows091321.getConfig_mgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.getConfig_mgr

/-- info: 'SvelteRender.MotionU.Rows091321.getConfig_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.getConfig_el

/-- info: 'SvelteRender.MotionU.Rows091321.getConfig_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.getConfig_runs

/-- info: 'SvelteRender.MotionU.Rows091321.tk_rtStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_rtStep

/-- info: 'SvelteRender.MotionU.Rows091321.tk_cfg_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_cfg_get

/-- info: 'SvelteRender.MotionU.Rows091321.tk_transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_transitionIn

/-- info: 'SvelteRender.MotionU.Rows091321.tk_transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_transitionOut

/-- info: 'SvelteRender.MotionU.Rows091321.tk_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_intros

/-- info: 'SvelteRender.MotionU.Rows091321.tk_pauseUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_pauseUnit

/-- info: 'SvelteRender.MotionU.Rows091321.tk_resumeUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_resumeUnit

/-- info: 'SvelteRender.MotionU.Rows091321.tk_animTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_animTail

/-- info: 'SvelteRender.MotionU.Rows091321.tk_applyAnimation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_applyAnimation

/-- info: 'SvelteRender.MotionU.Rows091321.tk_stopFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_stopFold

/-- info: 'SvelteRender.MotionU.Rows091321.tk_destroyEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_destroyEl

/-- info: 'SvelteRender.MotionU.Rows091321.tk_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_destroyL

/-- info: 'SvelteRender.MotionU.Rows091321.tk_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_destroyU

/-- info: 'SvelteRender.MotionU.Rows091321.tk_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_sweepL

/-- info: 'SvelteRender.MotionU.Rows091321.tk_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_sweepU

/-- info: 'SvelteRender.MotionU.Rows091321.tk_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_sweep

/-- info: 'SvelteRender.MotionU.Rows091321.tk_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_failCheck

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.ext

/-- info: 'SvelteRender.MotionU.Rows091321.instL_now' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.instL_now

/-- info: 'SvelteRender.MotionU.Rows091321.tk_instL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_instL

/-- info: 'SvelteRender.MotionU.Rows091321.tk_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_create

/-- info: 'SvelteRender.MotionU.Rows091321.tk_newEl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_newEl

/-- info: 'SvelteRender.MotionU.Rows091321.tk_newMgrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_newMgrs

/-- info: 'SvelteRender.MotionU.Rows091321.tk_foldP' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_foldP

/-- info: 'SvelteRender.MotionU.Rows091321.tk_slotUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_slotUpd

/-- info: 'SvelteRender.MotionU.Rows091321.tk_eachUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_eachUpd

/-- info: 'SvelteRender.MotionU.Rows091321.tk_destroyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_destroyOn

/-- info: 'SvelteRender.MotionU.Rows091321.tk_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_updL

/-- info: 'SvelteRender.MotionU.Rows091321.nextDue_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.nextDue_eq

/-- info: 'SvelteRender.MotionU.Rows091321.dueOf_some' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.dueOf_some

/-- info: 'SvelteRender.MotionU.Rows091321.due_dueOf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.due_dueOf

/-- info: 'SvelteRender.MotionU.Rows091321.ndGood_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ndGood_step

/-- info: 'SvelteRender.MotionU.Rows091321.ndGood_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ndGood_fold

/-- info: 'SvelteRender.MotionU.Rows091321.nextDue_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.nextDue_min

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.advance

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.due_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.due_ge

/-- info: 'SvelteRender.MotionU.Rows091321.TIL.raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TIL.raise

/-- info: 'SvelteRender.MotionU.Rows091321.ti_settleStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_settleStep

/-- info: 'SvelteRender.MotionU.Rows091321.ti_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_settle

/-- info: 'SvelteRender.MotionU.Rows091321.mu_lt_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.mu_lt_fuel

/-- info: 'SvelteRender.MotionU.Rows091321.ti_settleF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_settleF

/-- info: 'SvelteRender.MotionU.Rows091321.ti_frameF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_frameF

/-- info: 'SvelteRender.MotionU.Rows091321.ti_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_finish

/-- info: 'SvelteRender.MotionU.Rows091321.tk_resolveL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tk_resolveL

/-- info: 'SvelteRender.MotionU.Rows091321.ti_init' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_init

/-- info: 'SvelteRender.MotionU.Rows091321.ti_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_mount

/-- info: 'SvelteRender.MotionU.Rows091321.ti_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_flush

/-- info: 'SvelteRender.MotionU.Rows091321.ti_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.ti_resolve

/-- info: 'SvelteRender.MotionU.Rows091321.MReach.freach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.MReach.freach

/-- info: 'SvelteRender.MotionU.Rows091321.mreach_ti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.mreach_ti

/-- info: 'SvelteRender.MotionU.Rows091321.tgt01' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.tgt01

/-- info: 'SvelteRender.MotionU.Rows091321.TI.t1_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TI.t1_unit

/-- info: 'SvelteRender.MotionU.Rows091321.TI.progress_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TI.progress_unit

/-- info: 'SvelteRender.MotionU.Rows091321.fabs_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.fabs_le_one

/-- info: 'SvelteRender.MotionU.Rows091321.TI.dur_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.TI.dur_le

/-- info: 'SvelteRender.MotionU.Rows091321.reach_counterpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.reach_counterpart

/-- info: 'SvelteRender.MotionU.Rows091321.reach_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.reach_reverse

/-- info: 'SvelteRender.MotionU.Rows091321.reach_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.reach_progress

/-- info: 'SvelteRender.MotionU.Rows091321.reach_due_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.reach_due_ge

/-- info: 'SvelteRender.MotionU.Rows091321.reach_live_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.reach_live_two
