/-
  Annex D.6 (SvelteRender), area render-motion: axiom audit. Each `#guard_msgs` fails the build if
  a theorem of the files `MotionRun.lean`, `MotionProofs.lean`, `MotionInvariants.lean` and
  `MotionLib.lean` depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx`. Every theorem of these files is listed here (sec-annex-d-lean-checking,
  sec-annex-d-render-motion).
-/
import SvelteRender.MotionRun
import SvelteRender.MotionProofs
import SvelteRender.MotionLib
import SvelteRender.MotionInvariants
import SvelteRender.MotionFix

/-- info: 'SvelteRender.Motion.fabs_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fabs_nonneg

/-- info: 'SvelteRender.Motion.fabs_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fabs_of_nonneg

/-- info: 'SvelteRender.Motion.fabs_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fabs_of_nonpos

/-- info: 'SvelteRender.Motion.startTiming_dur' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Motion.startTiming_dur

/-- info: 'SvelteRender.Motion.progress_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.progress_start

/-- info: 'SvelteRender.Motion.progress_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.progress_end

/-- info: 'SvelteRender.Motion.progress_continuous_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.progress_continuous_end

/-- info: 'SvelteRender.Motion.reverse_intro_to_outro_dur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.reverse_intro_to_outro_dur

/-- info: 'SvelteRender.Motion.reverse_outro_to_intro_dur' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.reverse_outro_to_intro_dur

/-- info: 'SvelteRender.Motion.linear_intro_speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.linear_intro_speed

/-- info: 'SvelteRender.Motion.linear_outro_speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.linear_outro_speed

/-- info: 'SvelteRender.Motion.progress_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.progress_bounds

/-- info: 'SvelteRender.Motion.natF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.natF_nonneg

/-- info: 'SvelteRender.Motion.natF_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.natF_pos

/-- info: 'SvelteRender.Motion.keyframes_first_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.keyframes_first_last

/-- info: 'SvelteRender.Motion.tOf_eq_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.tOf_eq_spec

/-- info: 'SvelteRender.Motion.global_in_tOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.global_in_tOf

/-- info: 'SvelteRender.Motion.local_in_tOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.local_in_tOf

/-- info: 'SvelteRender.Motion.removed_not_in_tOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.removed_not_in_tOf

/-- info: 'SvelteRender.Motion.intro_global' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.intro_global

/-- info: 'SvelteRender.Motion.intro_local' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.intro_local

/-- info: 'SvelteRender.Motion.intro_disabled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.intro_disabled

/-- info: 'SvelteRender.Motion.intro_out_only' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.intro_out_only

/-- info: 'SvelteRender.Motion.lastEnd_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.lastEnd_ge

/-- info: 'SvelteRender.Motion.lastEnd_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.lastEnd_mem

/-- info: 'SvelteRender.Motion.outroEnd_reversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.outroEnd_reversed

/-- info: 'SvelteRender.Motion.decr_cancelled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.decr_cancelled

/-- info: 'SvelteRender.Motion.nextDue_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.nextDue_live

/-- info: 'SvelteRender.Motion.animate_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.animate_run

/-- info: 'SvelteRender.Motion.animate_unchanged' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.animate_unchanged

/-- info: 'SvelteRender.Motion.animate_resumed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.animate_resumed

/-- info: 'SvelteRender.Motion.fix_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fix_restores

/-- info: 'SvelteRender.Motion.animation_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.animation_full

/-- info: 'SvelteRender.Motion.flip_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.flip_first

/-- info: 'SvelteRender.Motion.flip_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.flip_last

/-- info: 'SvelteRender.Motion.flip_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.flip_same

/-- info: 'SvelteRender.Motion.transitions_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.transitions_natural

/-- info: 'SvelteRender.Motion.transitions_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.transitions_start

/-- info: 'SvelteRender.Motion.fade_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fade_monotone

/-- info: 'SvelteRender.Motion.crossfade_pairs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.crossfade_pairs

/-- info: 'SvelteRender.Motion.crossfade_fallback' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.crossfade_fallback

/-- info: 'SvelteRender.Motion.crossfade_first_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.crossfade_first_last

/-- info: 'SvelteRender.Motion.setPend_pends_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.setPend_pends_self

/-- info: 'SvelteRender.Motion.setPend_pends_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.setPend_pends_other

/-- info: 'SvelteRender.Motion.decr_before_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.decr_before_last

/-- info: 'SvelteRender.Motion.decr_last_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.decr_last_removes

/-- info: 'SvelteRender.Motion.Cancelled.of_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.Cancelled.of_pends

/-- info: 'SvelteRender.Motion.Cancelled.setPend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.Cancelled.setPend

/-- info: 'SvelteRender.Motion.foldl_pends' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Motion.foldl_pends

/-- info: 'SvelteRender.Motion.foldl_cancelled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.foldl_cancelled

/-- info: 'SvelteRender.Motion.abortOpt_pends' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Motion.abortOpt_pends

/-- info: 'SvelteRender.Motion.stopRuns_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.stopRuns_pends

/-- info: 'SvelteRender.Motion.getConfig_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.getConfig_pends

/-- info: 'SvelteRender.Motion.ite_cancelled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Motion.ite_cancelled

/-- info: 'SvelteRender.Motion.destroyList_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.destroyList_cancelled

/-- info: 'SvelteRender.Motion.removeBranch_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.removeBranch_cancelled

/-- info: 'SvelteRender.Motion.decr_cancelled_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.decr_cancelled_stays

/-- info: 'SvelteRender.Motion.finishRun_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.finishRun_cancelled

/-- info: 'SvelteRender.Motion.startRun_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.startRun_cancelled

/-- info: 'SvelteRender.Motion.runTransition_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.runTransition_cancelled

/-- info: 'SvelteRender.Motion.transitionIn_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.transitionIn_cancelled

/-- info: 'SvelteRender.Motion.transitionOut_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.transitionOut_cancelled

/-- info: 'SvelteRender.Motion.instList_pends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.instList_pends

/-- info: 'SvelteRender.Motion.addBranch_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.addBranch_cancelled

/-- info: 'SvelteRender.Motion.pauseBranch_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.pauseBranch_cancelled

/-- info: 'SvelteRender.Motion.resumeBranch_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.resumeBranch_cancels

/-- info: 'SvelteRender.Motion.resumeBranch_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.resumeBranch_cancelled

/-- info: 'SvelteRender.Motion.updList_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.updList_cancelled

/-- info: 'SvelteRender.Motion.settle_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.settle_cancelled

/-- info: 'SvelteRender.Motion.frame_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.frame_cancelled

/-- info: 'SvelteRender.Motion.setVar_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.setVar_cancelled

/-- info: 'SvelteRender.Motion.decr_of_cancelled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.decr_of_cancelled

/-- info: 'SvelteRender.Motion.resume_never_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.resume_never_removes

/-- info: 'SvelteRender.Motion.resumeBranch_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.resumeBranch_spec

/-- info: 'SvelteRender.Motion.instList_mgrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.instList_mgrs

/-- info: 'SvelteRender.Motion.instList_mgr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.instList_mgr

/-- info: 'SvelteRender.Motion.instList_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.instList_sound

/-- info: 'SvelteRender.Motion.instList_runs_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.instList_runs_log

/-- info: 'SvelteRender.Motion.mount_no_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.mount_no_intro

/-- info: 'SvelteRender.Motion.mount_top_level_intro' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.mount_top_level_intro

/-! ### SvelteRender.MotionFix -/

/-- info: 'SvelteRender.Motion.fix_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fix_size

/-- info: 'SvelteRender.Motion.fix_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fix_other

/-- info: 'SvelteRender.Motion.fix_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fix_place

/-- info: 'SvelteRender.Motion.fixSeq_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fixSeq_single

/-- info: 'SvelteRender.Motion.fix_order_matters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Motion.fix_order_matters
