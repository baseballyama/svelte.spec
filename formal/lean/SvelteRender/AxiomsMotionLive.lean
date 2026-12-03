/-
  Annex D.6 (SvelteRender), area motion-live: axiom audit of the liveness of outros and outro
  groups (`SvelteRender/MotionLive.lean`, `SvelteRender/MotionLiveInv.lean`,
  `SvelteRender/MotionLiveTree.lean`, `SvelteRender/MotionLiveReach.lean`). Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking). See
  sec-annex-d-render-motion-live.
-/
import SvelteRender.MotionLiveReach

/-- info: 'SvelteRender.MotionU.Liveness.Evo.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.Evo.refl

/-- info: 'SvelteRender.MotionU.Liveness.Evo.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.Evo.trans

/-- info: 'SvelteRender.MotionU.Liveness.Evo.wt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.Evo.wt_le

/-- info: 'SvelteRender.MotionU.Liveness.Evo.abort' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.Evo.abort

/-- info: 'SvelteRender.MotionU.Liveness.Evo.fin' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.Evo.fin

/-- info: 'SvelteRender.MotionU.Liveness.Evo.styled' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.Evo.styled

/-- info: 'SvelteRender.MotionU.Liveness.Evo.start' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.Evo.start

/-- info: 'SvelteRender.MotionU.Liveness.REvo.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.refl

/-- info: 'SvelteRender.MotionU.Liveness.REvo.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.of_eq

/-- info: 'SvelteRender.MotionU.Liveness.REvo.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.trans

/-- info: 'SvelteRender.MotionU.Liveness.REvo.get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.get

/-- info: 'SvelteRender.MotionU.Liveness.REvo.back' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.back

/-- info: 'SvelteRender.MotionU.Liveness.REvo.wt_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.wt_bound

/-- info: 'SvelteRender.MotionU.Liveness.REvo.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.setRun

/-- info: 'SvelteRender.MotionU.Liveness.REvo.abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.abortRun

/-- info: 'SvelteRender.MotionU.Liveness.REvo.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.abortOpt

/-- info: 'SvelteRender.MotionU.Liveness.abortRun_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.abortRun_wt

/-- info: 'SvelteRender.MotionU.Liveness.sum_le_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.sum_le_of_pointwise

/-- info: 'SvelteRender.MotionU.Liveness.sum_lt_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.sum_lt_of_pointwise

/-- info: 'SvelteRender.MotionU.Liveness.REvo.mu_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.mu_le

/-- info: 'SvelteRender.MotionU.Liveness.REvo.mu_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.mu_lt

/-- info: 'SvelteRender.MotionU.Liveness.wt_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.wt_le_two

/-- info: 'SvelteRender.MotionU.Liveness.mu_le_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.mu_le_len

/-- info: 'SvelteRender.MotionU.Liveness.REvo.addLog' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.addLog

/-- info: 'SvelteRender.MotionU.Liveness.REvo.decr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.decr

/-- info: 'SvelteRender.MotionU.Liveness.REvo.setMgr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.setMgr

/-- info: 'SvelteRender.MotionU.Liveness.finishRun_evo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.finishRun_evo

/-- info: 'SvelteRender.MotionU.Liveness.abortOpt_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.abortOpt_phase

/-- info: 'SvelteRender.MotionU.Liveness.startRun_evo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.startRun_evo

/-- info: 'SvelteRender.MotionU.Liveness.evo_stopFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.evo_stopFold

/-- info: 'SvelteRender.MotionU.Liveness.evo_destroyEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.evo_destroyEl

/-- info: 'SvelteRender.MotionU.Liveness.evo_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.evo_destroyL

/-- info: 'SvelteRender.MotionU.Liveness.evo_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.evo_destroyU

/-- info: 'SvelteRender.MotionU.Liveness.evo_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.evo_sweepL

/-- info: 'SvelteRender.MotionU.Liveness.evo_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.evo_sweepU

/-- info: 'SvelteRender.MotionU.Liveness.REvo.sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.REvo.sweep

/-- info: 'SvelteRender.MotionU.Liveness.nextDue_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.nextDue_none

/-- info: 'SvelteRender.MotionU.Liveness.nextDue_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.nextDue_runs

/-- info: 'SvelteRender.MotionU.Liveness.settle_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.settle_step

/-- info: 'SvelteRender.MotionU.Liveness.settle_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.settle_done

/-- info: 'SvelteRender.MotionU.Liveness.frame_tail_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.frame_tail_runs

/-- info: 'SvelteRender.MotionU.Liveness.frame_nothing_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.frame_nothing_due

/-- info: 'SvelteRender.MotionU.Liveness.lt_le_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.lt_le_false

/-- info: 'SvelteRender.MotionU.Liveness.exists_ub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.exists_ub

/-- info: 'SvelteRender.MotionU.Liveness.mem_waitDues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.mem_waitDues

/-- info: 'SvelteRender.MotionU.Liveness.mem_playEnds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.mem_playEnds

/-- info: 'SvelteRender.MotionU.Liveness.frame_starts_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.frame_starts_all

/-- info: 'SvelteRender.MotionU.Liveness.frame_finishes_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.frame_finishes_all

/-- info: 'SvelteRender.MotionU.Liveness.two_frames_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.two_frames_settle

/-- info: 'SvelteRender.MotionU.Liveness.PK.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.PK.refl

/-- info: 'SvelteRender.MotionU.Liveness.PK.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.PK.trans

/-- info: 'SvelteRender.MotionU.Liveness.PK.of_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.PK.of_eq

/-- info: 'SvelteRender.MotionU.Liveness.pok_modify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pok_modify

/-- info: 'SvelteRender.MotionU.Liveness.pk_setRun' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_setRun

/-- info: 'SvelteRender.MotionU.Liveness.pk_setMgr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_setMgr

/-- info: 'SvelteRender.MotionU.Liveness.pk_addLog' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_addLog

/-- info: 'SvelteRender.MotionU.Liveness.pk_decr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_decr

/-- info: 'SvelteRender.MotionU.Liveness.pk_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_cancel

/-- info: 'SvelteRender.MotionU.Liveness.pk_abortOpt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_abortOpt

/-- info: 'SvelteRender.MotionU.Liveness.pk_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_finishRun

/-- info: 'SvelteRender.MotionU.Liveness.pk_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_startRun

/-- info: 'SvelteRender.MotionU.Liveness.pk_getConfig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_getConfig

/-- info: 'SvelteRender.MotionU.Liveness.pk_runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_runTransition

/-- info: 'SvelteRender.MotionU.Liveness.getConfig_eq'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.getConfig_eq'

/-- info: 'SvelteRender.MotionU.Liveness.pk_transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_transitionIn

/-- info: 'SvelteRender.MotionU.Liveness.pk_transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_transitionOut

/-- info: 'SvelteRender.MotionU.Liveness.pk_foldl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_foldl

/-- info: 'SvelteRender.MotionU.Liveness.pk_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_intros

/-- info: 'SvelteRender.MotionU.Liveness.pk_pauseUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_pauseUnit

/-- info: 'SvelteRender.MotionU.Liveness.pk_resumeUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_resumeUnit

/-- info: 'SvelteRender.MotionU.Liveness.pk_applyAnimation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_applyAnimation

/-- info: 'SvelteRender.MotionU.Liveness.pk_destroyEl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_destroyEl

/-- info: 'SvelteRender.MotionU.Liveness.pk_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_destroyL

/-- info: 'SvelteRender.MotionU.Liveness.pk_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_destroyU

/-- info: 'SvelteRender.MotionU.Liveness.pk_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_sweepL

/-- info: 'SvelteRender.MotionU.Liveness.pk_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_sweepU

/-- info: 'SvelteRender.MotionU.Liveness.pk_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_sweep

/-- info: 'SvelteRender.MotionU.Liveness.pk_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_failCheck

/-- info: 'SvelteRender.MotionU.Liveness.pk_now' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_now

/-- info: 'SvelteRender.MotionU.Liveness.pk_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_settle

/-- info: 'SvelteRender.MotionU.Liveness.pk_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_frame

/-- info: 'SvelteRender.MotionU.Liveness.pk_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_finish

/-- info: 'SvelteRender.MotionU.Liveness.pk_instL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_instL

/-- info: 'SvelteRender.MotionU.Liveness.pk_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_create

/-- info: 'SvelteRender.MotionU.Liveness.gU_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.gU_iff

/-- info: 'SvelteRender.MotionU.Liveness.gL_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.gL_nil

/-- info: 'SvelteRender.MotionU.Liveness.gU_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.gU_nil

/-- info: 'SvelteRender.MotionU.Liveness.j_fold_units' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_fold_units

/-- info: 'SvelteRender.MotionU.Liveness.j_fold_keys' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_fold_keys

/-- info: 'SvelteRender.MotionU.Liveness.mem_snoc_of'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.mem_snoc_of'

/-- info: 'SvelteRender.MotionU.Liveness.g_instL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.g_instL

/-- info: 'SvelteRender.MotionU.Liveness.g_sweep_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.g_sweep_both

/-- info: 'SvelteRender.MotionU.Liveness.j_slotUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_slotUpd

/-- info: 'SvelteRender.MotionU.Liveness.j_eachUpd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_eachUpd

/-- info: 'SvelteRender.MotionU.Liveness.j_destroyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_destroyOn

/-- info: 'SvelteRender.MotionU.Liveness.pk_newEl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_newEl

/-- info: 'SvelteRender.MotionU.Liveness.pk_newMgrs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.pk_newMgrs

/-- info: 'SvelteRender.MotionU.Liveness.j_slot_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_slot_case

/-- info: 'SvelteRender.MotionU.Liveness.j_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_conv

/-- info: 'SvelteRender.MotionU.Liveness.j_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_updL

/-- info: 'SvelteRender.MotionU.Liveness.j_resolveL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.j_resolveL

/-- info: 'SvelteRender.MotionU.Liveness.linv_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.linv_sweep

/-- info: 'SvelteRender.MotionU.Liveness.linv_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.linv_settle

/-- info: 'SvelteRender.MotionU.Liveness.linv_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.linv_failCheck

/-- info: 'SvelteRender.MotionU.Liveness.linv_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.linv_finish

/-- info: 'SvelteRender.MotionU.Liveness.linv_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.linv_frame

/-- info: 'SvelteRender.MotionU.Liveness.linv_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.linv_flush

/-- info: 'SvelteRender.MotionU.Liveness.linv_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.linv_resolve

/-- info: 'SvelteRender.MotionU.Liveness.linv_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.linv_mount

/-- info: 'SvelteRender.MotionU.Liveness.reach_linv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.reach_linv

/-- info: 'SvelteRender.MotionU.Liveness.reach_pending_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.reach_pending_pos

/-- info: 'SvelteRender.MotionU.Liveness.gL_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.gL_blocks

/-- info: 'SvelteRender.MotionU.Liveness.gU_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.gU_blocks

/-- info: 'SvelteRender.MotionU.Liveness.reach_shown_no_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.reach_shown_no_group

/-- info: 'SvelteRender.MotionU.Liveness.reach_group_leaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.reach_group_leaving

/-- info: 'SvelteRender.MotionU.Liveness.reach_item_waits_leaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.reach_item_waits_leaving

/-- info: 'SvelteRender.MotionU.Liveness.cnt_zero_of_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.cnt_zero_of_settled

/-- info: 'SvelteRender.MotionU.Liveness.reach_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.reach_live

/-- info: 'SvelteRender.MotionU.Liveness.g_sweep_both.gsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.g_sweep_both.gsL

/-- info: 'SvelteRender.MotionU.Liveness.g_sweep_both.gsU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.g_sweep_both.gsU

/-- info: 'SvelteRender.MotionU.Liveness.reach_pending_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.reach_pending_runs

/-- info: 'SvelteRender.MotionU.Liveness.reach_group_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.reach_group_running

/-- info: 'SvelteRender.MotionU.Liveness.flush_group_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Liveness.flush_group_removed
