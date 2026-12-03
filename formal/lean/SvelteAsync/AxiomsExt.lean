/-
  Annex D.9 (SvelteAsync), extensions of the models (sec-annex-d-async-ext): axiom audit. Each
  `#guard_msgs` fails the build if a theorem of the files `Ext*.lean` depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`.
  Every theorem of those files is listed here: 156, the stated theorems and the fields of
  the structures of propositions (`AInv`, `RJ`, `RB`, `RH`, `OInv`) (sec-annex-d-lean-checking, sec-annex-d-async-ext).
-/
import SvelteAsync.ExtExe

/-- info: 'SvelteAsync.Full.extraEval_blk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.extraEval_blk

/-- info: 'SvelteAsync.Full.mem_abortsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mem_abortsOf

/-- info: 'SvelteAsync.Full.foldl_fst' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.foldl_fst

/-- info: 'SvelteAsync.Full.revalBS_fst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalBS_fst

/-- info: 'SvelteAsync.Full.revalHS_fst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalHS_fst

/-- info: 'SvelteAsync.Full.advanceS_fst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.advanceS_fst

/-- info: 'SvelteAsync.Full.stabS_fst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.stabS_fst

/-- info: 'SvelteAsync.Full.stepSg_fst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.stepSg_fst

/-- info: 'SvelteAsync.Full.initSg_fst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.initSg_fst

/-- info: 'SvelteAsync.Full.good_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.good_mono

/-- info: 'SvelteAsync.Full.good_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.good_app

/-- info: 'SvelteAsync.Full.relJ_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.relJ_good

/-- info: 'SvelteAsync.Full.revalBS_good_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalBS_good_fold

/-- info: 'SvelteAsync.Full.revalBS_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalBS_good

/-- info: 'SvelteAsync.Full.revalBS_all_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalBS_all_good

/-- info: 'SvelteAsync.Full.revalHS_good_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalHS_good_fold

/-- info: 'SvelteAsync.Full.sigAll_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.sigAll_good

/-- info: 'SvelteAsync.Full.revalAllS_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalAllS_good

/-- info: 'SvelteAsync.Full.log_follows' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.log_follows

/-- info: 'SvelteAsync.Full.mergeG_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mergeG_good

/-- info: 'SvelteAsync.Full.commitG_good' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.commitG_good

/-- info: 'SvelteAsync.Full.advanceS_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.advanceS_good

/-- info: 'SvelteAsync.Full.stabS_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.stabS_good

/-- info: 'SvelteAsync.Full.stepSg_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.stepSg_good

/-- info: 'SvelteAsync.Full.initSg_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.initSg_good

/-- info: 'SvelteAsync.Full.mem_curNow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mem_curNow

/-- info: 'SvelteAsync.Full.curUpd_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.curUpd_inv

/-- info: 'SvelteAsync.Full.oreach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.oreach_inv

/-- info: 'SvelteAsync.Full.oreach_reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.oreach_reach

/-- info: 'SvelteAsync.Full.ext_spec_abort_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_spec_abort_dead

/-- info: 'SvelteAsync.Full.ext_spec_not_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_spec_not_current

/-- info: 'SvelteAsync.Full.ext_cur_counted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_cur_counted

/-- info: 'SvelteAsync.Full.settleC_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.settleC_pos

/-- info: 'SvelteAsync.Full.settleC_neg' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.settleC_neg

/-- info: 'SvelteAsync.Full.settle_len_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.settle_len_le

/-- info: 'SvelteAsync.Full.settle_len_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.settle_len_lt

/-- info: 'SvelteAsync.Full.settle_len_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.settle_len_eq

/-- info: 'SvelteAsync.Full.ext_cur_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_cur_settled

/-- info: 'SvelteAsync.Full.ext_spec_pending_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_spec_pending_zero

/-- info: 'SvelteAsync.Full.ext_abort_validation_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_abort_validation_own

/-- info: 'SvelteAsync.Full.mergeSt_aborts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mergeSt_aborts

/-- info: 'SvelteAsync.Full.ext_abort_merge_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_abort_merge_view

/-- info: 'SvelteAsync.Full.ext_spec_abort_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_spec_abort_committed

/-- info: 'SvelteAsync.Full.OInv.good' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.OInv.good

/-- info: 'SvelteAsync.Full.OInv.cur' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.OInv.cur

/-- info: 'SvelteAsync.Full.OInv.all' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.OInv.all

/-- info: 'SvelteAsync.Full.mem_dropJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mem_dropJ

/-- info: 'SvelteAsync.Full.rj_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.rj_id

/-- info: 'SvelteAsync.Full.revalJ_rj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalJ_rj

/-- info: 'SvelteAsync.Full.revalB_rb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalB_rb

/-- info: 'SvelteAsync.Full.revalB_rbA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalB_rbA

/-- info: 'SvelteAsync.Full.revalH_rh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalH_rh

/-- info: 'SvelteAsync.Full.eq_of_rid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.eq_of_rid

/-- info: 'SvelteAsync.Full.eq_of_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.eq_of_id

/-- info: 'SvelteAsync.Full.revalAll_held' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.revalAll_held

/-- info: 'SvelteAsync.Full.revalAll_hseq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.revalAll_hseq

/-- info: 'SvelteAsync.Full.revalAll_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.revalAll_log

/-- info: 'SvelteAsync.Full.rb_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.rb_of

/-- info: 'SvelteAsync.Full.rh_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.rh_of

/-- info: 'SvelteAsync.Full.revalB_idx' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.revalB_idx

/-- info: 'SvelteAsync.Full.persist_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.persist_revalAll

/-- info: 'SvelteAsync.Full.ainv_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_revalAll

/-- info: 'SvelteAsync.Full.cur_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cur_revalAll

/-- info: 'SvelteAsync.Full.log_sub' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.log_sub

/-- info: 'SvelteAsync.Full.mergeSt_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mergeSt_origin

/-- info: 'SvelteAsync.Full.mergeSt_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mergeSt_ids

/-- info: 'SvelteAsync.Full.persist_sub' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.persist_sub

/-- info: 'SvelteAsync.Full.ainv_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_mergeSt

/-- info: 'SvelteAsync.Full.cur_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cur_mergeSt

/-- info: 'SvelteAsync.Full.ainv_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_commitB

/-- info: 'SvelteAsync.Full.cur_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cur_commitB

/-- info: 'SvelteAsync.Full.ainv_revealB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_revealB

/-- info: 'SvelteAsync.Full.cur_revealB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cur_revealB

/-- info: 'SvelteAsync.Full.pre_resolve' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.pre_resolve

/-- info: 'SvelteAsync.Full.ainv_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_pre

/-- info: 'SvelteAsync.Full.cur_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cur_pre

/-- info: 'SvelteAsync.Full.advance_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.advance_cases

/-- info: 'SvelteAsync.Full.ainv_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_advance

/-- info: 'SvelteAsync.Full.cur_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cur_advance

/-- info: 'SvelteAsync.Full.ainv_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_stab

/-- info: 'SvelteAsync.Full.cur_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cur_stab

/-- info: 'SvelteAsync.Full.ainv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_step

/-- info: 'SvelteAsync.Full.ainv_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ainv_empty

/-- info: 'SvelteAsync.Full.reach_ainv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.reach_ainv

/-- info: 'SvelteAsync.Full.ext_abort_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_abort_dead

/-- info: 'SvelteAsync.Full.ext_abort_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_abort_ignored

/-- info: 'SvelteAsync.Full.ext_abort_on_replace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_abort_on_replace

/-- info: 'SvelteAsync.Full.ext_abort_not_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_abort_not_current

/-- info: 'SvelteAsync.Full.AInv.bat' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.AInv.bat

/-- info: 'SvelteAsync.Full.AInv.part' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.AInv.part

/-- info: 'SvelteAsync.Full.AInv.hel' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.AInv.hel

/-- info: 'SvelteAsync.Full.AInv.dead' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.AInv.dead

/-- info: 'SvelteAsync.Full.AInv.shown' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.AInv.shown

/-- info: 'SvelteAsync.Full.RJ.id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RJ.id

/-- info: 'SvelteAsync.Full.RJ.nseq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RJ.nseq

/-- info: 'SvelteAsync.Full.RJ.runs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RJ.runs

/-- info: 'SvelteAsync.Full.RJ.nd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RJ.nd

/-- info: 'SvelteAsync.Full.RJ.evs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RJ.evs

/-- info: 'SvelteAsync.Full.RJ.live' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RJ.live

/-- info: 'SvelteAsync.Full.RB.id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RB.id

/-- info: 'SvelteAsync.Full.RB.nseq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RB.nseq

/-- info: 'SvelteAsync.Full.RB.runs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RB.runs

/-- info: 'SvelteAsync.Full.RB.nd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RB.nd

/-- info: 'SvelteAsync.Full.RB.evs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RB.evs

/-- info: 'SvelteAsync.Full.RB.live' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RB.live

/-- info: 'SvelteAsync.Full.RH.seq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RH.seq

/-- info: 'SvelteAsync.Full.RH.runs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RH.runs

/-- info: 'SvelteAsync.Full.RH.nd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RH.nd

/-- info: 'SvelteAsync.Full.RH.evs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RH.evs

/-- info: 'SvelteAsync.Full.RH.live' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.RH.live

/-- info: 'SvelteAsync.Full.relJ_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.relJ_mono

/-- info: 'SvelteAsync.Full.revalBS_mono_fold' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalBS_mono_fold

/-- info: 'SvelteAsync.Full.revalHS_mono_fold' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalHS_mono_fold

/-- info: 'SvelteAsync.Full.revalBS_all_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalBS_all_mono

/-- info: 'SvelteAsync.Full.sigAll_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.sigAll_mono

/-- info: 'SvelteAsync.Full.advanceS_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.advanceS_mono

/-- info: 'SvelteAsync.Full.stabS_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.stabS_mono

/-- info: 'SvelteAsync.Full.ext_signal_sticky' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_signal_sticky

/-- info: 'SvelteAsync.Full.ext_signal_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_signal_current

/-- info: 'SvelteAsync.Full.run_signals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.run_signals

/-- info: 'SvelteAsync.Full.run_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.run_none

/-- info: 'SvelteAsync.Full.ext_get_abort_signal_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_get_abort_signal_outside

/-- info: 'SvelteAsync.Full.ext_get_abort_signal_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_get_abort_signal_own

/-- info: 'SvelteAsync.Full.ext_get_abort_signal_after_await' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_get_abort_signal_after_await

/-- info: 'SvelteAsync.Full.ext_get_abort_signal_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_get_abort_signal_nested

/-- info: 'SvelteAsync.Full.ext_get_abort_signal_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_get_abort_signal_error

/-- info: 'SvelteAsync.Full.ext_error_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_error_waits

/-- info: 'SvelteAsync.Full.ext_error_obsolete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_error_obsolete

/-- info: 'SvelteAsync.Full.ext_error_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_error_aborted

/-- info: 'SvelteAsync.Full.ext_error_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_error_real

/-- info: 'SvelteAsync.Full.mem_failNow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mem_failNow

/-- info: 'SvelteAsync.Full.fstep_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.fstep_mem

/-- info: 'SvelteAsync.Full.freach_reach' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.freach_reach

/-- info: 'SvelteAsync.Full.freach_now' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.freach_now

/-- info: 'SvelteAsync.Full.ext_fail_commit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_fail_commit

/-- info: 'SvelteAsync.Full.ext_fail_sticky' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_fail_sticky

/-- info: 'SvelteAsync.Full.ext_fail_at_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_fail_at_commit

/-- info: 'SvelteAsync.Full.ext_fail_obsolete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_fail_obsolete

/-- info: 'SvelteAsync.Full.init_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.init_root

/-- info: 'SvelteAsync.Full.hydrate_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.hydrate_root

/-- info: 'SvelteAsync.Full.ancIn' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.ancIn

/-- info: 'SvelteAsync.Full.curU_in' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.curU_in

/-- info: 'SvelteAsync.Full.frames_tail_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.frames_tail_in

/-- info: 'SvelteAsync.Full.renderT_congr_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.renderT_congr_R

/-- info: 'SvelteAsync.Full.rev_root' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.rev_root

/-- info: 'SvelteAsync.Full.ext_hydrate_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_hydrate_values

/-- info: 'SvelteAsync.Full.ext_hydrate_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_hydrate_dom

/-- info: 'SvelteAsync.Full.ext_hydrate_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_hydrate_server

/-- info: 'SvelteAsync.Full.ext_hydrate_changes_at_reveal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_hydrate_changes_at_reveal

/-- info: 'SvelteAsync.ext_eager_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.ext_eager_latest

/-- info: 'SvelteAsync.hist_revalAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.hist_revalAll

/-- info: 'SvelteAsync.hist_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.hist_advance

/-- info: 'SvelteAsync.hist_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.hist_stab

/-- info: 'SvelteAsync.hist_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.hist_step

/-- info: 'SvelteAsync.ext_eager_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.ext_eager_update

/-- info: 'SvelteAsync.ext_eager_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.ext_eager_fork
