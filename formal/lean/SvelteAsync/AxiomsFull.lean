/-
  Annex D.9 (SvelteAsync), the extended model: axiom audit. Each `#guard_msgs` fails the build if a
  theorem of the extended model depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the files `Full*.lean`
  is listed here: 152 stated theorems and the 66 fields of structures of propositions (sec-annex-d-lean-checking, sec-annex-d-async-full-theorems).
-/
import SvelteAsync.FullExamples
import SvelteAsync.FullSSR
import SvelteAsync.FullTheorems

/-- info: 'SvelteAsync.Full.KProg.run_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_deps

/-- info: 'SvelteAsync.Full.KProg.run_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_cons

/-- info: 'SvelteAsync.Full.KProg.reads_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.reads_mono

/-- info: 'SvelteAsync.Full.KProg.run_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_reads

/-- info: 'SvelteAsync.Full.KProg.run_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_none

/-- info: 'SvelteAsync.Full.KProg.waitsOn_of_run_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.waitsOn_of_run_none

/-- info: 'SvelteAsync.Full.KProg.run_none_of_waitsOn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_none_of_waitsOn

/-- info: 'SvelteAsync.Full.KProg.run_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_congr

/-- info: 'SvelteAsync.Full.KProg.run_total' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_total

/-- info: 'SvelteAsync.Full.KProg.run_of_agree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_of_agree

/-- info: 'SvelteAsync.Full.KProg.run_total_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.run_total_eq

/-- info: 'SvelteAsync.Full.cons_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cons_iff

/-- info: 'SvelteAsync.Full.cons_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cons_congr

/-- info: 'SvelteAsync.Full.cons_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cons_run

/-- info: 'SvelteAsync.Full.ownRun_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_mem

/-- info: 'SvelteAsync.Full.ownRun_eq_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_eq_none

/-- info: 'SvelteAsync.Full.ownRun_filter_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_filter_ne

/-- info: 'SvelteAsync.Full.ownRun_filter_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_filter_self

/-- info: 'SvelteAsync.Full.ownRun_append_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_append_none

/-- info: 'SvelteAsync.Full.ownRun_append_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_append_some

/-- info: 'SvelteAsync.Full.ownRun_append_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_append_ne

/-- info: 'SvelteAsync.Full.ownRun_append_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_append_self

/-- info: 'SvelteAsync.Full.ownRun_of_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ownRun_of_nodup

/-- info: 'SvelteAsync.Full.nodup_filter_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.nodup_filter_map

/-- info: 'SvelteAsync.Full.nodup_filter_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.nodup_filter_append

/-- info: 'SvelteAsync.Full.nodup_append_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.nodup_append_none

/-- info: 'SvelteAsync.Full.App.WF.lt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.App.WF.lt

/-- info: 'SvelteAsync.Full.RunWF.deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.RunWF.deps

/-- info: 'SvelteAsync.Full.ShownWF.deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ShownWF.deps

/-- info: 'SvelteAsync.Full.okRun_mkRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okRun_mkRun

/-- info: 'SvelteAsync.Full.mkRun_rid' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.mkRun_rid

/-- info: 'SvelteAsync.Full.mkRun_out' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.mkRun_out

/-- info: 'SvelteAsync.Full.mkRun_wf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.mkRun_wf

/-- info: 'SvelteAsync.Full.okHeld_mkHeld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okHeld_mkHeld

/-- info: 'SvelteAsync.Full.mkHeld_rid' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.mkHeld_rid

/-- info: 'SvelteAsync.Full.mkHeld_out' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.mkHeld_out

/-- info: 'SvelteAsync.Full.mkHeld_wf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.mkHeld_wf

/-- info: 'SvelteAsync.Full.okRun_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okRun_congr

/-- info: 'SvelteAsync.Full.gateOk_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.gateOk_congr

/-- info: 'SvelteAsync.Full.okHeld_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okHeld_congr

/-- info: 'SvelteAsync.Full.cokJ_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cokJ_iff

/-- info: 'SvelteAsync.Full.bO_agree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.bO_agree

/-- info: 'SvelteAsync.Full.cokJ_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.cokJ_congr

/-- info: 'SvelteAsync.Full.okJ_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okJ_persist

/-- info: 'SvelteAsync.Full.okJ_addRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okJ_addRun

/-- info: 'SvelteAsync.Full.revalJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalJ_spec

/-- info: 'SvelteAsync.Full.revalB_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalB_fold

/-- info: 'SvelteAsync.Full.revalB_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalB_spec

/-- info: 'SvelteAsync.Full.hO_agree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.hO_agree

/-- info: 'SvelteAsync.Full.okH_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okH_persist

/-- info: 'SvelteAsync.Full.revalHJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalHJ_spec

/-- info: 'SvelteAsync.Full.revalH_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalH_fold

/-- info: 'SvelteAsync.Full.revalJ_skel' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.revalJ_skel

/-- info: 'SvelteAsync.Full.revalB_skel' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.revalB_skel

/-- info: 'SvelteAsync.Full.revalAll_bs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalAll_bs

/-- info: 'SvelteAsync.Full.earlier_skel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.earlier_skel

/-- info: 'SvelteAsync.Full.folded_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.folded_map

/-- info: 'SvelteAsync.Full.view_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.view_revalAll

/-- info: 'SvelteAsync.Full.ownView_revalAll' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.ownView_revalAll

/-- info: 'SvelteAsync.Full.bO_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.bO_st

/-- info: 'SvelteAsync.Full.okJ_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okJ_st

/-- info: 'SvelteAsync.Full.hO_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.hO_st

/-- info: 'SvelteAsync.Full.okH_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.okH_st

/-- info: 'SvelteAsync.Full.revalAll_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalAll_valid

/-- info: 'SvelteAsync.Full.revalAll_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalAll_base

/-- info: 'SvelteAsync.Full.anc_in_rev' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.anc_in_rev

/-- info: 'SvelteAsync.Full.anc_reveal' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.anc_reveal

/-- info: 'SvelteAsync.Full.K_commit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.K_commit

/-- info: 'SvelteAsync.Full.RunWF.not_blk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.RunWF.not_blk

/-- info: 'SvelteAsync.Full.commitB_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.commitB_base

/-- info: 'SvelteAsync.Full.mergeInto_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.mergeInto_runs

/-- info: 'SvelteAsync.Full.mergeInto_nd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mergeInto_nd

/-- info: 'SvelteAsync.Full.mem_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mem_mergeSt

/-- info: 'SvelteAsync.Full.mergeSt_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.mergeSt_base

/-- info: 'SvelteAsync.Full.K_reveal' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.K_reveal

/-- info: 'SvelteAsync.Full.K_reveal_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.K_reveal_old

/-- info: 'SvelteAsync.Full.readyB_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.readyB_spec

/-- info: 'SvelteAsync.Full.revealB_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revealB_base

/-- info: 'SvelteAsync.Full.resolveRun_wf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.resolveRun_wf

/-- info: 'SvelteAsync.Full.resolveRun_rid' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.resolveRun_rid

/-- info: 'SvelteAsync.Full.map_resolveRun_expr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.map_resolveRun_expr

/-- info: 'SvelteAsync.Full.pre_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.pre_base

/-- info: 'SvelteAsync.Full.filter_len_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.filter_len_le

/-- info: 'SvelteAsync.Full.filter_len_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.filter_len_lt

/-- info: 'SvelteAsync.Full.measure_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.measure_revalAll

/-- info: 'SvelteAsync.Full.bs_filter_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.bs_filter_lt

/-- info: 'SvelteAsync.Full.measure_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.measure_commitB

/-- info: 'SvelteAsync.Full.measure_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.measure_mergeSt

/-- info: 'SvelteAsync.Full.measure_revealB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.measure_revealB

/-- info: 'SvelteAsync.Full.findConflict_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.findConflict_spec

/-- info: 'SvelteAsync.Full.findConflict_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.findConflict_none

/-- info: 'SvelteAsync.Full.advance_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.advance_none

/-- info: 'SvelteAsync.Full.advance_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.advance_some

/-- info: 'SvelteAsync.Full.noReady_of_measure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.noReady_of_measure_zero

/-- info: 'SvelteAsync.Full.stab_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.stab_inv

/-- info: 'SvelteAsync.Full.settle_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.settle_inv

/-- info: 'SvelteAsync.Full.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.step_inv

/-- info: 'SvelteAsync.Full.empty_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.empty_base

/-- info: 'SvelteAsync.Full.init_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.init_inv

/-- info: 'SvelteAsync.Full.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.reach_inv

/-- info: 'SvelteAsync.Full.Follows.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Follows.refl

/-- info: 'SvelteAsync.Full.Follows.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Follows.trans

/-- info: 'SvelteAsync.Full.follows_quiet' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_quiet

/-- info: 'SvelteAsync.Full.follows_revalAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_revalAll

/-- info: 'SvelteAsync.Full.follows_commitB' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_commitB

/-- info: 'SvelteAsync.Full.follows_mergeSt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_mergeSt

/-- info: 'SvelteAsync.Full.follows_revealB' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_revealB

/-- info: 'SvelteAsync.Full.follows_pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_pre

/-- info: 'SvelteAsync.Full.follows_advance' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_advance

/-- info: 'SvelteAsync.Full.follows_stab' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_stab

/-- info: 'SvelteAsync.Full.follows_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.follows_step

/-- info: 'SvelteAsync.Full.full_no_torn_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_no_torn_reads

/-- info: 'SvelteAsync.Full.full_root_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_root_waits

/-- info: 'SvelteAsync.Full.curU_rev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.curU_rev

/-- info: 'SvelteAsync.Full.frames_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.frames_tail

/-- info: 'SvelteAsync.Full.render_coh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.render_coh

/-- info: 'SvelteAsync.Full.full_dom_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_dom_coherent

/-- info: 'SvelteAsync.Full.full_step_wait' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_step_wait

/-- info: 'SvelteAsync.Full.full_unit_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_unit_waits

/-- info: 'SvelteAsync.Full.full_unit_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_unit_shows

/-- info: 'SvelteAsync.Full.full_only_if_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_only_if_pending

/-- info: 'SvelteAsync.Full.full_blocked_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_blocked_waits

/-- info: 'SvelteAsync.Full.full_pending_or_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_pending_or_committed

/-- info: 'SvelteAsync.Full.full_no_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_no_conflict

/-- info: 'SvelteAsync.Full.full_abort_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_abort_sig

/-- info: 'SvelteAsync.Full.revalB_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalB_id

/-- info: 'SvelteAsync.Full.revalH_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalH_id

/-- info: 'SvelteAsync.Full.revalAll_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.revalAll_id

/-- info: 'SvelteAsync.Full.full_obsolete_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_obsolete_ignored

/-- info: 'SvelteAsync.Full.full_held_blocked_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_held_blocked_waits

/-- info: 'SvelteAsync.Full.sum_map_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.sum_map_eq_zero

/-- info: 'SvelteAsync.Full.pendingIn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.pendingIn_zero

/-- info: 'SvelteAsync.Full.full_effect_pending_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_effect_pending_zero

/-- info: 'SvelteAsync.Full.sval_eq' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.sval_eq

/-- info: 'SvelteAsync.Full.sO_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.sO_agree

/-- info: 'SvelteAsync.Full.sStart_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.sStart_inv

/-- info: 'SvelteAsync.Full.sReach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.sReach_inv

/-- info: 'SvelteAsync.Full.full_ssr_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_ssr_values

/-- info: 'SvelteAsync.Full.full_ssr_script' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_ssr_script

/-- info: 'SvelteAsync.Full.anc_zero' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.anc_zero

/-- info: 'SvelteAsync.Full.full_ssr_concurrent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_ssr_concurrent

/-- info: 'SvelteAsync.Full.full_ssr_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_ssr_progress

/-- info: 'SvelteAsync.Full.full_ssr_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_ssr_order

/-- info: 'SvelteAsync.Full.renderT_congr_revd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.renderT_congr_revd

/-- info: 'SvelteAsync.Full.hinv_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.hinv_revalAll

/-- info: 'SvelteAsync.Full.hinv_revealB' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.hinv_revealB

/-- info: 'SvelteAsync.Full.hinv_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.hinv_stab

/-- info: 'SvelteAsync.Full.nodup_eq_of_expr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.nodup_eq_of_expr

/-- info: 'SvelteAsync.Full.hreach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.hreach_inv

/-- info: 'SvelteAsync.Full.KProg.eval_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.KProg.eval_congr

/-- info: 'SvelteAsync.Full.full_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_hydrate

/-- info: 'SvelteAsync.Full.full_hydrate_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.full_hydrate_resolved

/-! ## Projections of the structures of propositions

  The fields of `App.WF`, of the invariants (`Base`, `Inv`, `SInv`, `HInv`) and of what validation
  establishes (`JPost`, `BPost`, `HJPost`, `HPost`) are theorems that Lean generates; they are listed
  too, so that every theorem of the extended model is audited. -/

/-- info: 'SvelteAsync.Full.App.WF.gate' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.App.WF.gate

/-- info: 'SvelteAsync.Full.App.WF.pb_unit' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.App.WF.pb_unit

/-- info: 'SvelteAsync.Full.App.WF.reads' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.App.WF.reads

/-- info: 'SvelteAsync.Full.App.WF.root' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.App.WF.root

/-- info: 'SvelteAsync.Full.App.WF.rpar_lt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.App.WF.rpar_lt

/-- info: 'SvelteAsync.Full.App.WF.rpar_unit' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.App.WF.rpar_unit

/-- info: 'SvelteAsync.Full.App.WF.tmpl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.App.WF.tmpl

/-- info: 'SvelteAsync.Full.Base.abortSig' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.abortSig

/-- info: 'SvelteAsync.Full.Base.act' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.act

/-- info: 'SvelteAsync.Full.Base.clock' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.clock

/-- info: 'SvelteAsync.Full.Base.coh' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.coh

/-- info: 'SvelteAsync.Full.Base.fresh' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.fresh

/-- info: 'SvelteAsync.Full.Base.hact' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.hact

/-- info: 'SvelteAsync.Full.Base.hnd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.hnd

/-- info: 'SvelteAsync.Full.Base.hruns' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.hruns

/-- info: 'SvelteAsync.Full.Base.ids' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.ids

/-- info: 'SvelteAsync.Full.Base.nd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.nd

/-- info: 'SvelteAsync.Full.Base.revNd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.revNd

/-- info: 'SvelteAsync.Full.Base.revTop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.revTop

/-- info: 'SvelteAsync.Full.Base.revU' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.revU

/-- info: 'SvelteAsync.Full.Base.runs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.runs

/-- info: 'SvelteAsync.Full.Base.shownWF' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Base.shownWF

/-- info: 'SvelteAsync.Full.BPost.evs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.evs

/-- info: 'SvelteAsync.Full.BPost.id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.id

/-- info: 'SvelteAsync.Full.BPost.ids' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.ids

/-- info: 'SvelteAsync.Full.BPost.nd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.nd

/-- info: 'SvelteAsync.Full.BPost.nseq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.nseq

/-- info: 'SvelteAsync.Full.BPost.ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.ok

/-- info: 'SvelteAsync.Full.BPost.runs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.runs

/-- info: 'SvelteAsync.Full.BPost.wf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.wf

/-- info: 'SvelteAsync.Full.BPost.ws' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.BPost.ws

/-- info: 'SvelteAsync.Full.HInv.bs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HInv.bs

/-- info: 'SvelteAsync.Full.HInv.done' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HInv.done

/-- info: 'SvelteAsync.Full.HInv.held' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HInv.held

/-- info: 'SvelteAsync.Full.HInv.hnd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HInv.hnd

/-- info: 'SvelteAsync.Full.HInv.shown' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HInv.shown

/-- info: 'SvelteAsync.Full.HJPost.evs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HJPost.evs

/-- info: 'SvelteAsync.Full.HJPost.nd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HJPost.nd

/-- info: 'SvelteAsync.Full.HJPost.nseq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HJPost.nseq

/-- info: 'SvelteAsync.Full.HJPost.ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HJPost.ok

/-- info: 'SvelteAsync.Full.HJPost.other' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HJPost.other

/-- info: 'SvelteAsync.Full.HJPost.runs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HJPost.runs

/-- info: 'SvelteAsync.Full.HJPost.wf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HJPost.wf

/-- info: 'SvelteAsync.Full.HPost.evs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HPost.evs

/-- info: 'SvelteAsync.Full.HPost.nd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HPost.nd

/-- info: 'SvelteAsync.Full.HPost.nseq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HPost.nseq

/-- info: 'SvelteAsync.Full.HPost.ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HPost.ok

/-- info: 'SvelteAsync.Full.HPost.runs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HPost.runs

/-- info: 'SvelteAsync.Full.HPost.wf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.HPost.wf

/-- info: 'SvelteAsync.Full.Inv.base' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Inv.base

/-- info: 'SvelteAsync.Full.Inv.noReady' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Inv.noReady

/-- info: 'SvelteAsync.Full.Inv.valid' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Inv.valid

/-- info: 'SvelteAsync.Full.Inv.validH' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Inv.validH

/-- info: 'SvelteAsync.Full.JPost.evs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.evs

/-- info: 'SvelteAsync.Full.JPost.id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.id

/-- info: 'SvelteAsync.Full.JPost.ids' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.ids

/-- info: 'SvelteAsync.Full.JPost.nd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.nd

/-- info: 'SvelteAsync.Full.JPost.nseq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.nseq

/-- info: 'SvelteAsync.Full.JPost.ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.ok

/-- info: 'SvelteAsync.Full.JPost.other' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.other

/-- info: 'SvelteAsync.Full.JPost.runs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.runs

/-- info: 'SvelteAsync.Full.JPost.wf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.wf

/-- info: 'SvelteAsync.Full.JPost.ws' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.JPost.ws

/-- info: 'SvelteAsync.Full.SInv.req' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.SInv.req

/-- info: 'SvelteAsync.Full.SInv.start' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.SInv.start

/-- info: 'SvelteAsync.Full.SInv.val' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.SInv.val
