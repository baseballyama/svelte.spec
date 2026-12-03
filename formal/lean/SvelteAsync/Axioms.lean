/-
  Annex D.9 (SvelteAsync): axiom audit. Each `#guard_msgs` fails the build if a theorem of the
  library depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of the library is listed here
  (sec-annex-d-lean-checking, sec-annex-d-async-theorems).
-/
import SvelteAsync.Fork

/-- info: 'SvelteAsync.cons_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.cons_iff

/-- info: 'SvelteAsync.cons_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.cons_mk

/-- info: 'SvelteAsync.eval_of_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.eval_of_cons

/-- info: 'SvelteAsync.latest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.latest_spec

/-- info: 'SvelteAsync.latest_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.latest_none

/-- info: 'SvelteAsync.find?_filter_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.find?_filter_of

/-- info: 'SvelteAsync.ownRun_filter_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.ownRun_filter_self

/-- info: 'SvelteAsync.ownRun_filter_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.ownRun_filter_ne

/-- info: 'SvelteAsync.ownRun_append_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.ownRun_append_ne

/-- info: 'SvelteAsync.ownRun_append_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.ownRun_append_none

/-- info: 'SvelteAsync.ownRun_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.ownRun_mem

/-- info: 'SvelteAsync.ownRun_eq_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.ownRun_eq_none

/-- info: 'SvelteAsync.mkRun_wf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.mkRun_wf

/-- info: 'SvelteAsync.okJ_congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.okJ_congr

/-- info: 'SvelteAsync.addRun_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.addRun_spec

/-- info: 'SvelteAsync.startJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.startJ_spec

/-- info: 'SvelteAsync.revalJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalJ_spec

/-- info: 'SvelteAsync.revalB_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalB_fold

/-- info: 'SvelteAsync.revalB_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalB_spec

/-- info: 'SvelteAsync.mem_realWs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.mem_realWs

/-- info: 'SvelteAsync.nodup_id_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.nodup_id_eq

/-- info: 'SvelteAsync.earlierInter_skel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.earlierInter_skel

/-- info: 'SvelteAsync.folded_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.folded_map

/-- info: 'SvelteAsync.revalB_skel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalB_skel

/-- info: 'SvelteAsync.revalAll_bs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalAll_bs

/-- info: 'SvelteAsync.view_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.view_revalAll

/-- info: 'SvelteAsync.ownView_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.ownView_revalAll

/-- info: 'SvelteAsync.revalAll_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalAll_valid

/-- info: 'SvelteAsync.revalAll_realWs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalAll_realWs

/-- info: 'SvelteAsync.revalAll_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalAll_base

/-- info: 'SvelteAsync.nodup_filter_ids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.nodup_filter_ids

/-- info: 'SvelteAsync.sigma_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.sigma_commitB

/-- info: 'SvelteAsync.ownView_of_folded' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.ownView_of_folded

/-- info: 'SvelteAsync.commitB_shown_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.commitB_shown_some

/-- info: 'SvelteAsync.commitB_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.commitB_base

/-- info: 'SvelteAsync.mergeSt_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.mergeSt_base

/-- info: 'SvelteAsync.realCount_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.realCount_lt

/-- info: 'SvelteAsync.realCount_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.realCount_revalAll

/-- info: 'SvelteAsync.realCount_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.realCount_commitB

/-- info: 'SvelteAsync.realCount_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.realCount_mergeSt

/-- info: 'SvelteAsync.ready_fork' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.ready_fork

/-- info: 'SvelteAsync.advance_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.advance_inv

/-- info: 'SvelteAsync.stab_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.stab_inv

/-- info: 'SvelteAsync.settle_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.settle_inv

/-- info: 'SvelteAsync.addBatch_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.addBatch_base

/-- info: 'SvelteAsync.findFork_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.findFork_spec

/-- info: 'SvelteAsync.pre_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.pre_base

/-- info: 'SvelteAsync.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.step_inv

/-- info: 'SvelteAsync.empty_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.empty_base

/-- info: 'SvelteAsync.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.reach_inv

/-- info: 'SvelteAsync.no_torn_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.no_torn_reads

/-- info: 'SvelteAsync.root_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.root_waits

/-- info: 'SvelteAsync.pending_or_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.pending_or_committed

/-- info: 'SvelteAsync.no_lost_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.no_lost_updates

/-- info: 'SvelteAsync.revalJ_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.revalJ_id

/-- info: 'SvelteAsync.revalB_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalB_id

/-- info: 'SvelteAsync.revalAll_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalAll_id

/-- info: 'SvelteAsync.stab_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.stab_id

/-- info: 'SvelteAsync.obsolete_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.obsolete_ignored

/-- info: 'SvelteAsync.quiet_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.quiet_comp

/-- info: 'SvelteAsync.quiet_of' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.quiet_of

/-- info: 'SvelteAsync.quiet_revalAll' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.quiet_revalAll

/-- info: 'SvelteAsync.quiet_commitB' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.quiet_commitB

/-- info: 'SvelteAsync.quiet_mergeSt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.quiet_mergeSt

/-- info: 'SvelteAsync.quiet_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.quiet_advance

/-- info: 'SvelteAsync.quiet_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.quiet_stab

/-- info: 'SvelteAsync.quiet_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.quiet_pre

/-- info: 'SvelteAsync.quiet_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.quiet_step

/-- info: 'SvelteAsync.step_wait' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.step_wait

/-- info: 'SvelteAsync.batch_atomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.batch_atomic

/-- info: 'SvelteAsync.fl_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.fl_map

/-- info: 'SvelteAsync.filter_fl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.filter_fl

/-- info: 'SvelteAsync.fl_filter_comm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.fl_filter_comm

/-- info: 'SvelteAsync.find?_fl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.find?_fl

/-- info: 'SvelteAsync.mem_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.mem_fl

/-- info: 'SvelteAsync.Rel.ne' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Rel.ne

/-- info: 'SvelteAsync.Rel.folded_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Rel.folded_eq

/-- info: 'SvelteAsync.Rel.view_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Rel.view_eq

/-- info: 'SvelteAsync.Rel.ownView_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Rel.ownView_eq

/-- info: 'SvelteAsync.Rel.revalB_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Rel.revalB_eq

/-- info: 'SvelteAsync.Rel.realCount_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Rel.realCount_eq

/-- info: 'SvelteAsync.revalB_id_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalB_id_eq

/-- info: 'SvelteAsync.revalB_fork_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.revalB_fork_eq

/-- info: 'SvelteAsync.rel_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_revalAll

/-- info: 'SvelteAsync.rel_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_commitB

/-- info: 'SvelteAsync.rel_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_mergeSt

/-- info: 'SvelteAsync.Rel.nearest_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Rel.nearest_eq

/-- info: 'SvelteAsync.rel_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_advance

/-- info: 'SvelteAsync.rel_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_stab

/-- info: 'SvelteAsync.rel_settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_settle

/-- info: 'SvelteAsync.rel_addBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_addBatch

/-- info: 'SvelteAsync.rel_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_pre

/-- info: 'SvelteAsync.rel_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_step

/-- info: 'SvelteAsync.rel_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_exec

/-- info: 'SvelteAsync.reach_exec' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.reach_exec

/-- info: 'SvelteAsync.settle_revalAll_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.settle_revalAll_id

/-- info: 'SvelteAsync.rel_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.rel_fork

/-- info: 'SvelteAsync.noId_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.noId_revalAll

/-- info: 'SvelteAsync.noId_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.noId_advance

/-- info: 'SvelteAsync.noId_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.noId_stab

/-- info: 'SvelteAsync.exec_append_single' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.exec_append_single

/-- info: 'SvelteAsync.fork_speculative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.fork_speculative

/-- info: 'SvelteAsync.fork_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.fork_discard

/-- info: 'SvelteAsync.discard_aborts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.discard_aborts

/-- info: 'SvelteAsync.pendingCount_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.pendingCount_eq_zero

/-- info: 'SvelteAsync.effect_pending_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.effect_pending_zero
