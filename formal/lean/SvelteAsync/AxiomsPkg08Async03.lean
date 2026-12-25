/-
  Annex D.9 (SvelteAsync), work package 08-async-03 (async.batch.view, async.batch.wait,
  async.batch.commit, async.batch.independent, async.batch.rebase, async.batch.merge,
  async.batch.overlap, async.batch.supersede): axiom audit. Each `#guard_msgs` fails the build if a
  theorem of the files `Pkg08Async03*.lean` depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is
  listed here: 223 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg08Async03Examples

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_loop

/-- info: 'SvelteAsync.Full.Pkg08Async03.freach_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.freach_loop

/-- info: 'SvelteAsync.Full.Pkg08Async03.fexec_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fexec_reach

/-- info: 'SvelteAsync.Full.Pkg08Async03.fadvance_st' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fadvance_st

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_st' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_st

/-- info: 'SvelteAsync.Full.Pkg08Async03.cmtd_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.cmtd_log

/-- info: 'SvelteAsync.Full.Pkg08Async03.ci_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ci_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.mem_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.mem_commitB

/-- info: 'SvelteAsync.Full.Pkg08Async03.ci_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ci_commitB

/-- info: 'SvelteAsync.Full.Pkg08Async03.ci_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ci_mergeSt

/-- info: 'SvelteAsync.Full.Pkg08Async03.ci_revealB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ci_revealB

/-- info: 'SvelteAsync.Full.Pkg08Async03.ci_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ci_pre

/-- info: 'SvelteAsync.Full.Pkg08Async03.ci_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ci_empty

/-- info: 'SvelteAsync.Full.Pkg08Async03.nearest_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.nearest_none_iff

/-- info: 'SvelteAsync.Full.Pkg08Async03.folded_of_nearest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.folded_of_nearest

/-- info: 'SvelteAsync.Full.Pkg08Async03.nearest_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.nearest_some

/-- info: 'SvelteAsync.Full.Pkg08Async03.op_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.op_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.inv6_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.inv6_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.advance_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.advance_op

/-- info: 'SvelteAsync.Full.Pkg08Async03.commitOrMerge_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commitOrMerge_op

/-- info: 'SvelteAsync.Full.Pkg08Async03.Sub.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Sub.trans

/-- info: 'SvelteAsync.Full.Pkg08Async03.sub_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.sub_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.sub_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.sub_op

/-- info: 'SvelteAsync.Full.Pkg08Async03.fk_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fk_sub

/-- info: 'SvelteAsync.Full.Pkg08Async03.fk_revalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fk_revalB

/-- info: 'SvelteAsync.Full.Pkg08Async03.fkValid_revalB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fkValid_revalB

/-- info: 'SvelteAsync.Full.Pkg08Async03.PK_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.PK_total

/-- info: 'SvelteAsync.Full.Pkg08Async03.eff_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.eff_run

/-- info: 'SvelteAsync.Full.Pkg08Async03.effs_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.effs_fold

/-- info: 'SvelteAsync.Full.Pkg08Async03.effs_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.effs_post

/-- info: 'SvelteAsync.Full.Pkg08Async03.follow_forks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.follow_forks

/-- info: 'SvelteAsync.Full.Pkg08Async03.follow_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.follow_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.op_rev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.op_rev

/-- info: 'SvelteAsync.Full.Pkg08Async03.op_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.op_follow

/-- info: 'SvelteAsync.Full.Pkg08Async03.fadvance_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fadvance_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.mem_insertB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.mem_insertB

/-- info: 'SvelteAsync.Full.Pkg08Async03.insertB_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.insertB_self

/-- info: 'SvelteAsync.Full.Pkg08Async03.insertB_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.insertB_old

/-- info: 'SvelteAsync.Full.Pkg08Async03.insertB_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.insertB_sorted

/-- info: 'SvelteAsync.Full.Pkg08Async03.insert_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.insert_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.inv6_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.inv6_pre

/-- info: 'SvelteAsync.Full.Pkg08Async03.inv6_clock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.inv6_clock

/-- info: 'SvelteAsync.Full.Pkg08Async03.findFork_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.findFork_spec

/-- info: 'SvelteAsync.Full.Pkg08Async03.fk_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fk_mono

/-- info: 'SvelteAsync.Full.Pkg08Async03.pre_resolve_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.pre_resolve_ids

/-- info: 'SvelteAsync.Full.Pkg08Async03.cmtd_pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.cmtd_pre

/-- info: 'SvelteAsync.Full.Pkg08Async03.pre_clock_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.pre_clock_rev

/-- info: 'SvelteAsync.Full.Pkg08Async03.fpre_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fpre_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstart_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstart_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.forkReady_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.forkReady_spec

/-- info: 'SvelteAsync.Full.Pkg08Async03.ffirst_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ffirst_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.finit0_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.finit0_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.freach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.freach_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.floop_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.floop_inv

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_noReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_noReady

/-- info: 'SvelteAsync.Full.Pkg08Async03.freach_noReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.freach_noReady

/-- info: 'SvelteAsync.Full.Pkg08Async03.Waits.not_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Waits.not_ready

/-- info: 'SvelteAsync.Full.Pkg08Async03.not_ready_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.not_ready_iff

/-- info: 'SvelteAsync.Full.Pkg08Async03.blocked_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.blocked_on

/-- info: 'SvelteAsync.Full.Pkg08Async03.waits_of_not_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.waits_of_not_ready

/-- info: 'SvelteAsync.Full.Pkg08Async03.waits_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.waits_fold

/-- info: 'SvelteAsync.Full.Pkg08Async03.waits_revalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.waits_revalB

/-- info: 'SvelteAsync.Full.Pkg08Async03.others_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.others_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.allWait_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.allWait_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.allWait_of_others' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.allWait_of_others

/-- info: 'SvelteAsync.Full.Pkg08Async03.allWait_of_noReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.allWait_of_noReady

/-- info: 'SvelteAsync.Full.Pkg08Async03.others_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.others_mergeSt

/-- info: 'SvelteAsync.Full.Pkg08Async03.allWait_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.allWait_mergeSt

/-- info: 'SvelteAsync.Full.Pkg08Async03.allWait_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.allWait_commitB

/-- info: 'SvelteAsync.Full.Pkg08Async03.commitsOf_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commitsOf_append

/-- info: 'SvelteAsync.Full.Pkg08Async03.commitsOf_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commitsOf_none

/-- info: 'SvelteAsync.Full.Pkg08Async03.mem_commitsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.mem_commitsOf

/-- info: 'SvelteAsync.Full.Pkg08Async03.commits_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commits_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.commits_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commits_mergeSt

/-- info: 'SvelteAsync.Full.Pkg08Async03.commits_commitB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commits_commitB

/-- info: 'SvelteAsync.Full.Pkg08Async03.commits_revealB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commits_revealB

/-- info: 'SvelteAsync.Full.Pkg08Async03.Quiet.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Quiet.trans

/-- info: 'SvelteAsync.Full.Pkg08Async03.quiet_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.quiet_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.quiet_revealB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.quiet_revealB

/-- info: 'SvelteAsync.Full.Pkg08Async03.quiet_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.quiet_mergeSt

/-- info: 'SvelteAsync.Full.Pkg08Async03.advance_allWait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.advance_allWait

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_allWait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_allWait

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_tr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_tr

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_step

/-- info: 'SvelteAsync.Full.Pkg08Async03.earlier_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.earlier_iff

/-- info: 'SvelteAsync.Full.Pkg08Async03.lastWrite_srcVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.lastWrite_srcVal

/-- info: 'SvelteAsync.Full.Pkg08Async03.mem_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.mem_view

/-- info: 'SvelteAsync.Full.Pkg08Async03.live_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.live_spec

/-- info: 'SvelteAsync.Full.Pkg08Async03.batch_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.batch_view

/-- info: 'SvelteAsync.Full.Pkg08Async03.live_ids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.live_ids

/-- info: 'SvelteAsync.Full.Pkg08Async03.live_disj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.live_disj

/-- info: 'SvelteAsync.Full.Pkg08Async03.done_not_live' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.done_not_live

/-- info: 'SvelteAsync.Full.Pkg08Async03.view_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.view_excludes

/-- info: 'SvelteAsync.Full.Pkg08Async03.commitOrMerge_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commitOrMerge_cases

/-- info: 'SvelteAsync.Full.Pkg08Async03.opStep_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.opStep_cases

/-- info: 'SvelteAsync.Full.Pkg08Async03.batch_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.batch_wait

/-- info: 'SvelteAsync.Full.Pkg08Async03.wait_until_commit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.wait_until_commit

/-- info: 'SvelteAsync.Full.Pkg08Async03.after_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.after_commit

/-- info: 'SvelteAsync.Full.Pkg08Async03.commitStep_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commitStep_loop

/-- info: 'SvelteAsync.Full.Pkg08Async03.batch_rebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.batch_rebase

/-- info: 'SvelteAsync.Full.Pkg08Async03.commit_in_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commit_in_view

/-- info: 'SvelteAsync.Full.Pkg08Async03.never_torn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.never_torn

/-- info: 'SvelteAsync.Full.Pkg08Async03.revalB_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.revalB_same

/-- info: 'SvelteAsync.Full.Pkg08Async03.same_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.same_after

/-- info: 'SvelteAsync.Full.Pkg08Async03.findConflict_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.findConflict_eq_none

/-- info: 'SvelteAsync.Full.Pkg08Async03.LessStarted.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.LessStarted.refl

/-- info: 'SvelteAsync.Full.Pkg08Async03.conflict_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.conflict_mono

/-- info: 'SvelteAsync.Full.Pkg08Async03.effs_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.effs_id

/-- info: 'SvelteAsync.Full.Pkg08Async03.quiet_PK' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.quiet_PK

/-- info: 'SvelteAsync.Full.Pkg08Async03.follow_effKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.follow_effKeys

/-- info: 'SvelteAsync.Full.Pkg08Async03.fpre_eff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fpre_eff

/-- info: 'SvelteAsync.Full.Pkg08Async03.fpre_effKeys' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fpre_effKeys

/-- info: 'SvelteAsync.Full.Pkg08Async03.ffirst_effKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ffirst_effKeys

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_effKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_effKeys

/-- info: 'SvelteAsync.Full.Pkg08Async03.freach_effKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.freach_effKeys

/-- info: 'SvelteAsync.Full.Pkg08Async03.follow_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.follow_quiet

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_quiet_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_quiet_eff

/-- info: 'SvelteAsync.Full.Pkg08Async03.res_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.res_same

/-- info: 'SvelteAsync.Full.Pkg08Async03.startedIn_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.startedIn_map

/-- info: 'SvelteAsync.Full.Pkg08Async03.ownRun_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.ownRun_map

/-- info: 'SvelteAsync.Full.Pkg08Async03.res_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.res_valid

/-- info: 'SvelteAsync.Full.Pkg08Async03.start_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.start_same

/-- info: 'SvelteAsync.Full.Pkg08Async03.start_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.start_resolve

/-- info: 'SvelteAsync.Full.Pkg08Async03.start_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.start_update

/-- info: 'SvelteAsync.Full.Pkg08Async03.start_commitFork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.start_commitFork

/-- info: 'SvelteAsync.Full.Pkg08Async03.started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.started

/-- info: 'SvelteAsync.Full.Pkg08Async03.first_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.first_op

/-- info: 'SvelteAsync.Full.Pkg08Async03.no_ready_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.no_ready_quiet

/-- info: 'SvelteAsync.Full.Pkg08Async03.last_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.last_ready

/-- info: 'SvelteAsync.Full.Pkg08Async03.effOk_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.effOk_quiet

/-- info: 'SvelteAsync.Full.Pkg08Async03.eval_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.eval_quiet

/-- info: 'SvelteAsync.Full.Pkg08Async03.commit_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commit_now

/-- info: 'SvelteAsync.Full.Pkg08Async03.Keep.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Keep.refl

/-- info: 'SvelteAsync.Full.Pkg08Async03.Keep.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Keep.trans

/-- info: 'SvelteAsync.Full.Pkg08Async03.keep_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.keep_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.mem_merged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.mem_merged

/-- info: 'SvelteAsync.Full.Pkg08Async03.mem_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.mem_kept

/-- info: 'SvelteAsync.Full.Pkg08Async03.keep_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.keep_op

/-- info: 'SvelteAsync.Full.Pkg08Async03.keep_fstab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.keep_fstab

/-- info: 'SvelteAsync.Full.Pkg08Async03.keep_fpre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.keep_fpre

/-- info: 'SvelteAsync.Full.Pkg08Async03.keep_fstart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.keep_fstart

/-- info: 'SvelteAsync.Full.Pkg08Async03.keep_fstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.keep_fstep

/-- info: 'SvelteAsync.Full.Pkg08Async03.keep_fexec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.keep_fexec

/-- info: 'SvelteAsync.Full.Pkg08Async03.merged_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.merged_together

/-- info: 'SvelteAsync.Full.Pkg08Async03.nearest_latest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.nearest_latest

/-- info: 'SvelteAsync.Full.Pkg08Async03.nearest_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.nearest_exists

/-- info: 'SvelteAsync.Full.Pkg08Async03.merge_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.merge_now

/-- info: 'SvelteAsync.Full.Pkg08Async03.commit_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.commit_order

/-- info: 'SvelteAsync.Full.Pkg08Async03.start_resolve_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.start_resolve_back

/-- info: 'SvelteAsync.Full.Pkg08Async03.last_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.last_run

/-- info: 'SvelteAsync.Full.Pkg08Async03.open_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.open_waits

/-- info: 'SvelteAsync.Full.Pkg08Async03.unreplaced_of_noSig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.unreplaced_of_noSig

/-- info: 'SvelteAsync.Full.Pkg08Async03.visit_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.visit_step

/-- info: 'SvelteAsync.Full.Pkg08Async03.same_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.same_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.same_fpre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.same_fpre

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_same

/-- info: 'SvelteAsync.Full.Pkg08Async03.carried_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.carried_merge

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_com' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_com

/-- info: 'SvelteAsync.Full.Pkg08Async03.advance_noConflict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.advance_noConflict

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_fstab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_fstab

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_fstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_fstep

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_fexec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_fexec

/-- info: 'SvelteAsync.Full.Pkg08Async03.merge_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.merge_order

/-- info: 'SvelteAsync.Full.Pkg08Async03.outline_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.outline_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.outline_pre_resolve' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.outline_pre_resolve

/-- info: 'SvelteAsync.Full.Pkg08Async03.outline_fstab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.outline_fstab

/-- info: 'SvelteAsync.Full.Pkg08Async03.first_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.first_adv

/-- info: 'SvelteAsync.Full.Pkg08Async03.turn_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.turn_step

/-- info: 'SvelteAsync.Full.Pkg08Async03.turns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.turns

/-- info: 'SvelteAsync.Full.Pkg08Async03.overlap_in_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.overlap_in_turn

/-- info: 'SvelteAsync.Full.Pkg08Async03.dead_revalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.dead_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async03.dead_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.dead_op

/-- info: 'SvelteAsync.Full.Pkg08Async03.noFork_follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.noFork_follow

/-- info: 'SvelteAsync.Full.Pkg08Async03.dead_fstab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.dead_fstab

/-- info: 'SvelteAsync.Full.Pkg08Async03.dead_fpre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.dead_fpre

/-- info: 'SvelteAsync.Full.Pkg08Async03.dead_fstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.dead_fstep

/-- info: 'SvelteAsync.Full.Pkg08Async03.dead_fexec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.dead_fexec

/-- info: 'SvelteAsync.Full.Pkg08Async03.dead_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.dead_ignored

/-- info: 'SvelteAsync.Full.Pkg08Async03.dead_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.dead_merge

/-- info: 'SvelteAsync.Full.Pkg08Async03.supersede_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.supersede_op

/-- info: 'SvelteAsync.Full.Pkg08Async03.supersede' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.supersede

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.comp_wf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.comp_wf

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.mounted_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.mounted_reach

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.two_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.two_reach

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.same_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.same_reach

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.comp_noSig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.comp_noSig

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.independent_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.independent_example

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.supersede_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.supersede_example

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.order_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.order_example

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.overlap_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.overlap_example

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.before2_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.before2_reach

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.rebase_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.rebase_example

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.compS_wf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.compS_wf

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.jump_past' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.jump_past

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.past_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.past_example

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.wait_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.wait_example

/-- info: 'SvelteAsync.Full.Pkg08Async03.Examples.view_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Examples.view_example

/-- info: 'SvelteAsync.Full.Pkg08Async03.view_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.view_evaluated

/-- info: 'SvelteAsync.Full.Pkg08Async03.Still.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Still.refl

/-- info: 'SvelteAsync.Full.Pkg08Async03.Still.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.Still.trans

/-- info: 'SvelteAsync.Full.Pkg08Async03.StillOr.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.StillOr.trans

/-- info: 'SvelteAsync.Full.Pkg08Async03.floop_effKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.floop_effKeys

/-- info: 'SvelteAsync.Full.Pkg08Async03.still_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.still_follow

/-- info: 'SvelteAsync.Full.Pkg08Async03.opStep_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.opStep_still

/-- info: 'SvelteAsync.Full.Pkg08Async03.fpre_shown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fpre_shown

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstart_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstart_still

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstab_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstab_still

/-- info: 'SvelteAsync.Full.Pkg08Async03.fstep_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fstep_still

/-- info: 'SvelteAsync.Full.Pkg08Async03.fexec_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.fexec_still

/-- info: 'SvelteAsync.Full.Pkg08Async03.wait_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.wait_inputs

/-- info: 'SvelteAsync.Full.Pkg08Async03.effs_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.effs_ext

/-- info: 'SvelteAsync.Full.Pkg08Async03.effects_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.effects_once

/-- info: 'SvelteAsync.Full.Pkg08Async03.notPastAll_of_unreplaced' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.notPastAll_of_unreplaced

/-- info: 'SvelteAsync.Full.Pkg08Async03.pastB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.pastB_iff

/-- info: 'SvelteAsync.Full.Pkg08Async03.visit_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.visit_cases

/-- info: 'SvelteAsync.Full.Pkg08Async03.not_past_of_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.not_past_of_free

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_advance

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_past

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_past_fstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_past_fstep

/-- info: 'SvelteAsync.Full.Pkg08Async03.behind_past_fexec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.behind_past_fexec

/-- info: 'SvelteAsync.Full.Pkg08Async03.merge_order_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.merge_order_past

/-- info: 'SvelteAsync.Full.Pkg08Async03.step3_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async03.step3_merge
