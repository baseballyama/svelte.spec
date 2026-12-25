/-
  Annex D.9 (SvelteAsync), work package 08-async-05 (async.fork.commit, async.fork.commit-promise,
  async.fork.commit-superseded, async.fork.commit-again, async.fork.discard-after-commit,
  async.fork.commit-discarded, async.fork.timing, async.fork.throws, async.abort.fork-speculative,
  async.abort.fork-commit, async.abort.rerun, async.abort.reason): axiom audit. Each `#guard_msgs` fails
  the build if a theorem of the files `Pkg08Async05*.lean` depends on anything beyond Lean's standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those
  files is listed here: 279 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg08Async05Examples

/-- info: 'SvelteAsync.Full.Pkg08Async05.mem_aborts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mem_aborts

/-- info: 'SvelteAsync.Full.Pkg08Async05.run_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.run_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstab_s' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstab_s

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstep_s' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstep_s

/-- info: 'SvelteAsync.Full.Pkg08Async05.tinit_s' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tinit_s

/-- info: 'SvelteAsync.Full.Pkg08Async05.treach_freach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.treach_freach

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstab_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstab_loop

/-- info: 'SvelteAsync.Full.Pkg08Async05.treach_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.treach_loop

/-- info: 'SvelteAsync.Full.Pkg08Async05.tloop_floop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tloop_floop

/-- info: 'SvelteAsync.Full.Pkg08Async05.raw_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.raw_of

/-- info: 'SvelteAsync.Full.Pkg08Async05.fpre_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fpre_raw

/-- info: 'SvelteAsync.Full.Pkg08Async05.old_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.old_ne

/-- info: 'SvelteAsync.Full.Pkg08Async05.dd_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.dd_old

/-- info: 'SvelteAsync.Full.Pkg08Async05.old_shown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.old_shown

/-- info: 'SvelteAsync.Full.Pkg08Async05.old_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.old_run

/-- info: 'SvelteAsync.Full.Pkg08Async05.old_held' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.old_held

/-- info: 'SvelteAsync.Full.Pkg08Async05.dd_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.dd_shown

/-- info: 'SvelteAsync.Full.Pkg08Async05.mem_mark' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mem_mark

/-- info: 'SvelteAsync.Full.Pkg08Async05.mem_cmNow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mem_cmNow

/-- info: 'SvelteAsync.Full.Pkg08Async05.bi_mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.bi_mark

/-- info: 'SvelteAsync.Full.Pkg08Async05.rb_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.rb_fork

/-- info: 'SvelteAsync.Full.Pkg08Async05.follow_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.follow_mem

/-- info: 'SvelteAsync.Full.Pkg08Async05.mem_follow_flog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mem_follow_flog

/-- info: 'SvelteAsync.Full.Pkg08Async05.dd_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.dd_follow

/-- info: 'SvelteAsync.Full.Pkg08Async05.log_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.log_follow

/-- info: 'SvelteAsync.Full.Pkg08Async05.bi_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.bi_follow

/-- info: 'SvelteAsync.Full.Pkg08Async05.dd_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.dd_mono

/-- info: 'SvelteAsync.Full.Pkg08Async05.dd_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.dd_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.ainv_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ainv_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.log_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.log_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.commitShown_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commitShown_cases

/-- info: 'SvelteAsync.Full.Pkg08Async05.revealShown_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.revealShown_cases

/-- info: 'SvelteAsync.Full.Pkg08Async05.sh_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.sh_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.bi_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.bi_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.ainv_clock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ainv_clock

/-- info: 'SvelteAsync.Full.Pkg08Async05.ainv_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ainv_insert

/-- info: 'SvelteAsync.Full.Pkg08Async05.log_pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.log_pre

/-- info: 'SvelteAsync.Full.Pkg08Async05.pre_shown_rev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.pre_shown_rev

/-- info: 'SvelteAsync.Full.Pkg08Async05.bi_fpre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.bi_fpre

/-- info: 'SvelteAsync.Full.Pkg08Async05.follow_with' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.follow_with

/-- info: 'SvelteAsync.Full.Pkg08Async05.raw_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.raw_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.bi_opf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.bi_opf

/-- info: 'SvelteAsync.Full.Pkg08Async05.bi_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.bi_start

/-- info: 'SvelteAsync.Full.Pkg08Async05.ffirst_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ffirst_cases

/-- info: 'SvelteAsync.Full.Pkg08Async05.fadvance_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fadvance_cases

/-- info: 'SvelteAsync.Full.Pkg08Async05.mark_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mark_mark

/-- info: 'SvelteAsync.Full.Pkg08Async05.bi_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.bi_loop

/-- info: 'SvelteAsync.Full.Pkg08Async05.aborted_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.aborted_over

/-- info: 'SvelteAsync.Full.Pkg08Async05.run_isSome' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.run_isSome

/-- info: 'SvelteAsync.Full.Pkg08Async05.mkRun_started' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mkRun_started

/-- info: 'SvelteAsync.Full.Pkg08Async05.startedIn_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.startedIn_iff

/-- info: 'SvelteAsync.Full.Pkg08Async05.revalJ_rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.revalJ_rs

/-- info: 'SvelteAsync.Full.Pkg08Async05.revalB_rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.revalB_rs

/-- info: 'SvelteAsync.Full.Pkg08Async05.mk_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mk_loop

/-- info: 'SvelteAsync.Full.Pkg08Async05.tloop_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tloop_ind

/-- info: 'SvelteAsync.Full.Pkg08Async05.over_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.over_run

/-- info: 'SvelteAsync.Full.Pkg08Async05.cmt_old' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.cmt_old

/-- info: 'SvelteAsync.Full.Pkg08Async05.cmt_dd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.cmt_dd

/-- info: 'SvelteAsync.Full.Pkg08Async05.mem_insertB'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mem_insertB'

/-- info: 'SvelteAsync.Full.Pkg08Async05.mem_insertB_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mem_insertB_self

/-- info: 'SvelteAsync.Full.Pkg08Async05.revalAll_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.revalAll_mem

/-- info: 'SvelteAsync.Full.Pkg08Async05.again_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.again_revalAll

/-- info: 'SvelteAsync.Full.Pkg08Async05.exi_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.exi_follow

/-- info: 'SvelteAsync.Full.Pkg08Async05.exi_mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.exi_mark

/-- info: 'SvelteAsync.Full.Pkg08Async05.started_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.started_merge

/-- info: 'SvelteAsync.Full.Pkg08Async05.again_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.again_merge

/-- info: 'SvelteAsync.Full.Pkg08Async05.cmt_commit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.cmt_commit

/-- info: 'SvelteAsync.Full.Pkg08Async05.exi_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.exi_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.nbr_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.nbr_map

/-- info: 'SvelteAsync.Full.Pkg08Async05.exi_fpre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.exi_fpre

/-- info: 'SvelteAsync.Full.Pkg08Async05.exi_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.exi_loop

/-- info: 'SvelteAsync.Full.Pkg08Async05.TLater.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.TLater.trans

/-- info: 'SvelteAsync.Full.Pkg08Async05.top_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.top_loop

/-- info: 'SvelteAsync.Full.Pkg08Async05.tlater_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tlater_loop

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstab_later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstab_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstep_later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstep_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.texec_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.texec_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.texec_later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.texec_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.top_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.top_cases

/-- info: 'SvelteAsync.Full.Pkg08Async05.held_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.held_follow

/-- info: 'SvelteAsync.Full.Pkg08Async05.ownRun_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ownRun_get

/-- info: 'SvelteAsync.Full.Pkg08Async05.held_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.held_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.blk_resolve' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.blk_resolve

/-- info: 'SvelteAsync.Full.Pkg08Async05.held_fpre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.held_fpre

/-- info: 'SvelteAsync.Full.Pkg08Async05.log_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.log_mono

/-- info: 'SvelteAsync.Full.Pkg08Async05.ab_follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ab_follow

/-- info: 'SvelteAsync.Full.Pkg08Async05.ab_mark' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ab_mark

/-- info: 'SvelteAsync.Full.Pkg08Async05.ab_op' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ab_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.ab_fpre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ab_fpre

/-- info: 'SvelteAsync.Full.Pkg08Async05.ab_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ab_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.held_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.held_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.aborted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.aborted_iff

/-- info: 'SvelteAsync.Full.Pkg08Async05.rerun_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.rerun_aborts

/-- info: 'SvelteAsync.Full.Pkg08Async05.not_included_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.not_included_kept

/-- info: 'SvelteAsync.Full.Pkg08Async05.repl_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.repl_follow

/-- info: 'SvelteAsync.Full.Pkg08Async05.abort_cause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.abort_cause

/-- info: 'SvelteAsync.Full.Pkg08Async05.overlap_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.overlap_mono

/-- info: 'SvelteAsync.Full.Pkg08Async05.conf_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.conf_merge

/-- info: 'SvelteAsync.Full.Pkg08Async05.conf_reval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.conf_reval

/-- info: 'SvelteAsync.Full.Pkg08Async05.conflict_latest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.conflict_latest

/-- info: 'SvelteAsync.Full.Pkg08Async05.conf_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.conf_conflict

/-- info: 'SvelteAsync.Full.Pkg08Async05.conf_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.conf_next

/-- info: 'SvelteAsync.Full.Pkg08Async05.conf_tstab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.conf_tstab

/-- info: 'SvelteAsync.Full.Pkg08Async05.conf_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.conf_first

/-- info: 'SvelteAsync.Full.Pkg08Async05.included_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.included_aborts

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_aborts_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_aborts_committed

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_aborts_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_aborts_view

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_aborts

/-- info: 'SvelteAsync.Full.Pkg08Async05.never_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.never_old

/-- info: 'SvelteAsync.Full.Pkg08Async05.never_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.never_sub

/-- info: 'SvelteAsync.Full.Pkg08Async05.never_fork' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.never_fork

/-- info: 'SvelteAsync.Full.Pkg08Async05.never_fpre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.never_fpre

/-- info: 'SvelteAsync.Full.Pkg08Async05.fpre_blank' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fpre_blank

/-- info: 'SvelteAsync.Full.Pkg08Async05.ffirst_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.ffirst_plain

/-- info: 'SvelteAsync.Full.Pkg08Async05.blank_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.blank_plain

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstab_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstab_same

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstep_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstep_same

/-- info: 'SvelteAsync.Full.Pkg08Async05.flog_tstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.flog_tstep

/-- info: 'SvelteAsync.Full.Pkg08Async05.texec_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.texec_same

/-- info: 'SvelteAsync.Full.Pkg08Async05.flog_texec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.flog_texec

/-- info: 'SvelteAsync.Full.Pkg08Async05.speculative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.speculative

/-- info: 'SvelteAsync.Full.Pkg08Async05.blank_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.blank_idle

/-- info: 'SvelteAsync.Full.Pkg08Async05.advance_noReady' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.advance_noReady

/-- info: 'SvelteAsync.Full.Pkg08Async05.mark_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mark_id

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstab_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstab_id

/-- info: 'SvelteAsync.Full.Pkg08Async05.tstep_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.tstep_noop

/-- info: 'SvelteAsync.Full.Pkg08Async05.fork_aborts_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fork_aborts_nothing

/-- info: 'SvelteAsync.Full.Pkg08Async05.fsk_follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fsk_follow

/-- info: 'SvelteAsync.Full.Pkg08Async05.fsk_tstab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fsk_tstab

/-- info: 'SvelteAsync.Full.Pkg08Async05.fsk_tstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fsk_tstep

/-- info: 'SvelteAsync.Full.Pkg08Async05.findFork_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.findFork_none

/-- info: 'SvelteAsync.Full.Pkg08Async05.fsk_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fsk_drop

/-- info: 'SvelteAsync.Full.Pkg08Async05.discard_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.discard_st

/-- info: 'SvelteAsync.Full.Pkg08Async05.discards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.discards

/-- info: 'SvelteAsync.Full.Pkg08Async05.sub_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.sub_after

/-- info: 'SvelteAsync.Full.Pkg08Async05.keep_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.keep_after

/-- info: 'SvelteAsync.Full.Pkg08Async05.carried_keep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.carried_keep

/-- info: 'SvelteAsync.Full.Pkg08Async05.superseded_keep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.superseded_keep

/-- info: 'SvelteAsync.Full.Pkg08Async05.goneNow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.goneNow_spec

/-- info: 'SvelteAsync.Full.Pkg08Async05.goneNow_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.goneNow_nil

/-- info: 'SvelteAsync.Full.Pkg08Async05.eq_of_oid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.eq_of_oid

/-- info: 'SvelteAsync.Full.Pkg08Async05.markGone_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.markGone_id

/-- info: 'SvelteAsync.Full.Pkg08Async05.filter_markGone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.filter_markGone

/-- info: 'SvelteAsync.Full.Pkg08Async05.never_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.never_after

/-- info: 'SvelteAsync.Full.Pkg08Async05.world_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.world_step

/-- info: 'SvelteAsync.Full.Pkg08Async05.never_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.never_pre

/-- info: 'SvelteAsync.Full.Pkg08Async05.pinv_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.pinv_input

/-- info: 'SvelteAsync.Full.Pkg08Async05.pinv_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.pinv_flush

/-- info: 'SvelteAsync.Full.Pkg08Async05.forks_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.forks_clock

/-- info: 'SvelteAsync.Full.Pkg08Async05.forkW_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.forkW_error

/-- info: 'SvelteAsync.Full.Pkg08Async05.forkW_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.forkW_ok

/-- info: 'SvelteAsync.Full.Pkg08Async05.commits_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commits_fork

/-- info: 'SvelteAsync.Full.Pkg08Async05.commits_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commits_discard

/-- info: 'SvelteAsync.Full.Pkg08Async05.markGone_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.markGone_nil

/-- info: 'SvelteAsync.Full.Pkg08Async05.fpre_fork_clock' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fpre_fork_clock

/-- info: 'SvelteAsync.Full.Pkg08Async05.pinv_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.pinv_fork

/-- info: 'SvelteAsync.Full.Pkg08Async05.become_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.become_id

/-- info: 'SvelteAsync.Full.Pkg08Async05.become_markGone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.become_markGone

/-- info: 'SvelteAsync.Full.Pkg08Async05.filter_become' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.filter_become

/-- info: 'SvelteAsync.Full.Pkg08Async05.mem_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mem_live

/-- info: 'SvelteAsync.Full.Pkg08Async05.no_fork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.no_fork

/-- info: 'SvelteAsync.Full.Pkg08Async05.obj_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.obj_spec

/-- info: 'SvelteAsync.Full.Pkg08Async05.fpre_commit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fpre_commit

/-- info: 'SvelteAsync.Full.Pkg08Async05.pinv_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.pinv_commit

/-- info: 'SvelteAsync.Full.Pkg08Async05.pinv_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.pinv_discard

/-- info: 'SvelteAsync.Full.Pkg08Async05.wreach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.wreach_inv

/-- info: 'SvelteAsync.Full.Pkg08Async05.mstep_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mstep_noop

/-- info: 'SvelteAsync.Full.Pkg08Async05.latest_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.latest_app

/-- info: 'SvelteAsync.Full.Pkg08Async05.latest_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.latest_add

/-- info: 'SvelteAsync.Full.Pkg08Async05.srcVal_noEffect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.srcVal_noEffect

/-- info: 'SvelteAsync.Full.Pkg08Async05.batch_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.batch_unique

/-- info: 'SvelteAsync.Full.Pkg08Async05.batch_bid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.batch_bid

/-- info: 'SvelteAsync.Full.Pkg08Async05.srcVal_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.srcVal_comm

/-- info: 'SvelteAsync.Full.Pkg08Async05.hist_tstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.hist_tstep

/-- info: 'SvelteAsync.Full.Pkg08Async05.mstep_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mstep_st

/-- info: 'SvelteAsync.Full.Pkg08Async05.hist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.hist_lt

/-- info: 'SvelteAsync.Full.Pkg08Async05.flush_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.flush_val

/-- info: 'SvelteAsync.Full.Pkg08Async05.flush_cur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.flush_cur

/-- info: 'SvelteAsync.Full.Pkg08Async05.flush_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.flush_carried

/-- info: 'SvelteAsync.Full.Pkg08Async05.shown_req' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.shown_req

/-- info: 'SvelteAsync.Full.Pkg08Async05.eval_reads' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.eval_reads

/-- info: 'SvelteAsync.Full.Pkg08Async05.become_done' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.become_done

/-- info: 'SvelteAsync.Full.Pkg08Async05.become_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.become_all

/-- info: 'SvelteAsync.Full.Pkg08Async05.fpre_nofork' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fpre_nofork

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_inert

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_again

/-- info: 'SvelteAsync.Full.Pkg08Async05.discard_after_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.discard_after_commit

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_discarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_discarded

/-- info: 'SvelteAsync.Full.Pkg08Async05.find_map_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.find_map_id

/-- info: 'SvelteAsync.Full.Pkg08Async05.mstep_obj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mstep_obj

/-- info: 'SvelteAsync.Full.Pkg08Async05.call_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.call_state

/-- info: 'SvelteAsync.Full.Pkg08Async05.promise_fate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.promise_fate

/-- info: 'SvelteAsync.Full.Pkg08Async05.wstep_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.wstep_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.wlater_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.wlater_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.promLe_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.promLe_map

/-- info: 'SvelteAsync.Full.Pkg08Async05.promLe_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.promLe_refl

/-- info: 'SvelteAsync.Full.Pkg08Async05.PromLe.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.PromLe.trans

/-- info: 'SvelteAsync.Full.Pkg08Async05.promLe_mstep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.promLe_mstep

/-- info: 'SvelteAsync.Full.Pkg08Async05.promLe_flush' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.promLe_flush

/-- info: 'SvelteAsync.Full.Pkg08Async05.promLe_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.promLe_step

/-- info: 'SvelteAsync.Full.Pkg08Async05.promise_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.promise_kept

/-- info: 'SvelteAsync.Full.Pkg08Async05.promise_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.promise_resolves

/-- info: 'SvelteAsync.Full.Pkg08Async05.live_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.live_fork

/-- info: 'SvelteAsync.Full.Pkg08Async05.commitW_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commitW_t

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_reads

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_batch

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_settled

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_overlap

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_unsettled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_unsettled

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_hidden

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_superseded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_superseded

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_no_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_no_effect

/-- info: 'SvelteAsync.Full.Pkg08Async05.superseded_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.superseded_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.strip_noFork' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.strip_noFork

/-- info: 'SvelteAsync.Full.Pkg08Async05.inner_fork_timing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.inner_fork_timing

/-- info: 'SvelteAsync.Full.Pkg08Async05.plain_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.plain_run

/-- info: 'SvelteAsync.Full.Pkg08Async05.fork_timing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fork_timing

/-- info: 'SvelteAsync.Full.Pkg08Async05.effect_fork_timing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.effect_fork_timing

/-- info: 'SvelteAsync.Full.Pkg08Async05.fork_flushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fork_flushes

/-- info: 'SvelteAsync.Full.Pkg08Async05.fork_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fork_throws

/-- info: 'SvelteAsync.Full.Pkg08Async05.abort_reason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.abort_reason

/-- info: 'SvelteAsync.Full.Pkg08Async05.abort_reason_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.abort_reason_destroy

/-- info: 'SvelteAsync.Full.Pkg08Async05.exJ_lawful' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.exJ_lawful

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.sigSync_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.sigSync_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.evl_batch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.evl_batch

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.mounted_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.mounted_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.one_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.one_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.rerun_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.rerun_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.included_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.included_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.commitAborts_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.commitAborts_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.speculative_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.speculative_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.w0_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.w0_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.w1_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.w1_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.unsettled_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.unsettled_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.w2_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.w2_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.settled_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.settled_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.w3_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.w3_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.overlap_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.overlap_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.hidden_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.hidden_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.w4_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.w4_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.later_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.later_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.discarded_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.discarded_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.w5_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.w5_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.superseded_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.superseded_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.w6_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.w6_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.noEffect_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.noEffect_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.w7_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.w7_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.flushes_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.flushes_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.reason_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.reason_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.DoneFrom.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.DoneFrom.trans

/-- info: 'SvelteAsync.Full.Pkg08Async05.doneFrom_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.doneFrom_op

/-- info: 'SvelteAsync.Full.Pkg08Async05.doneFrom_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.doneFrom_after

/-- info: 'SvelteAsync.Full.Pkg08Async05.commitsOf_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commitsOf_app

/-- info: 'SvelteAsync.Full.Pkg08Async05.mem_commits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mem_commits

/-- info: 'SvelteAsync.Full.Pkg08Async05.fpre_done' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fpre_done

/-- info: 'SvelteAsync.Full.Pkg08Async05.covered_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.covered_step

/-- info: 'SvelteAsync.Full.Pkg08Async05.cov_mstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.cov_mstep

/-- info: 'SvelteAsync.Full.Pkg08Async05.mark_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mark_back

/-- info: 'SvelteAsync.Full.Pkg08Async05.cov_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.cov_same

/-- info: 'SvelteAsync.Full.Pkg08Async05.cov_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.cov_flush

/-- info: 'SvelteAsync.Full.Pkg08Async05.become_active' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.become_active

/-- info: 'SvelteAsync.Full.Pkg08Async05.cov_become' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.cov_become

/-- info: 'SvelteAsync.Full.Pkg08Async05.cov_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.cov_reach

/-- info: 'SvelteAsync.Full.Pkg08Async05.covered_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.covered_gone

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_superseded_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_superseded_once

/-- info: 'SvelteAsync.Full.Pkg08Async05.mstep_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.mstep_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.flush_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.flush_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.wstep_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.wstep_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.wlater_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.wlater_later

/-- info: 'SvelteAsync.Full.Pkg08Async05.signal_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.signal_ab

/-- info: 'SvelteAsync.Full.Pkg08Async05.rerun_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.rerun_signal

/-- info: 'SvelteAsync.Full.Pkg08Async05.kept_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.kept_signal

/-- info: 'SvelteAsync.Full.Pkg08Async05.fork_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.fork_signal

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_ab

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_signal

/-- info: 'SvelteAsync.Full.Pkg08Async05.commit_signal_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.commit_signal_included

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.covered_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.covered_example

/-- info: 'SvelteAsync.Full.Pkg08Async05.Examples.signal_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async05.Examples.signal_example
