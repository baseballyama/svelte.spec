/-
  Annex D.9 (SvelteAsync), work package 08-async-06 (async.batch.effects, async.order.block-before-pre,
  async.pending.effects-deferred, async.fork.speculative, async.script.effects-after-await,
  async.abort.effect, async.effect-pending.reactive): axiom audit. Each `#guard_msgs` fails the build if a
  theorem of the files `Pkg08Async06*.lean` depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is listed here:
  168 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg08Async06Exe
import SvelteAsync.Pkg08Async06Examples

/-- info: 'SvelteAsync.Full.Pkg08Async06.xrun_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xrun_reach

/-- info: 'SvelteAsync.Full.Pkg08Async06.settleSyn_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.settleSyn_run

/-- info: 'SvelteAsync.Full.Pkg08Async06.xstep_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xstep_run

/-- info: 'SvelteAsync.Full.Pkg08Async06.xstart_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xstart_reach

/-- info: 'SvelteAsync.Full.Pkg08Async06.xstep_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xstep_reach

/-- info: 'SvelteAsync.Full.Pkg08Async06.fire_t' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fire_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.visit_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.visit_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.foldl_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.foldl_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.put_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.put_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.xstab_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xstab_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.xin_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xin_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.xmount_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xmount_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.xreach_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xreach_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.run_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.run_reads

/-- info: 'SvelteAsync.Full.Pkg08Async06.run_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.run_deps

/-- info: 'SvelteAsync.Full.Pkg08Async06.run_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.run_cons

/-- info: 'SvelteAsync.Full.Pkg08Async06.run_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.run_congr

/-- info: 'SvelteAsync.Full.Pkg08Async06.run_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.run_total

/-- info: 'SvelteAsync.Full.Pkg08Async06.reads_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.reads_mono

/-- info: 'SvelteAsync.Full.Pkg08Async06.consR_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.consR_iff

/-- info: 'SvelteAsync.Full.Pkg08Async06.dval_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.dval_eq

/-- info: 'SvelteAsync.Full.Pkg08Async06.anc_rev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.anc_rev

/-- info: 'SvelteAsync.Full.Pkg08Async06.ko_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.ko_shown

/-- info: 'SvelteAsync.Full.Pkg08Async06.dval_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.dval_total

/-- info: 'SvelteAsync.Full.Pkg08Async06.wo_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.wo_total

/-- info: 'SvelteAsync.Full.Pkg08Async06.body_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.body_total

/-- info: 'SvelteAsync.Full.Pkg08Async06.created_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.created_shown

/-- info: 'SvelteAsync.Full.Pkg08Async06.XLater.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.XLater.trans

/-- info: 'SvelteAsync.Full.Pkg08Async06.xlater_loop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xlater_loop

/-- info: 'SvelteAsync.Full.Pkg08Async06.xop_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xop_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.xloop_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xloop_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.xlater_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xlater_t

/-- info: 'SvelteAsync.Full.Pkg08Async06.xstab_later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xstab_later

/-- info: 'SvelteAsync.Full.Pkg08Async06.xdo_later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xdo_later

/-- info: 'SvelteAsync.Full.Pkg08Async06.xreach_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xreach_loop

/-- info: 'SvelteAsync.Full.Pkg08Async06.xrun_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xrun_later

/-- info: 'SvelteAsync.Full.Pkg08Async06.top_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.top_keep

/-- info: 'SvelteAsync.Full.Pkg08Async06.top_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.top_rev

/-- info: 'SvelteAsync.Full.Pkg08Async06.tlater_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.tlater_keep

/-- info: 'SvelteAsync.Full.Pkg08Async06.tlater_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.tlater_rev

/-- info: 'SvelteAsync.Full.Pkg08Async06.tlater_cmtd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.tlater_cmtd

/-- info: 'SvelteAsync.Full.Pkg08Async06.top_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.top_still

/-- info: 'SvelteAsync.Full.Pkg08Async06.tlater_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.tlater_still

/-- info: 'SvelteAsync.Full.Pkg08Async06.mem_abortOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.mem_abortOf

/-- info: 'SvelteAsync.Full.Pkg08Async06.run_not_abortOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.run_not_abortOf

/-- info: 'SvelteAsync.Full.Pkg08Async06.mayRun_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.mayRun_spec

/-- info: 'SvelteAsync.Full.Pkg08Async06.fire_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fire_inv

/-- info: 'SvelteAsync.Full.Pkg08Async06.visit_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.visit_inv

/-- info: 'SvelteAsync.Full.Pkg08Async06.fold_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fold_inv

/-- info: 'SvelteAsync.Full.Pkg08Async06.linv_move' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.linv_move

/-- info: 'SvelteAsync.Full.Pkg08Async06.destroy_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.destroy_inv

/-- info: 'SvelteAsync.Full.Pkg08Async06.xop_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xop_inv

/-- info: 'SvelteAsync.Full.Pkg08Async06.xloop_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xloop_inv

/-- info: 'SvelteAsync.Full.Pkg08Async06.visit_cur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.visit_cur

/-- info: 'SvelteAsync.Full.Pkg08Async06.idle_visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.idle_visit

/-- info: 'SvelteAsync.Full.Pkg08Async06.idle_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.idle_congr

/-- info: 'SvelteAsync.Full.Pkg08Async06.fold_idle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fold_idle

/-- info: 'SvelteAsync.Full.Pkg08Async06.mem_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.mem_order

/-- info: 'SvelteAsync.Full.Pkg08Async06.react_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.react_fresh

/-- info: 'SvelteAsync.Full.Pkg08Async06.xloop_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xloop_fresh

/-- info: 'SvelteAsync.Full.Pkg08Async06.reads_and' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.reads_and

/-- info: 'SvelteAsync.Full.Pkg08Async06.wo_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.wo_agree

/-- info: 'SvelteAsync.Full.Pkg08Async06.mem_evs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.mem_evs

/-- info: 'SvelteAsync.Full.Pkg08Async06.evs_abortOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.evs_abortOf

/-- info: 'SvelteAsync.Full.Pkg08Async06.visit_evs_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.visit_evs_ne

/-- info: 'SvelteAsync.Full.Pkg08Async06.fold_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fold_quiet

/-- info: 'SvelteAsync.Full.Pkg08Async06.destroy_evs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.destroy_evs

/-- info: 'SvelteAsync.Full.Pkg08Async06.visit_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.visit_log

/-- info: 'SvelteAsync.Full.Pkg08Async06.fold_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fold_log

/-- info: 'SvelteAsync.Full.Pkg08Async06.xop_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xop_log

/-- info: 'SvelteAsync.Full.Pkg08Async06.xlater_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xlater_log

/-- info: 'SvelteAsync.Full.Pkg08Async06.commits_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.commits_mono

/-- info: 'SvelteAsync.Full.Pkg08Async06.still_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.still_cons

/-- info: 'SvelteAsync.Full.Pkg08Async06.no_commit_no_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.no_commit_no_run

/-- info: 'SvelteAsync.Full.Pkg08Async06.erase_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.erase_eq

/-- info: 'SvelteAsync.Full.Pkg08Async06.effects_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.effects_wait

/-- info: 'SvelteAsync.Full.Pkg08Async06.effects_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.effects_current

/-- info: 'SvelteAsync.Full.Pkg08Async06.changed_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.changed_runs

/-- info: 'SvelteAsync.Full.Pkg08Async06.deferred_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.deferred_waits

/-- info: 'SvelteAsync.Full.Pkg08Async06.deferred_not_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.deferred_not_run

/-- info: 'SvelteAsync.Full.Pkg08Async06.pending_reader_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.pending_reader_current

/-- info: 'SvelteAsync.Full.Pkg08Async06.pending_reader_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.pending_reader_runs

/-- info: 'SvelteAsync.Full.Pkg08Async06.signal_usable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.signal_usable

/-- info: 'SvelteAsync.Full.Pkg08Async06.effect_signal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.effect_signal_iff

/-- info: 'SvelteAsync.Full.Pkg08Async06.speculative_keeps_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.speculative_keeps_signal

/-- info: 'SvelteAsync.Full.Pkg08Async06.before_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.before_append

/-- info: 'SvelteAsync.Full.Pkg08Async06.fire_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fire_before

/-- info: 'SvelteAsync.Full.Pkg08Async06.fold_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fold_before

/-- info: 'SvelteAsync.Full.Pkg08Async06.abort_before_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.abort_before_run

/-- info: 'SvelteAsync.Full.Pkg08Async06.derived_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.derived_signal

/-- info: 'SvelteAsync.Full.Pkg08Async06.signal_transparent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.signal_transparent

/-- info: 'SvelteAsync.Full.Pkg08Async06.visit_caused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.visit_caused

/-- info: 'SvelteAsync.Full.Pkg08Async06.fold_caused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fold_caused

/-- info: 'SvelteAsync.Full.Pkg08Async06.xloop_caused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xloop_caused

/-- info: 'SvelteAsync.Full.Pkg08Async06.rerun_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.rerun_changed

/-- info: 'SvelteAsync.Full.Pkg08Async06.pending_reader_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.pending_reader_hidden

/-- info: 'SvelteAsync.Full.Pkg08Async06.others_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.others_map

/-- info: 'SvelteAsync.Full.Pkg08Async06.same_follow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.same_follow

/-- info: 'SvelteAsync.Full.Pkg08Async06.findFork_others' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.findFork_others

/-- info: 'SvelteAsync.Full.Pkg08Async06.others_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.others_drop

/-- info: 'SvelteAsync.Full.Pkg08Async06.others_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.others_self

/-- info: 'SvelteAsync.Full.Pkg08Async06.same_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.same_pre

/-- info: 'SvelteAsync.Full.Pkg08Async06.same_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.same_start

/-- info: 'SvelteAsync.Full.Pkg08Async06.same_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.same_first

/-- info: 'SvelteAsync.Full.Pkg08Async06.ko_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.ko_same

/-- info: 'SvelteAsync.Full.Pkg08Async06.obsLog_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.obsLog_append

/-- info: 'SvelteAsync.Full.Pkg08Async06.obs_abort' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.obs_abort

/-- info: 'SvelteAsync.Full.Pkg08Async06.obs_gen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.obs_gen

/-- info: 'SvelteAsync.Full.Pkg08Async06.visit_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.visit_out

/-- info: 'SvelteAsync.Full.Pkg08Async06.visit_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.visit_same

/-- info: 'SvelteAsync.Full.Pkg08Async06.fold_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fold_same

/-- info: 'SvelteAsync.Full.Pkg08Async06.pair_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.pair_put

/-- info: 'SvelteAsync.Full.Pkg08Async06.pair_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.pair_stab

/-- info: 'SvelteAsync.Full.Pkg08Async06.xsame_do' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xsame_do

/-- info: 'SvelteAsync.Full.Pkg08Async06.xsame_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.xsame_run

/-- info: 'SvelteAsync.Full.Pkg08Async06.fork_speculative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.fork_speculative

/-- info: 'SvelteAsync.Full.Pkg08Async06.commit_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.commit_runs

/-- info: 'SvelteAsync.Full.Pkg08Async06.seg_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.seg_some

/-- info: 'SvelteAsync.Full.Pkg08Async06.seg_by' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.seg_by

/-- info: 'SvelteAsync.Full.Pkg08Async06.seg_sync' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.seg_sync

/-- info: 'SvelteAsync.Full.Pkg08Async06.madeBy_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.madeBy_put

/-- info: 'SvelteAsync.Full.Pkg08Async06.put_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.put_other

/-- info: 'SvelteAsync.Full.Pkg08Async06.gstep_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.gstep_other

/-- info: 'SvelteAsync.Full.Pkg08Async06.gstep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.gstep_inv

/-- info: 'SvelteAsync.Full.Pkg08Async06.grun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.grun_inv

/-- info: 'SvelteAsync.Full.Pkg08Async06.grun_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.grun_pre

/-- info: 'SvelteAsync.Full.Pkg08Async06.script_as_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.script_as_sync

/-- info: 'SvelteAsync.Full.Pkg08Async06.early_wf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.early_wf

/-- info: 'SvelteAsync.Full.Pkg08Async06.early_dval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.early_dval

/-- info: 'SvelteAsync.Full.Pkg08Async06.early_wo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.early_wo

/-- info: 'SvelteAsync.Full.Pkg08Async06.early_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.early_visit

/-- info: 'SvelteAsync.Full.Pkg08Async06.early_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.early_fold

/-- info: 'SvelteAsync.Full.Pkg08Async06.early_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.early_put

/-- info: 'SvelteAsync.Full.Pkg08Async06.early_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.early_stab

/-- info: 'SvelteAsync.Full.Pkg08Async06.early_do' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.early_do

/-- info: 'SvelteAsync.Full.Pkg08Async06.late_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.late_same

/-- info: 'SvelteAsync.Full.Pkg08Async06.late_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.late_runs

/-- info: 'SvelteAsync.Full.Pkg08Async06.create_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.create_fresh

/-- info: 'SvelteAsync.Full.Pkg08Async06.walk_async' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.walk_async

/-- info: 'SvelteAsync.Full.Pkg08Async06.pass_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.pass_kind

/-- info: 'SvelteAsync.Full.Pkg08Async06.block_before_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.block_before_pre

/-- info: 'SvelteAsync.Full.Pkg08Async06.create_clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.create_clean

/-- info: 'SvelteAsync.Full.Pkg08Async06.clean_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.clean_mono

/-- info: 'SvelteAsync.Full.Pkg08Async06.walk_clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.walk_clean

/-- info: 'SvelteAsync.Full.Pkg08Async06.pass_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.pass_clean

/-- info: 'SvelteAsync.Full.Pkg08Async06.flush_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.flush_clean

/-- info: 'SvelteAsync.Full.Pkg08Async06.walk_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.walk_app

/-- info: 'SvelteAsync.Full.Pkg08Async06.noBlock_walk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.noBlock_walk

/-- info: 'SvelteAsync.Full.Pkg08Async06.pre_first_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.pre_first_sync

/-- info: 'SvelteAsync.Full.Pkg08Async06.settleSyn_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.settleSyn_succ

/-- info: 'SvelteAsync.Full.Pkg08Async06.settleSee_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.settleSee_fst

/-- info: 'SvelteAsync.Full.Pkg08Async06.doInput_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.doInput_one

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.exQ_wf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.exQ_wf

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.m_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.m_reach

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.w_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.w_later

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.w_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.w_reach

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.free

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.wait_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.wait_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.commit_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.commit_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.pending_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.pending_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.fork_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.fork_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.derived_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.derived_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.late_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.late_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.exB_wf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.exB_wf

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.deferred_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.deferred_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.hidden_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.hidden_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.script_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.script_example

/-- info: 'SvelteAsync.Full.Pkg08Async06.Examples.order_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async06.Examples.order_example
