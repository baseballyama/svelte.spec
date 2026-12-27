/-
  Annex D.9 (SvelteAsync), work package 04-state-12 (state.eager.outside-reaction, state.eager.no-pending, state.eager.pending, state.eager.failed-read,
  state.eager.once): axiom audit. Each `#guard_msgs` fails the build if a theorem of the package
  depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the
  files `Pkg04State12*.lean` is listed here: 73 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg04State12Examples

/-- info: 'SvelteAsync.Pkg04State12.run_eager' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.run_eager

/-- info: 'SvelteAsync.Pkg04State12.cons_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.cons_cons

/-- info: 'SvelteAsync.Pkg04State12.cons_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.cons_append

/-- info: 'SvelteAsync.Pkg04State12.Arg.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.Arg.congr

/-- info: 'SvelteAsync.Pkg04State12.Arg.self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.Arg.self

/-- info: 'SvelteAsync.Pkg04State12.evalEager_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.evalEager_congr

/-- info: 'SvelteAsync.Pkg04State12.run_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.run_congr

/-- info: 'SvelteAsync.Pkg04State12.run_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.run_self

/-- info: 'SvelteAsync.Pkg04State12.bind_out' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.bind_out

/-- info: 'SvelteAsync.Pkg04State12.bind_reads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.bind_reads

/-- info: 'SvelteAsync.Pkg04State12.eager_out' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.eager_out

/-- info: 'SvelteAsync.Pkg04State12.plain_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.plain_same

/-- info: 'SvelteAsync.Pkg04State12.plain_outside' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.plain_outside

/-- info: 'SvelteAsync.Pkg04State12.plain_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.plain_run

/-- info: 'SvelteAsync.Pkg04State12.failed_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.failed_run

/-- info: 'SvelteAsync.Pkg04State12.bind_plain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.bind_plain

/-- info: 'SvelteAsync.Pkg04State12.known_plain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.known_plain

/-- info: 'SvelteAsync.Pkg04State12.run_known' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.run_known

/-- info: 'SvelteAsync.Pkg04State12.Own.skel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.Own.skel

/-- info: 'SvelteAsync.Pkg04State12.own_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_revalAll

/-- info: 'SvelteAsync.Pkg04State12.mem_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.mem_ws

/-- info: 'SvelteAsync.Pkg04State12.own_commitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_commitB

/-- info: 'SvelteAsync.Pkg04State12.mergeSt_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.mergeSt_mem

/-- info: 'SvelteAsync.Pkg04State12.mergeSt_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.mergeSt_has

/-- info: 'SvelteAsync.Pkg04State12.own_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_mergeSt

/-- info: 'SvelteAsync.Pkg04State12.nearest_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.nearest_mem

/-- info: 'SvelteAsync.Pkg04State12.own_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_advance

/-- info: 'SvelteAsync.Pkg04State12.own_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_stab

/-- info: 'SvelteAsync.Pkg04State12.dedup_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.dedup_mem

/-- info: 'SvelteAsync.Pkg04State12.dedup_uniq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.dedup_uniq

/-- info: 'SvelteAsync.Pkg04State12.own_addBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_addBatch

/-- info: 'SvelteAsync.Pkg04State12.own_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_pre

/-- info: 'SvelteAsync.Pkg04State12.own_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_step

/-- info: 'SvelteAsync.Pkg04State12.own_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_empty

/-- info: 'SvelteAsync.Pkg04State12.own_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.own_reach

/-- info: 'SvelteAsync.Pkg04State12.revalJ_pending' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.revalJ_pending

/-- info: 'SvelteAsync.Pkg04State12.revalB_not_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.revalB_not_ready

/-- info: 'SvelteAsync.Pkg04State12.gone_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.gone_revalAll

/-- info: 'SvelteAsync.Pkg04State12.gone_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.gone_stab

/-- info: 'SvelteAsync.Pkg04State12.stab_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.stab_waits

/-- info: 'SvelteAsync.Pkg04State12.update_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.update_waits

/-- info: 'SvelteAsync.Pkg04State12.clock_stab' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.clock_stab

/-- info: 'SvelteAsync.Pkg04State12.clock_update' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.clock_update

/-- info: 'SvelteAsync.Pkg04State12.hist_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.hist_mem

/-- info: 'SvelteAsync.Pkg04State12.hist_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.hist_update

/-- info: 'SvelteAsync.Pkg04State12.eagerSrc_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.eagerSrc_written

/-- info: 'SvelteAsync.Pkg04State12.eagerSrc_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.eagerSrc_other

/-- info: 'SvelteAsync.Pkg04State12.sigma_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.sigma_written

/-- info: 'SvelteAsync.Pkg04State12.waits_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.waits_hidden

/-- info: 'SvelteAsync.Pkg04State12.eagerSrc_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.eagerSrc_settled

/-- info: 'SvelteAsync.Pkg04State12.rxStep_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.rxStep_fresh

/-- info: 'SvelteAsync.Pkg04State12.reach_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.reach_fresh

/-- info: 'SvelteAsync.Pkg04State12.runH_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.runH_plain

/-- info: 'SvelteAsync.Pkg04State12.outside_reaction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.outside_reaction

/-- info: 'SvelteAsync.Pkg04State12.no_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.no_pending

/-- info: 'SvelteAsync.Pkg04State12.no_pending_updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.no_pending_updated

/-- info: 'SvelteAsync.Pkg04State12.pending_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.pending_shows

/-- info: 'SvelteAsync.Pkg04State12.pending_until' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.pending_until

/-- info: 'SvelteAsync.Pkg04State12.every_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.every_position

/-- info: 'SvelteAsync.Pkg04State12.pending_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.pending_position

/-- info: 'SvelteAsync.Pkg04State12.failed_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.failed_read

/-- info: 'SvelteAsync.Pkg04State12.failed_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.failed_unchanged

/-- info: 'SvelteAsync.Pkg04State12.at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.at_most_once

/-- info: 'SvelteAsync.Pkg04State12.once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.once

/-- info: 'SvelteAsync.Pkg04State12.once_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.once_signal

/-- info: 'SvelteAsync.Pkg04State12.dedup_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.dedup_snoc

/-- info: 'SvelteAsync.Pkg04State12.runH_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.runH_src

/-- info: 'SvelteAsync.Pkg04State12.handler_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.handler_latest

/-- info: 'SvelteAsync.Pkg04State12.Examples.reach1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.Examples.reach1

/-- info: 'SvelteAsync.Pkg04State12.Examples.waits_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.Examples.waits_of

/-- info: 'SvelteAsync.Pkg04State12.Examples.some_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.Examples.some_of

/-- info: 'SvelteAsync.Pkg04State12.runH_plain.bindPlain' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.runH_plain.bindPlain

/-- info: 'SvelteAsync.Pkg04State12.runH_plain.bindless' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg04State12.runH_plain.bindless
