/-
  Annex D.9 (SvelteAsync), work package 08-async-04 (async.expr.context-restored,
  async.expr.function-not-restored, async.derived.rerun, async.abort.after-await,
  async.script.function-context-lost, async.warn.reactivity-loss and its companions,
  async.warn.waterfall): axiom audit. Each `#guard_msgs` fails the build if a theorem of the files
  `Pkg08Async04*.lean` depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is listed here,
  with the fields of the structures of propositions: 201 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg08Async04Examples

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.walk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.walk

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.acts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.acts

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.num' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.num

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.bound

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.sync' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.sync

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.deps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.deps

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.once' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.once

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.prod' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.prod

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.warn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.warn

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.sigs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.sigs

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.uses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.uses

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.effs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.effs

/-- info: 'SvelteAsync.Full.Pkg08Async04.code_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.code_lt

/-- info: 'SvelteAsync.Full.Pkg08Async04.code_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.code_map

/-- info: 'SvelteAsync.Full.Pkg08Async04.move_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.move_same

/-- info: 'SvelteAsync.Full.Pkg08Async04.hasAwait_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.hasAwait_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.act_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.act_congr

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.step

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.plain

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.fresh

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.fork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.fork

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.lost

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.read

/-- info: 'SvelteAsync.Full.Pkg08Async04.exec_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.exec_frame

/-- info: 'SvelteAsync.Full.Pkg08Async04.fork_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.fork_code

/-- info: 'SvelteAsync.Full.Pkg08Async04.fork_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.fork_new

/-- info: 'SvelteAsync.Full.Pkg08Async04.code_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.code_of

/-- info: 'SvelteAsync.Full.Pkg08Async04.exec_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.exec_trace

/-- info: 'SvelteAsync.Full.Pkg08Async04.ownAwait_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ownAwait_append

/-- info: 'SvelteAsync.Full.Pkg08Async04.Resumed.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Resumed.append

/-- info: 'SvelteAsync.Full.Pkg08Async04.exec_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.exec_core

/-- info: 'SvelteAsync.Full.Pkg08Async04.exec_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.exec_stops

/-- info: 'SvelteAsync.Full.Pkg08Async04.Core.wake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Core.wake

/-- info: 'SvelteAsync.Full.Pkg08Async04.runs_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.runs_core

/-- info: 'SvelteAsync.Full.Pkg08Async04.runs_stopped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.runs_stopped

/-- info: 'SvelteAsync.Full.Pkg08Async04.runs_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.runs_walk

/-- info: 'SvelteAsync.Full.Pkg08Async04.runs_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.runs_value

/-- info: 'SvelteAsync.Full.Pkg08Async04.tracked_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.tracked_own

/-- info: 'SvelteAsync.Full.Pkg08Async04.numbered_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.numbered_split

/-- info: 'SvelteAsync.Full.Pkg08Async04.deps_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.deps_exact

/-- info: 'SvelteAsync.Full.Pkg08Async04.context_restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.context_restored

/-- info: 'SvelteAsync.Full.Pkg08Async04.function_not_restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.function_not_restored

/-- info: 'SvelteAsync.Full.Pkg08Async04.lost_aw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.lost_aw

/-- info: 'SvelteAsync.Full.Pkg08Async04.tracked_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.tracked_call

/-- info: 'SvelteAsync.Full.Pkg08Async04.abort_after_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.abort_after_await

/-- info: 'SvelteAsync.Full.Pkg08Async04.abort_signal_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.abort_signal_calls

/-- info: 'SvelteAsync.Full.Pkg08Async04.exec_calls_signal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.exec_calls_signal

/-- info: 'SvelteAsync.Full.Pkg08Async04.abort_after_await_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.abort_after_await_fails

/-- info: 'SvelteAsync.Full.Pkg08Async04.call_rejects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.call_rejects

/-- info: 'SvelteAsync.Full.Pkg08Async04.function_context_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.function_context_lost

/-- info: 'SvelteAsync.Full.Pkg08Async04.effect_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.effect_created

/-- info: 'SvelteAsync.Full.Pkg08Async04.exec_lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.exec_lost

/-- info: 'SvelteAsync.Full.Pkg08Async04.resume_function' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.resume_function

/-- info: 'SvelteAsync.Full.Pkg08Async04.reactivity_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.reactivity_loss

/-- info: 'SvelteAsync.Full.Pkg08Async04.no_reactivity_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.no_reactivity_loss

/-- info: 'SvelteAsync.Full.Pkg08Async04.ignored_covers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ignored_covers

/-- info: 'SvelteAsync.Full.Pkg08Async04.forAwait_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.forAwait_first

/-- info: 'SvelteAsync.Full.Pkg08Async04.forAwait_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.forAwait_later

/-- info: 'SvelteAsync.Full.Pkg08Async04.calledInBody_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.calledInBody_split

/-- info: 'SvelteAsync.Full.Pkg08Async04.for_await_warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.for_await_warns

/-- info: 'SvelteAsync.Full.Pkg08Async04.for_await_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.for_await_first

/-- info: 'SvelteAsync.Full.Pkg08Async04.for_await_ignored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.for_await_ignored

/-- info: 'SvelteAsync.Full.Pkg08Async04.Examples.run_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Examples.run_reach

/-- info: 'SvelteAsync.Full.Pkg08Async04.exec_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.exec_deps

/-- info: 'SvelteAsync.Full.Pkg08Async04.start_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.start_deps

/-- info: 'SvelteAsync.Full.Pkg08Async04.resume_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.resume_done

/-- info: 'SvelteAsync.Full.Pkg08Async04.pre_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.pre_get

/-- info: 'SvelteAsync.Full.Pkg08Async04.CurOk.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.CurOk.mono

/-- info: 'SvelteAsync.Full.Pkg08Async04.depsOk_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.depsOk_mono

/-- info: 'SvelteAsync.Full.Pkg08Async04.depsOk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.depsOk_iff

/-- info: 'SvelteAsync.Full.Pkg08Async04.finished_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.finished_iff

/-- info: 'SvelteAsync.Full.Pkg08Async04.BatOk.cur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.BatOk.cur

/-- info: 'SvelteAsync.Full.Pkg08Async04.BatOk.last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.BatOk.last

/-- info: 'SvelteAsync.Full.Pkg08Async04.BatOk.none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.BatOk.none

/-- info: 'SvelteAsync.Full.Pkg08Async04.BatOk.fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.BatOk.fin

/-- info: 'SvelteAsync.Full.Pkg08Async04.at_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.at_mono

/-- info: 'SvelteAsync.Full.Pkg08Async04.BatOk.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.BatOk.mono

/-- info: 'SvelteAsync.Full.Pkg08Async04.ShownOk.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ShownOk.mono

/-- info: 'SvelteAsync.Full.Pkg08Async04.included_cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.included_cur

/-- info: 'SvelteAsync.Full.Pkg08Async04.used_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.used_ok

/-- info: 'SvelteAsync.Full.Pkg08Async04.Same.ids' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Same.ids

/-- info: 'SvelteAsync.Full.Pkg08Async04.Same.ws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Same.ws

/-- info: 'SvelteAsync.Full.Pkg08Async04.Same.fork' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Same.fork

/-- info: 'SvelteAsync.Full.Pkg08Async04.Same.mount' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Same.mount

/-- info: 'SvelteAsync.Full.Pkg08Async04.Same.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Same.refl

/-- info: 'SvelteAsync.Full.Pkg08Async04.Same.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Same.trans

/-- info: 'SvelteAsync.Full.Pkg08Async04.included_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.included_eq

/-- info: 'SvelteAsync.Full.Pkg08Async04.outs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.outs_eq

/-- info: 'SvelteAsync.Full.Pkg08Async04.srcs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.srcs_eq

/-- info: 'SvelteAsync.Full.Pkg08Async04.keyVals_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.keyVals_congr

/-- info: 'SvelteAsync.Full.Pkg08Async04.needs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.needs_eq

/-- info: 'SvelteAsync.Full.Pkg08Async04.valJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.valJ_spec

/-- info: 'SvelteAsync.Full.Pkg08Async04.Stale.needs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Stale.needs

/-- info: 'SvelteAsync.Full.Pkg08Async04.Stale.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Stale.mono

/-- info: 'SvelteAsync.Full.Pkg08Async04.foldl_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.foldl_spec

/-- info: 'SvelteAsync.Full.Pkg08Async04.included_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.included_same

/-- info: 'SvelteAsync.Full.Pkg08Async04.viewSrc_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.viewSrc_same

/-- info: 'SvelteAsync.Full.Pkg08Async04.AllValid.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.AllValid.mono

/-- info: 'SvelteAsync.Full.Pkg08Async04.valAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.valAll_spec

/-- info: 'SvelteAsync.Full.Pkg08Async04.Sames.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Sames.mem

/-- info: 'SvelteAsync.Full.Pkg08Async04.Sames.mem'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Sames.mem'

/-- info: 'SvelteAsync.Full.Pkg08Async04.Ord.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Ord.same

/-- info: 'SvelteAsync.Full.Pkg08Async04.overlap_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.overlap_false

/-- info: 'SvelteAsync.Full.Pkg08Async04.mergeInto_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.mergeInto_none

/-- info: 'SvelteAsync.Full.Pkg08Async04.mergeInto_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.mergeInto_some

/-- info: 'SvelteAsync.Full.Pkg08Async04.next_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.next_some

/-- info: 'SvelteAsync.Full.Pkg08Async04.AllValid.at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.AllValid.at

/-- info: 'SvelteAsync.Full.Pkg08Async04.Ord.at' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Ord.at

/-- info: 'SvelteAsync.Full.Pkg08Async04.Pre.evs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Pre.evs

/-- info: 'SvelteAsync.Full.Pkg08Async04.Pre.shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Pre.shown

/-- info: 'SvelteAsync.Full.Pkg08Async04.Pre.curs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Pre.curs

/-- info: 'SvelteAsync.Full.Pkg08Async04.Pre.real' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Pre.real

/-- info: 'SvelteAsync.Full.Pkg08Async04.Pre.ord' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Pre.ord

/-- info: 'SvelteAsync.Full.Pkg08Async04.Pre.clockB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Pre.clockB

/-- info: 'SvelteAsync.Full.Pkg08Async04.Pre.clockD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Pre.clockD

/-- info: 'SvelteAsync.Full.Pkg08Async04.Inv.toPre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Inv.toPre

/-- info: 'SvelteAsync.Full.Pkg08Async04.Inv.valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Inv.valid

/-- info: 'SvelteAsync.Full.Pkg08Async04.validate_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.validate_inv

/-- info: 'SvelteAsync.Full.Pkg08Async04.lookup_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.lookup_merge

/-- info: 'SvelteAsync.Full.Pkg08Async04.ord_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ord_commit

/-- info: 'SvelteAsync.Full.Pkg08Async04.ord_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ord_merge

/-- info: 'SvelteAsync.Full.Pkg08Async04.ready_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ready_iff

/-- info: 'SvelteAsync.Full.Pkg08Async04.viewSrc_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.viewSrc_alone

/-- info: 'SvelteAsync.Full.Pkg08Async04.commit_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.commit_pre

/-- info: 'SvelteAsync.Full.Pkg08Async04.settle_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.settle_inv

/-- info: 'SvelteAsync.Full.Pkg08Async04.flush_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.flush_inv

/-- info: 'SvelteAsync.Full.Pkg08Async04.stamp_lookup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.stamp_lookup

/-- info: 'SvelteAsync.Full.Pkg08Async04.batOk_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.batOk_new

/-- info: 'SvelteAsync.Full.Pkg08Async04.same_record' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.same_record

/-- info: 'SvelteAsync.Full.Pkg08Async04.sames_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.sames_map

/-- info: 'SvelteAsync.Full.Pkg08Async04.apply_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.apply_pre

/-- info: 'SvelteAsync.Full.Pkg08Async04.blank_pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.blank_pre

/-- info: 'SvelteAsync.Full.Pkg08Async04.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.reach_inv

/-- info: 'SvelteAsync.Full.Pkg08Async04.later_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.later_reach

/-- info: 'SvelteAsync.Full.Pkg08Async04.next_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.next_none

/-- info: 'SvelteAsync.Full.Pkg08Async04.next_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.next_len

/-- info: 'SvelteAsync.Full.Pkg08Async04.Sames.len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Sames.len

/-- info: 'SvelteAsync.Full.Pkg08Async04.settle_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.settle_next

/-- info: 'SvelteAsync.Full.Pkg08Async04.open_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.open_pending

/-- info: 'SvelteAsync.Full.Pkg08Async04.used_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.used_cases

/-- info: 'SvelteAsync.Full.Pkg08Async04.open_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.open_valid

/-- info: 'SvelteAsync.Full.Pkg08Async04.async_dependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.async_dependency

/-- info: 'SvelteAsync.Full.Pkg08Async04.realK_real' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.realK_real

/-- info: 'SvelteAsync.Full.Pkg08Async04.shown_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.shown_current

/-- info: 'SvelteAsync.Full.Pkg08Async04.readers_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.readers_current

/-- info: 'SvelteAsync.Full.Pkg08Async04.error_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.error_shown

/-- info: 'SvelteAsync.Full.Pkg08Async04.valB_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.valB_id

/-- info: 'SvelteAsync.Full.Pkg08Async04.valAll_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.valAll_id

/-- info: 'SvelteAsync.Full.Pkg08Async04.update_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.update_starts

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.held' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.held

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.uniqB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.uniqB

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.uniqD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.uniqD

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.same

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.commit

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.settle

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.flush

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.step

/-- info: 'SvelteAsync.Full.Pkg08Async04.step_clock' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.step_clock

/-- info: 'SvelteAsync.Full.Pkg08Async04.Track.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Track.later

/-- info: 'SvelteAsync.Full.Pkg08Async04.update_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.update_committed

/-- info: 'SvelteAsync.Full.Pkg08Async04.finished_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.finished_stable

/-- info: 'SvelteAsync.Full.Pkg08Async04.derived_rerun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.derived_rerun

/-- info: 'SvelteAsync.Full.Pkg08Async04.context_restored_rerun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.context_restored_rerun

/-- info: 'SvelteAsync.Full.Pkg08Async04.function_not_restored_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.function_not_restored_update

/-- info: 'SvelteAsync.Full.Pkg08Async04.split_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.split_nil

/-- info: 'SvelteAsync.Full.Pkg08Async04.split_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.split_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.at_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.at_nil

/-- info: 'SvelteAsync.Full.Pkg08Async04.at_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.at_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.all_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.all_nil

/-- info: 'SvelteAsync.Full.Pkg08Async04.all_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.all_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.mem_mid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.mem_mid

/-- info: 'SvelteAsync.Full.Pkg08Async04.after_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.after_nil

/-- info: 'SvelteAsync.Full.Pkg08Async04.after_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.after_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.After.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.After.append

/-- info: 'SvelteAsync.Full.Pkg08Async04.After.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.After.mono

/-- info: 'SvelteAsync.Full.Pkg08Async04.after_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.after_fresh

/-- info: 'SvelteAsync.Full.Pkg08Async04.ownBody_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ownBody_fresh

/-- info: 'SvelteAsync.Full.Pkg08Async04.calledInBody_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.calledInBody_fresh

/-- info: 'SvelteAsync.Full.Pkg08Async04.ownBody_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ownBody_nil

/-- info: 'SvelteAsync.Full.Pkg08Async04.calledInBody_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.calledInBody_nil

/-- info: 'SvelteAsync.Full.Pkg08Async04.ownBody_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.ownBody_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.calledInBody_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.calledInBody_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.inLoopBody_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.inLoopBody_iff

/-- info: 'SvelteAsync.Full.Pkg08Async04.level_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.level_other

/-- info: 'SvelteAsync.Full.Pkg08Async04.numbered_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.numbered_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.flag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.flag_iff

/-- info: 'SvelteAsync.Full.Pkg08Async04.level_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.level_lost

/-- info: 'SvelteAsync.Full.Pkg08Async04.level_wat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.level_wat

/-- info: 'SvelteAsync.Full.Pkg08Async04.for_await_covered_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.for_await_covered_body

/-- info: 'SvelteAsync.Full.Pkg08Async04.covered_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.covered_fresh

/-- info: 'SvelteAsync.Full.Pkg08Async04.covered_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.covered_nil

/-- info: 'SvelteAsync.Full.Pkg08Async04.covered_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.covered_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.Covered.past' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.Covered.past

/-- info: 'SvelteAsync.Full.Pkg08Async04.level_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.level_past

/-- info: 'SvelteAsync.Full.Pkg08Async04.level_ign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.level_ign

/-- info: 'SvelteAsync.Full.Pkg08Async04.level_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.level_body

/-- info: 'SvelteAsync.Full.Pkg08Async04.level_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.level_loop

/-- info: 'SvelteAsync.Full.Pkg08Async04.reach_later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.reach_later

/-- info: 'SvelteAsync.Full.Pkg08Async04.obtains_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.obtains_lt

/-- info: 'SvelteAsync.Full.Pkg08Async04.fresh_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.fresh_cons

/-- info: 'SvelteAsync.Full.Pkg08Async04.fresh_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.fresh_iff

/-- info: 'SvelteAsync.Full.Pkg08Async04.fresh_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.fresh_nodup

/-- info: 'SvelteAsync.Full.Pkg08Async04.waterfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.waterfall

/-- info: 'SvelteAsync.Full.Pkg08Async04.waterfall_only_timer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.waterfall_only_timer

/-- info: 'SvelteAsync.Full.Pkg08Async04.keys_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.keys_congr

/-- info: 'SvelteAsync.Full.Pkg08Async04.read_when_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.read_when_shown

/-- info: 'SvelteAsync.Full.Pkg08Async04.not_read_while_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Full.Pkg08Async04.not_read_while_pending
