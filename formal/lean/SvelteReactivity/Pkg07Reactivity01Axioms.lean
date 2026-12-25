/-
  Annex D.1, package 07-reactivity-01 (sec-reactivity-scheduling-functions): axiom audit of the theorems of
  `Pkg07Reactivity01*.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The
  checks of `Pkg07Reactivity01Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg07Reactivity01Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity01.schedule_sf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.schedule_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.foldl_schedule_sf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.foldl_schedule_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.markAll_sf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.markAll_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.markRun_sf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.markRun_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ensureBatch_sf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ensureBatch_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.addWrite_sf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.addWrite_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wr_sf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wr_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wrList_sf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wrList_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.abortE_sf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.abortE_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.startRun_sf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.startRun_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commitRun_sf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commitRun_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.create_sf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.create_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.good_sf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.good_sf

/-- info: 'SvelteReactivity.Pkg07Reactivity01.keep_vw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.keep_vw

/-- info: 'SvelteReactivity.Pkg07Reactivity01.vw_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.vw_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_vw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_vw

/-- info: 'SvelteReactivity.Pkg07Reactivity01.upToDate_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.upToDate_of

/-- info: 'SvelteReactivity.Pkg07Reactivity01.pullE_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.pullE_nil

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flush_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flush_step

/-- info: 'SvelteReactivity.Pkg07Reactivity01.nested_flush_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.nested_flush_applies

/-- info: 'SvelteReactivity.Pkg07Reactivity01.nested_flush_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.nested_flush_left

/-- info: 'SvelteReactivity.Pkg07Reactivity01.call_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.call_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity01.calls_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.calls_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity01.nested_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.nested_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity01.SameB.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.SameB.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity01.SameB.of_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.SameB.of_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity01.SameB.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.SameB.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity01.SameB.gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.SameB.gone

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ensureBatch_b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ensureBatch_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.schedule_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.schedule_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.markAll_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.markAll_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.markRun_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.markRun_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.addWrite_b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.addWrite_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wr_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wr_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wrList_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wrList_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.drainD_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.drainD_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.readE_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.readE_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.asgE_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.asgE_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.abortE_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.abortE_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.teardownE_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.teardownE_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.startRun_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.startRun_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commitRun_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commitRun_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.abruptRun_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.abruptRun_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.setRq_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.setRq_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.attach_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.attach_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.clearKids_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.clearKids_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.detach_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.detach_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.unlink_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.unlink_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.kill_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.kill_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.markDead_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.markDead_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.isDirtyE_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.isDirtyE_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.schedule_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.schedule_same

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commitRun_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commitRun_same

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_closes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_closes

/-- info: 'SvelteReactivity.Pkg07Reactivity01.HadTurn.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.HadTurn.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity01.runE_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.runE_starts

/-- info: 'SvelteReactivity.Pkg07Reactivity01.round_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.round_visits

/-- info: 'SvelteReactivity.Pkg07Reactivity01.keep_next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.keep_next

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wr_sch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wr_sch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wrList_sch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wrList_sch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.drainD_sch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.drainD_sch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.readE_sch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.readE_sch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ensureBatch_open' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ensureBatch_open

/-- info: 'SvelteReactivity.Pkg07Reactivity01.asgE_sch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.asgE_sch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.norm_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.norm_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity01.norm_sch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.norm_sch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ensureBatch_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ensureBatch_same

/-- info: 'SvelteReactivity.Pkg07Reactivity01.norm_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.norm_same

/-- info: 'SvelteReactivity.Pkg07Reactivity01.norm_b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.norm_b

/-- info: 'SvelteReactivity.Pkg07Reactivity01.still_or_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.still_or_gone

/-- info: 'SvelteReactivity.Pkg07Reactivity01.still_not_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.still_not_gone

/-- info: 'SvelteReactivity.Pkg07Reactivity01.sameBatch_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.sameBatch_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity01.sameBatch_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.sameBatch_closed

/-- info: 'SvelteReactivity.Pkg07Reactivity01.mop_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.mop_keep

/-- info: 'SvelteReactivity.Pkg07Reactivity01.unwind_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.unwind_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity01.mop_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.mop_eff

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settle_flush' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settle_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity01.mop_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.mop_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Fwd.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Fwd.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Fwd.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Fwd.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Step.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Step.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Step.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Step.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity01.fwd_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.fwd_aux

/-- info: 'SvelteReactivity.Pkg07Reactivity01.mem_owners' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.mem_owners

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Jobs.tick' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Jobs.tick

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Jobs.batch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Jobs.batch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settleP_pend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settleP_pend

/-- info: 'SvelteReactivity.Pkg07Reactivity01.set_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.set_done

/-- info: 'SvelteReactivity.Pkg07Reactivity01.closeSettled_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.closeSettled_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commit_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Ok.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Ok.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commit_ok'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commit_ok'

/-- info: 'SvelteReactivity.Pkg07Reactivity01.inv_sync' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.inv_sync

/-- info: 'SvelteReactivity.Pkg07Reactivity01.step_sync' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.step_sync

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_gone

/-- info: 'SvelteReactivity.Pkg07Reactivity01.pend_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.pend_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity01.side_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.side_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.tickW_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.tickW_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settledW_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settledW_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.thenW_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.thenW_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.requeue_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.requeue_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushCall_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushCall_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushArg_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushArg_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.exec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.exec_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.report_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.report_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.task_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.task_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settle_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settle_own

/-- info: 'SvelteReactivity.Pkg07Reactivity01.tail_owners' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.tail_owners

/-- info: 'SvelteReactivity.Pkg07Reactivity01.tail_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.tail_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity01.microtask_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.microtask_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.microtask_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.microtask_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity01.microtasks_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.microtasks_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity01.count_eraseIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.count_eraseIdx

/-- info: 'SvelteReactivity.Pkg07Reactivity01.frame_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.frame_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.reach_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity01.dirty_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.dirty_pending

/-- info: 'SvelteReactivity.Pkg07Reactivity01.clean_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.clean_of

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_res' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_res

/-- info: 'SvelteReactivity.Pkg07Reactivity01.firstRound_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.firstRound_of_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_applies

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushSync_idle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushSync_idle

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushSync_nothing_scheduled' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushSync_nothing_scheduled

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushSync_falsy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushSync_falsy

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushSync_not_callable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushSync_not_callable

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushSync_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushSync_callback

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushSync_returns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushSync_returns

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushSync_callback_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushSync_callback_throws

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Runs.reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Runs.reach

/-- info: 'SvelteReactivity.Pkg07Reactivity01.runs_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.runs_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity01.microtasks_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.microtasks_queue

/-- info: 'SvelteReactivity.Pkg07Reactivity01.microtasks_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.microtasks_add

/-- info: 'SvelteReactivity.Pkg07Reactivity01.microtasks_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.microtasks_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.write_queues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.write_queues

/-- info: 'SvelteReactivity.Pkg07Reactivity01.report_m' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.report_m

/-- info: 'SvelteReactivity.Pkg07Reactivity01.no_run_before_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.no_run_before_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity01.batch_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.batch_queued

/-- info: 'SvelteReactivity.Pkg07Reactivity01.batch_flushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.batch_flushed

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flush_before_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flush_before_later

/-- info: 'SvelteReactivity.Pkg07Reactivity01.await_resumes_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.await_resumes_after_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity01.TimersGrow.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.TimersGrow.of_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity01.TimersGrow.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.TimersGrow.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settleP_timers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settleP_timers

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commit_timers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commit_timers

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_timers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_timers

/-- info: 'SvelteReactivity.Pkg07Reactivity01.requeue_timers' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.requeue_timers

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushCall_timers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushCall_timers

/-- info: 'SvelteReactivity.Pkg07Reactivity01.exec_timers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.exec_timers

/-- info: 'SvelteReactivity.Pkg07Reactivity01.task_timers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.task_timers

/-- info: 'SvelteReactivity.Pkg07Reactivity01.microtask_timers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.microtask_timers

/-- info: 'SvelteReactivity.Pkg07Reactivity01.tick_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.tick_after_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity01.tick_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.tick_settles

/-- info: 'SvelteReactivity.Pkg07Reactivity01.tick_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.tick_idle

/-- info: 'SvelteReactivity.Pkg07Reactivity01.tick_idle_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.tick_idle_async

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settled_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settled_after_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity01.sched_visited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.sched_visited

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settled_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settled_resolves

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settled_by_microtask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settled_by_microtask

/-- info: 'SvelteReactivity.Pkg07Reactivity01.write_runs_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.write_runs_nothing

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Rec.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Rec.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Rec.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Rec.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Rec.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Rec.of

/-- info: 'SvelteReactivity.Pkg07Reactivity01.foldl_bws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.foldl_bws

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wr_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wr_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wrList_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wrList_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity01.drainD_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.drainD_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity01.readE_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.readE_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity01.asgE_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.asgE_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Burst.op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Burst.op

/-- info: 'SvelteReactivity.Pkg07Reactivity01.burst_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.burst_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity01.burst_one_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.burst_one_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_nwc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_nwc

/-- info: 'SvelteReactivity.Pkg07Reactivity01.startRun_nwc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.startRun_nwc

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_sval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_sval

/-- info: 'SvelteReactivity.Pkg07Reactivity01.endOp_ri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.endOp_ri

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ric_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ric_go

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_ri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_ri

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushCall_ri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushCall_ri

/-- info: 'SvelteReactivity.Pkg07Reactivity01.exec_ri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.exec_ri

/-- info: 'SvelteReactivity.Pkg07Reactivity01.reach_ri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.reach_ri

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_once

/-- info: 'SvelteReactivity.Pkg07Reactivity01.read_after_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.read_after_write

/-- info: 'SvelteReactivity.Pkg07Reactivity01.read_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.read_fresh

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Cmd.drain_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Cmd.drain_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Cmd.rest_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Cmd.rest_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity01.VS.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.VS.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity01.vr_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.vr_nil

/-- info: 'SvelteReactivity.Pkg07Reactivity01.VS.vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.VS.vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.vs_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.vs_self

/-- info: 'SvelteReactivity.Pkg07Reactivity01.vs_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.vs_same

/-- info: 'SvelteReactivity.Pkg07Reactivity01.vs_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.vs_refl

/-- info: 'SvelteReactivity.Pkg07Reactivity01.vs_oset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.vs_oset

/-- info: 'SvelteReactivity.Pkg07Reactivity01.schedule_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.schedule_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ensureBatch_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ensureBatch_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.addWrite_acc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.addWrite_acc

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wr_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wr_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wrList_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wrList_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.drainD_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.drainD_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.readE_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.readE_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ovr_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ovr_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.asgE_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.asgE_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.checkDepsE_vs'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.checkDepsE_vs'

/-- info: 'SvelteReactivity.Pkg07Reactivity01.isDirtyE_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.isDirtyE_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.abortE_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.abortE_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.teardownE_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.teardownE_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.startRun_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.startRun_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.setRq_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.setRq_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.attach_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.attach_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.clearKids_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.clearKids_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.detach_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.detach_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.markDead_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.markDead_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.create_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.create_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.passW_acc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.passW_acc

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commitRun_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commitRun_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.abruptRun_vi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.abruptRun_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.upToDate_values' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.upToDate_values

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settle_vi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settle_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.effOp_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.effOp_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushCall_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushCall_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.exec_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.exec_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.reach_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.reach_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity01.clean_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.clean_values

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_values

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Cs.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Cs.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Cs.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Cs.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Cs.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Cs.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Cs.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Cs.same

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ends_of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ends_of_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity01.abruptRun_cs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.abruptRun_cs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commitRun_cs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commitRun_cs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.startRun_cs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.startRun_cs

/-- info: 'SvelteReactivity.Pkg07Reactivity01.destroy_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.destroy_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity01.exec_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.exec_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity01.runE_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.runE_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity01.round_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.round_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flush_ends_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flush_ends_base

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flush_ends_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flush_ends_step

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flush_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flush_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_returns

/-- info: 'SvelteReactivity.Pkg07Reactivity01.tick_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.tick_resolves

/-- info: 'SvelteReactivity.Pkg07Reactivity01.settled_resolves_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.settled_resolves_undefined

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushSync_first_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushSync_first_throws

/-- info: 'SvelteReactivity.Pkg07Reactivity01.NoWritesF.flat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.NoWritesF.flat

/-- info: 'SvelteReactivity.Pkg07Reactivity01.NoWritesF.flatN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.NoWritesF.flatN

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Ord.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Ord.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Ord.pop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Ord.pop

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Ord.create' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Ord.create

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Ord.schedule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Ord.schedule

/-- info: 'SvelteReactivity.Pkg07Reactivity01.Ord.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.Ord.start

/-- info: 'SvelteReactivity.Pkg07Reactivity01.commitRun_ord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.commitRun_ord

/-- info: 'SvelteReactivity.Pkg07Reactivity01.abruptRun_ord' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.abruptRun_ord

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_destroy_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_destroy_sched

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_kids_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_kids_sched

/-- info: 'SvelteReactivity.Pkg07Reactivity01.attach_sched' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.attach_sched

/-- info: 'SvelteReactivity.Pkg07Reactivity01.go_oncef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.go_oncef

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_pres' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_pres

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushCall_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushCall_pres

/-- info: 'SvelteReactivity.Pkg07Reactivity01.exec_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.exec_pres

/-- info: 'SvelteReactivity.Pkg07Reactivity01.reach_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.reach_pres

/-- info: 'SvelteReactivity.Pkg07Reactivity01.foldl_schedule_sn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.foldl_schedule_sn

/-- info: 'SvelteReactivity.Pkg07Reactivity01.affected_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.affected_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity01.ensureBatch_sn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.ensureBatch_sn

/-- info: 'SvelteReactivity.Pkg07Reactivity01.wr_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.wr_sn

/-- info: 'SvelteReactivity.Pkg07Reactivity01.drainD_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.drainD_sn

/-- info: 'SvelteReactivity.Pkg07Reactivity01.asgE_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.asgE_sn

/-- info: 'SvelteReactivity.Pkg07Reactivity01.RF.ord' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.RF.ord

/-- info: 'SvelteReactivity.Pkg07Reactivity01.rf_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.rf_go

/-- info: 'SvelteReactivity.Pkg07Reactivity01.rf_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.rf_pres

/-- info: 'SvelteReactivity.Pkg07Reactivity01.flushNow_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity01.flushNow_at_most_once
