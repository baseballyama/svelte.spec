/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-05: the axioms of every theorem of
  Pkg20StdlibReactivity05*.lean (sec-annex-d-core-axioms). Only the standard axioms propext,
  Classical.choice and Quot.sound may appear.
-/

import SvelteStdlib.Pkg20StdlibReactivity05Examples

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.run_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.run_append

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.run_time' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.run_time

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.seq_congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.seq_congr

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.exact_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.exact_aux

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.notified_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.notified_exact

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.callDiffers_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.callDiffers_iff

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.changed_callDiffers' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.changed_callDiffers

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.callDiffers_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.callDiffers_snoc

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.evals_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.evals_reads

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.notified_read_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.notified_read_between

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.refresh_twice' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.refresh_twice

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.notified_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.notified_reads

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.refresh_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.refresh_reads

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.run_reads_tver' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.run_reads_tver

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.run_reads_cell' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.run_reads_cell

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.run_reads_time' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.run_reads_time

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.ders_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.ders_val

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.adv_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.adv_nil

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.adv_adv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.adv_adv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.DInv.adv' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.DInv.adv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.DInv.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.DInv.good

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.callFlat_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.callFlat_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.callNo_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.callNo_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.ownsIt_fixed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.ownsIt_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.RecOk.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.RecOk.mono

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.hostRes_target' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.hostRes_target

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.refresh_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.refresh_fresh

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.readM_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.readM_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.first_prim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.first_prim

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.doRead_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.doRead_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.doReads_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.doReads_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.isDirty_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.isDirty_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.tver_changed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.tver_changed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.timeOf_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.timeOf_same

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.rec_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.rec_exact

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.rec_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.rec_fresh

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.Due.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.Due.reads

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.flushOne_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.flushOne_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.flushAll_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.flushAll_fixed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.RxOk.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.RxOk.mono

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.flushAll_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.flushAll_mem

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.stepW_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.stepW_inv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.runW_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.runW_inv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.construct_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.construct_ok

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.prog_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.prog_inv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.callFlat_alive' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.callFlat_alive

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.callNo_alive' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.callNo_alive

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.constructor_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.constructor_reads

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.rerun_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.rerun_exact

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.recChanged_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.recChanged_between

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.rerun_read_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.rerun_read_between

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.shared_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.shared_fresh

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.shared_not_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.shared_not_inert

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.shared_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.shared_call

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.coercion_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.coercion_result

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.coercion_rerun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.coercion_rerun

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.setter_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.setter_returns

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.V.seq_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.V.seq_iff

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.tableHost_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.tableHost_laws

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.exHost_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.exHost_laws

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.written_destroyed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.written_destroyed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.written_created_in_derived' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.written_created_in_derived

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.read_between_example' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.read_between_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.lastRun_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.lastRun_snoc

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.flushOne_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.flushOne_none

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.flushAll_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.flushAll_none

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.stepW_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.stepW_obs

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.runW_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.runW_obs

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.prog_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.prog_obs

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.obs_rx' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.obs_rx

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.shared_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.shared_observed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.call_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.call_observed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.setter_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.setter_observed

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.called_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.called_mem

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.doRead_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.doRead_calls

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.callDiffers_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.callDiffers_append

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.callDiffers_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.callDiffers_reads

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.timeOf_reads' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.timeOf_reads

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.tailCall_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.tailCall_cons

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.quiet_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.quiet_tail

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.recChanged_since' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.recChanged_since

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity05.read_between_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity05.read_between_observed
