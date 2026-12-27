/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the axioms of every theorem of
  Pkg21StdlibMotion11*.lean (sec-annex-d-core-axioms). Only the standard axioms propext, Classical.choice
  and Quot.sound may appear.
-/
import SvelteStdlib.Pkg21StdlibMotion11Examples
import SvelteStdlib.Pkg21StdlibMotion11TweenedAudit
import SvelteStdlib.Pkg21StdlibMotion11Audit

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.good_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.good_new

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Good.name' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Good.name

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Good.inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Good.inj

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.notify_users' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.notify_users

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.deliver_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.deliver_all

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.run_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.run_nil

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.run_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.run_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.filterMap_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.filterMap_calls

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.filter_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.filter_one

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.write_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.write_spec

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.subscribe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.subscribe_spec

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.unsubscribe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.unsubscribe_spec

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.changes_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.changes_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Fed.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Fed.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Fed.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Fed.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Fed.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Fed.write

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.live_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.live_lt

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Fed.subscribe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Fed.subscribe

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Fed.unsubscribe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Fed.unsubscribe

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.set_immediate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.set_immediate_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.soften_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.soften_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.set_moving_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.set_moving_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.set_start_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.set_start_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.foldl_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.foldl_job

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.microtasks_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.microtasks_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.inv_construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.inv_construct

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.write_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.write_value

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.runTasks_inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.runTasks_inactive

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.frame_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.frame_idle

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.frame_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.frame_moving

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.frame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.frame_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.modify_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.modify_off

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.inv_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.inv_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.inv_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.inv_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.micro_proms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.micro_proms

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.inv_micro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.inv_micro

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.inv_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.run_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.run_cons

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.run_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.inv_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Reach.inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.Reach.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.Reach.run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.other_sets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.other_sets

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.step_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.step_cases

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.set_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.set_keeps

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.soften_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.soften_params

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_set_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_set_options

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.not_safeNotEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.not_safeNotEqual

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.step_fed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.step_fed

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_store

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.before_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.before_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.history_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.history_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.frame_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.frame_is

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.get_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.get_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.get_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.get_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.assigns_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.assigns_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_params

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.resting_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.resting_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.fulfilled_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.fulfilled_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.fulfilled_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.fulfilled_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_immediate

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.im_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.im_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.im_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.im_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_soft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_soft

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.set_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.set_asked

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.other_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.other_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.other_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.other_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.set_tgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.set_tgt

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_update

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.stale_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.stale_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.stale_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.stale_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.stops_by_settling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.stops_by_settling

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_promise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_promise

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.stepV_not_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.stepV_not_nullish

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.same_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.same_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_like_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_like_class

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.callback_tween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.callback_tween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.callback_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.callback_out

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.aborts_tween' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.aborts_tween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.runTask_tween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.runTask_tween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.runTask_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.runTask_out

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.runFrame_tween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.runFrame_tween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.frame_tween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.frame_tween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.set_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.set_nullish

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.set_tween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.set_tween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.inv_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.inv_put

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.other_sets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.other_sets

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.step_tween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.step_tween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.inv_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.run_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.run_cons

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.run_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.inv_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.Reach.inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.Reach.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.Reach.run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.run_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.run_one

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.later_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.later_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.proms_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.proms_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tween_frame_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tween_frame_op

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.waits_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.waits_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.resolved_by_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.resolved_by_end

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.promise_tween' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.promise_tween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.set_eqs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.set_eqs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.not_safeNotEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.not_safeNotEqual

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.write_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.getLastD_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.getLastD_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.Wrote.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.Wrote.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.Wrote.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.Wrote.same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.Wrote.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.Wrote.one

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.frame_wrote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.frame_wrote

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.step_wrote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.step_wrote

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.out_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.out_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.out_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.out_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_store

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.defaults_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.defaults_kept

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_options

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.set_movement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.set_movement

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.inv_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.inv_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.frame_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.frame_facts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.FirstFrame.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.FirstFrame.inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.FirstFrame.go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.FirstFrame.go

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_frames

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.idle_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.idle_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.stopped_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.stopped_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_immediate

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.set_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.set_asked

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.other_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.other_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_update

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_promise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_promise

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_supersede' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_supersede

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.run_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.run_after

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.exMoving_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.exMoving_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.run_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.run_after

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.exW_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.exW_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.exFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.exFirst

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.step_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.step_sets

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_continues

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_started_supersedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_started_supersedes

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_numbers

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_soft_immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_soft_immediate

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.recovered_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.recovered_one

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_step_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_step_plain

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11.spring_update_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11.spring_update_new

/-- info: 'SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_update_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_update_new
