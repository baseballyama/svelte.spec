/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: the axioms of every theorem of
  Pkg21StdlibMotion09*.lean (sec-annex-d-core-axioms). Only the standard axioms propext, Classical.choice
  and Quot.sound may appear.
-/
import SvelteStdlib.Pkg21StdlibMotion09Examples
import SvelteStdlib.Pkg21StdlibMotion09Audit

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.create_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.create_get

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.aborts_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.aborts_get

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.aborts_rest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.aborts_rest

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.runTask_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.runTask_cases

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.runFrame_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.runFrame_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.hrun_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.hrun_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.runFrame_ind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.runFrame_ind

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.stopped_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.stopped_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.stopped_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.stopped_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.stopped_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.stopped_forever

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.frame_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.frame_abort

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.frame_abort_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.frame_abort_callback

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.logOk_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.logOk_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.logOk_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.logOk_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.no_frame_no_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.no_frame_no_call

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.frame_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.frame_calls

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.frame_next_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.frame_next_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.begin_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.begin_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.startLog_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.startLog_starts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.startLog_task' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.startLog_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.turn

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.inv_construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.inv_construct

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.stepLog_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.stepLog_starts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.stepLog_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.stepLog_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.Fired.self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.Fired.self

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.Fired.other_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.Fired.other_some

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.inv_fired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.inv_fired

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.inv_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.inv_calls

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.inv_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.inv_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.inv_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.inv_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.set_immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.set_immediate

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.set_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.set_added

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.inv_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.inv_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.inv_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.run_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.run_cons

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.run_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.inv_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.Reach.inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.Reach.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.Reach.run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.has_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.has_cons

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.get_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.get_cons

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.get_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.get_none

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.map_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.map_put

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.get_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.get_put

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.get_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.get_spread

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.merged_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.merged_get

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.merge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.merge_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.frame_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.frame_slots

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.set_defaults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.set_defaults

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.defaults_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.defaults_kept

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_options_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_options_merge

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_defaults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_defaults

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.default_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.default_moves

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_current_readonly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_current_readonly

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_target_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_target_setter

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.Later.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.Later.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.Later.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.Later.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.Later.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.Later.ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.later_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.later_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.later_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.later_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.later_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.later_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.later_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.later_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.later_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.later_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.set_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.set_calls

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.set_proms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.set_proms

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.proms_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.proms_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.stopped_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.stopped_calls

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_stopped

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.before_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.before_turn

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.after_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.after_turn

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.waits_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.waits_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.FirstFrame.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.FirstFrame.inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.FirstFrame.go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.FirstFrame.go

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.MovedAt.task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.MovedAt.task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.later_frame_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.later_frame_moved

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_frames

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.quiet_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.quiet_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.set_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.set_target

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_set_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_set_target

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_next_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_next_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.resolved_by_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.resolved_by_end

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_end

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.idle_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.idle_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_duration_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_duration_zero

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_supersede' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_supersede

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_duration_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_duration_fn

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_interpolate_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_interpolate_option

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.alone_newest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.alone_newest

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.alone_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.alone_active

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_alone

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_defaults_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_defaults_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.advance_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.advance_both

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.callback_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.callback_both

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.turn_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.turn_both

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.frame_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.frame_both

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_delay

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.run_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.run_after

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.exW_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.exW_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.exFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.exFirst

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.superseded_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.superseded_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.superseded_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.superseded_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.superseded_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.superseded_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_started_supersedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_started_supersedes

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.LaterStarted.later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.LaterStarted.later

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.frame_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.frame_keeps

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_continues

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.before_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.before_start

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_starts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.fits_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.fits_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.fits_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.fits_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.fits_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.fits_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.num_interpolator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.num_interpolator

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.plain_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.plain_total

/-- info: 'SvelteStdlib.Pkg21StdlibMotion09.tween_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion09.tween_numbers
