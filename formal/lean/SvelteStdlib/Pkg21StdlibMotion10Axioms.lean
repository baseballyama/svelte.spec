/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-10: the axioms of every theorem of
  Pkg21StdlibMotion10*.lean (sec-annex-d-core-axioms). Only the standard axioms propext, Classical.choice
  and Quot.sound may appear.
-/
import SvelteStdlib.Pkg21StdlibMotion10Examples

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.find_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.find_mem

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.find_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.find_filter

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.find_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.find_keys

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.kept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.kept_iff

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.nullish_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.nullish_iff

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.head_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.head_kept

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.head_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.head_nullish

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.arrays_objects_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.arrays_objects_kept

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.head_arrays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.head_arrays

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.head_objects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.head_objects

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.head_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.head_cases

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.entries_arr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.entries_arr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.getInterpolator_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.getInterpolator_leaf

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.getInterpolator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.getInterpolator_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.walk_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.walk_of

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolators_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolators_none

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolators_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolators_some

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.call_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.call_mono

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.calls_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.calls_mono

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.calls_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.calls_keys

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.calls_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.calls_find

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.reached_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.reached_at

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.reached_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.reached_snoc

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.at_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.at_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.reached_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.reached_call

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.head_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.head_throws

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.rejected_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.rejected_throws

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.find_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.find_of_mem

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.size_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.size_mem

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.throws_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.throws_rejected

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_throws

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_type_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_type_mismatch

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_null

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.const_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.const_at

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_number

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_snap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_snap

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.new_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.new_ne

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.new_user' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.new_user

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_date' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_date

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.walk_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.walk_value

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_array

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_object

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.interpolate_new_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.interpolate_new_each

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.callback_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.callback_none

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.runTask_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.runTask_none

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.tween_frame_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.tween_frame_throws

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.idle_construct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.idle_construct

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.only_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.only_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.skip_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.skip_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.only_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.only_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.frames_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.frames_before

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.idle_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.idle_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.started_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.started_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.started_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.started_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.first_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.first_frame

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.tween_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.tween_throws

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.tween_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.tween_first

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.tween_snap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.tween_snap

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exSome

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exObjects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exObjects

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exArrays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exArrays

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exX

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exReached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exReached

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exRejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exRejected

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exKept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exKept

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exTween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exTween

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exTweenThrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exTweenThrows

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.set_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.set_task

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.start_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.start_shown

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.start_snap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.start_snap

/-- info: 'SvelteStdlib.Pkg21StdlibMotion10.exStartSnap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion10.exStartSnap
