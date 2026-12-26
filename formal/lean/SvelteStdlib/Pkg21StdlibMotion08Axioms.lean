/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-08: the axioms of every theorem of
  Pkg21StdlibMotion08*.lean (sec-annex-d-core-axioms). Only the standard axioms propext, Classical.choice
  and Quot.sound may appear.
-/
import SvelteStdlib.Pkg21StdlibMotion08Examples

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.eraseL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.eraseL_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.eraseO_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.eraseO_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.idx?_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.idx?_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.key?_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.key?_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.getD_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.getD_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.nullish_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.nullish_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.undef_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.undef_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.isUndef_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.isUndef_iff

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.leafR_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.leafR_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRA_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRA_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRO_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRO_erase

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.st_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.st_of

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.construct_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.construct_st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.instant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.instant_iff

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.set_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.set_st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.springFrame_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.springFrame_st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.runTask_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.runTask_st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.runTasks_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.runTasks_st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.frame_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.frame_st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepW_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepW_st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.runW_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.runW_st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.Reach.st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.Reach.st

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.Reach.inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.frameW_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.frameW_idle

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.frameW_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.frameW_moving

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.lookup_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.lookup_cons

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.lookup_mem

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.ok_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.ok_map

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRA_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRA_get

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRO_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRO_get

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_arr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_obj

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_sub

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_walk

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.Caused.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.Caused.sub

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.outcome_map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.outcome_map

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.leafR_cause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.leafR_cause

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_cause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_cause

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRA_cause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRA_cause

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRO_cause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRO_cause

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_invalid

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_mismatch

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_settles_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_settles_iff

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_settled

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRA_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRA_settled

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRO_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRO_settled

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepR_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepR_ids

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRA_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRA_ids

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.stepRO_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.stepRO_ids

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.Id.old_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.Id.old_mono

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.Ref.old_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.Ref.old_mono

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.set_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.set_values

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.keep_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.keep_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.Reach.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.Reach.keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.made_new' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.made_new

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.rest_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.rest_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.rest_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.rest_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.set_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.set_undefined

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.spring_undefined_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.spring_undefined_current

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.spring_undefined_current_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.spring_undefined_current_target

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.frame_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.frame_result

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.component_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.component_of

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.spring_compound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.spring_compound

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.spring_settle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.spring_settle_iff

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.spring_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.spring_settle

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.spring_date' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.spring_date

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.spring_invalid_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.spring_invalid_type

/-- info: 'SvelteStdlib.Pkg21StdlibMotion08.ok_exValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion08.ok_exValue
