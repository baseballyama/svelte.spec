/-
  Annex D.6 (SvelteRender): axiom audit of the package 14-element-directives-07, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg14ElementDirectives07*.lean` is listed here, in file order.
-/

import SvelteRender.Pkg14ElementDirectives07Examples

/-- info: 'SvelteRender.Pkg14ElementDirectives07.callClean_evs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.callClean_evs

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evalTag_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evalTag_spec

/-- info: 'SvelteRender.Pkg14ElementDirectives07.runTag_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.runTag_spec

/-- info: 'SvelteRender.Pkg14ElementDirectives07.proj_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.proj_append

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evsOf_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evsOf_append

/-- info: 'SvelteRender.Pkg14ElementDirectives07.proj_mark_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.proj_mark_same

/-- info: 'SvelteRender.Pkg14ElementDirectives07.proj_mark_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.proj_mark_other

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evsOf_mark_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evsOf_mark_same

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evsOf_mark_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evsOf_mark_other

/-- info: 'SvelteRender.Pkg14ElementDirectives07.at_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.at_add

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.remove_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.remove_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_keep

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_keep

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evalAll_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evalAll_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.flush_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.flush_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.mountPage_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.mountPage_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.step_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.step_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.steps_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.steps_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.run_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.run_at

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_phase

/-- info: 'SvelteRender.Pkg14ElementDirectives07.remove_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.remove_phase

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_cases

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_phase

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_not_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_not_fine

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_cons

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_split

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Same.mark' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Same.mark

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_same

/-- info: 'SvelteRender.Pkg14ElementDirectives07.add_atts_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.add_atts_other

/-- info: 'SvelteRender.Pkg14ElementDirectives07.add_proj_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.add_proj_other

/-- info: 'SvelteRender.Pkg14ElementDirectives07.add_atts_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.add_atts_same

/-- info: 'SvelteRender.Pkg14ElementDirectives07.add_proj_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.add_proj_same

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_fine_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_fine_other

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_fine

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_other

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_exact

/-- info: 'SvelteRender.Pkg14ElementDirectives07.mem_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.mem_all

/-- info: 'SvelteRender.Pkg14ElementDirectives07.all_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.all_nodup

/-- info: 'SvelteRender.Pkg14ElementDirectives07.remove_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.remove_exact

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_length

/-- info: 'SvelteRender.Pkg14ElementDirectives07.remove_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.remove_tidy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_tidy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_tidy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.shown_ne' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.shown_ne

/-- info: 'SvelteRender.Pkg14ElementDirectives07.create_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.create_phase

/-- info: 'SvelteRender.Pkg14ElementDirectives07.create_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.create_tidy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.mountPage_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.mountPage_tidy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.step_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.step_tidy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.steps_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.steps_closed

/-- info: 'SvelteRender.Pkg14ElementDirectives07.run_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.run_closed

/-- info: 'SvelteRender.Pkg14ElementDirectives07.range_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.range_split

/-- info: 'SvelteRender.Pkg14ElementDirectives07.flush_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.flush_reached

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Late.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Late.append

/-- info: 'SvelteRender.Pkg14ElementDirectives07.late_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.late_nil

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_late

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_late

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_late

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_tag

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_settled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_failed

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_length

/-- info: 'SvelteRender.Pkg14ElementDirectives07.flush_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.flush_settled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evalAll_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evalAll_settled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.change_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.change_flush

/-- info: 'SvelteRender.Pkg14ElementDirectives07.change_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.change_failed

/-- info: 'SvelteRender.Pkg14ElementDirectives07.step_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.step_settled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.run_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.run_settled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Runs.append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Runs.append

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Runs.split' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Runs.split

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Runs.det' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Runs.det

/-- info: 'SvelteRender.Pkg14ElementDirectives07.runs_clean' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.runs_clean

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Runs.open_next' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Runs.open_next

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Runs.closed_next' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Runs.closed_next

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Runs.open_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Runs.open_last

/-- info: 'SvelteRender.Pkg14ElementDirectives07.runs_rules' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.runs_rules

/-- info: 'SvelteRender.Pkg14ElementDirectives07.mount_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.mount_flush

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evalTag_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evalTag_first

/-- info: 'SvelteRender.Pkg14ElementDirectives07.create_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.create_tag

/-- info: 'SvelteRender.Pkg14ElementDirectives07.host_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.host_dom

/-- info: 'SvelteRender.Pkg14ElementDirectives07.runTag_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.runTag_fresh

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_call

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_call_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_call_all

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_spec

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_call_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_call_throws

/-- info: 'SvelteRender.Pkg14ElementDirectives07.runTag_not_callable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.runTag_not_callable

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_not_callable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_not_callable

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_not_callable_mount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_not_callable_mount

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_result' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_result

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_cleanup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_cleanup

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_cleanup_destroy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_cleanup_destroy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.destroy_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.destroy_steps

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_cleanup_throws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_cleanup_throws

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_err

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_cleanup_throws_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_cleanup_throws_boundary

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_cleanup_throws_destroy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_cleanup_throws_destroy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_return_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_return_ignored

/-- info: 'SvelteRender.Pkg14ElementDirectives07.lastEval_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.lastEval_append

/-- info: 'SvelteRender.Pkg14ElementDirectives07.lastEval_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.lastEval_eval

/-- info: 'SvelteRender.Pkg14ElementDirectives07.cleanEvs_evals' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.cleanEvs_evals

/-- info: 'SvelteRender.Pkg14ElementDirectives07.lastEval_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.lastEval_mem

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Known.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Known.extend

/-- info: 'SvelteRender.Pkg14ElementDirectives07.no_eval_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.no_eval_split

/-- info: 'SvelteRender.Pkg14ElementDirectives07.no_call_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.no_call_clean

/-- info: 'SvelteRender.Pkg14ElementDirectives07.known_rules' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.known_rules

/-- info: 'SvelteRender.Pkg14ElementDirectives07.retAfterCall_rules' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.retAfterCall_rules

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_falsy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_falsy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_falsy_no_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_falsy_no_error

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_to_falsy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_to_falsy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_same

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.remove_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.remove_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_unclean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_unclean

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.step_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.step_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.steps_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.steps_handled

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_gen

/-- info: 'SvelteRender.Pkg14ElementDirectives07.clean_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.clean_fine

/-- info: 'SvelteRender.Pkg14ElementDirectives07.mark_alone' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.mark_alone

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_clean

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_kept

/-- info: 'SvelteRender.Pkg14ElementDirectives07.remove_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.remove_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives07.step_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.step_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives07.steps_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.steps_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives07.mount_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.mount_sim

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_multiple

/-- info: 'SvelteRender.Pkg14ElementDirectives07.steps_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.steps_append

/-- info: 'SvelteRender.Pkg14ElementDirectives07.opsOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.opsOf_append

/-- info: 'SvelteRender.Pkg14ElementDirectives07.runWrites_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.runWrites_snoc

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_legacy

/-- info: 'SvelteRender.Pkg14ElementDirectives07.legacy_notifies' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.legacy_notifies

/-- info: 'SvelteRender.Pkg14ElementDirectives07.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.lookup_mem

/-- info: 'SvelteRender.Pkg14ElementDirectives07.notifies_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.notifies_plain

/-- info: 'SvelteRender.Pkg14ElementDirectives07.changed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.changed_plain

/-- info: 'SvelteRender.Pkg14ElementDirectives07.assign_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.assign_all

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_sc

/-- info: 'SvelteRender.Pkg14ElementDirectives07.remove_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.remove_sc

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_sc

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_sc

/-- info: 'SvelteRender.Pkg14ElementDirectives07.step_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.step_sc

/-- info: 'SvelteRender.Pkg14ElementDirectives07.mountPage_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.mountPage_sc

/-- info: 'SvelteRender.Pkg14ElementDirectives07.opsOf_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.opsOf_modes

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_modes

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evalTag_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evalTag_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives07.runTag_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.runTag_ok

/-- info: 'SvelteRender.Pkg14ElementDirectives07.change_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.change_fine

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_change_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_change_exact

/-- info: 'SvelteRender.Pkg14ElementDirectives07.add_exprs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.add_exprs

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_exprs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_exprs

/-- info: 'SvelteRender.Pkg14ElementDirectives07.remove_exprs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.remove_exprs

/-- info: 'SvelteRender.Pkg14ElementDirectives07.fail_exprs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.fail_exprs

/-- info: 'SvelteRender.Pkg14ElementDirectives07.runTag_expr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.runTag_expr

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evalTag_expr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evalTag_expr

/-- info: 'SvelteRender.Pkg14ElementDirectives07.pass_exprs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.pass_exprs

/-- info: 'SvelteRender.Pkg14ElementDirectives07.step_exprs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.step_exprs

/-- info: 'SvelteRender.Pkg14ElementDirectives07.run_exprs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.run_exprs

/-- info: 'SvelteRender.Pkg14ElementDirectives07.run_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.run_expr

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_legacy_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_legacy_change

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_not_callable_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_not_callable_change

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_independent

/-- info: 'SvelteRender.Pkg14ElementDirectives07.evalAll_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.evalAll_bare

/-- info: 'SvelteRender.Pkg14ElementDirectives07.flush_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.flush_bare

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_falsy_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_falsy_mount

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_falsy_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_falsy_change

/-- info: 'SvelteRender.Pkg14ElementDirectives07.tearAll_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.tearAll_reaches

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attach_cleanup_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attach_cleanup_remove

/-- info: 'SvelteRender.Pkg14ElementDirectives07.attachLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.attachLaws

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Examples.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Examples.reached

/-- info: 'SvelteRender.Pkg14ElementDirectives07.Examples.reached_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives07.Examples.reached_first
