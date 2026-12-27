/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: the axioms of every theorem of the package.
  See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Pkg21StdlibMotion12React
import SvelteStdlib.Pkg21StdlibMotion12Unsafe
import SvelteStdlib.Pkg21StdlibMotion12Of
import SvelteStdlib.Pkg21StdlibMotion12Derived
import SvelteStdlib.Pkg21StdlibMotion12Server
import SvelteStdlib.Pkg21StdlibMotion12Expr
import SvelteStdlib.Pkg21StdlibMotion12Examples

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_ret

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_throw

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_zero

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_rd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_rd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.rd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.rd_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.no_eager' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.no_eager

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_asg_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_asg_unsafe

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_asg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_asg

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.asg_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.asg_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.bind_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.bind_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Mem.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Mem.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Mem.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Mem.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.record_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.record_mem

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.NoInspect.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.NoInspect.of

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.check_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.check_congr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Mem.check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Mem.check

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Mem.quiet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Mem.quiet

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Wrote.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Wrote.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Wrote.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Wrote.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Mem.wrote' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Mem.wrote

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Wrote.check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Wrote.check

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Wrote.quiet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Wrote.quiet

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.taken_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.taken_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.wr_sval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.wr_sval

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.wrote_sval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.wrote_sval

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.wrote_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.wrote_rest

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.wrote_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.wrote_steps

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.record_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.record_steps

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Acc.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Acc.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.record_acc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.record_acc

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.wrote_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.wrote_acc

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.recordAll_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.recordAll_mem

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.recordAll_acc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.recordAll_acc

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_readAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_readAll

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.readAll_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.readAll_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.readAll_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.readAll_bind

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.bind_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.bind_error

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.TRef.Ok.apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.TRef.Ok.apart

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.TRef.Ok.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.TRef.Ok.of

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.SRef.Ok.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.SRef.Ok.of

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.setState_wrote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.setState_wrote

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.taken_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.taken_plain

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.setState_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.setState_to

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.setState_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.setState_acc

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.setState_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.setState_steps

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_setCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_setCode

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.setCode_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.setCode_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exec_setCode_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exec_setCode_unsafe

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.springSet_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.springSet_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tweenSet_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tweenSet_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.SetTo.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.SetTo.mem

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.springSet_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.springSet_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tweenSet_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tweenSet_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.springSet_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.springSet_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tweenSet_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tweenSet_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.set_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.set_params

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_class

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_class

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.steps_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.steps_log

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.steps_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.steps_ns

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.TRef.By.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.TRef.By.later

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.SRef.By.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.SRef.By.later

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.beginD_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.beginD_inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.foreign_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.foreign_check

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.own_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.own_check

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.eval_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.eval_error

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.read_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.read_error

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_set_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_set_unsafe

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_set_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_set_unsafe

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_assign_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_assign_unsafe

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_assign_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_assign_unsafe

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.newSrc_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.newSrc_facts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.newSrcs_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.newSrcs_facts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.newSpring_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.newSpring_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.newTween_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.newTween_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_set_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_set_inner

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_set_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_set_inner

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_set_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_set_outside

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_set_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_set_outside

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Same.of_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Same.of_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Same.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Same.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.same_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.same_set

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.drop_rest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.drop_rest

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.settle_rest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.settle_rest

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_new

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_one

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_val

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_wv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_wv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.later_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.later_val

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.later_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.later_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ns0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ns0

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ns1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ns1

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.go_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.go_keeps

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_any

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ran_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ran_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ran_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ran_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ran_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ran_go

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ran_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ran_out

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ran_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ran_act

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ran_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ran_acts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.last_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.last_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.acts_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.acts_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.act_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.act_later

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.acts_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.acts_later

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.act_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.act_nil

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.acts_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.acts_nil

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.reach_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.reach_nil

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.reach_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.reach_acts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.reach_inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.waits_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.waits_step

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.later_watch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.later_watch

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.changed_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.changed_reruns

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.starts_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.starts_live

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.dead_never_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.dead_never_runs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.under_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.under_below

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.kill_under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.kill_under

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_own

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.later_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.later_own

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.get_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.get_depends

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_get_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_get_depends

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_get_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_get_depends

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.recordAll_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.recordAll_fresh

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.endE_deps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.endE_deps

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.run_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.run_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.read_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.read_current

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.step_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.step_eff

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.later_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.later_eff

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.text_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.text_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.text_after' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.text_after

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tag_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tag_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tag_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tag_shows

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.frame_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.frame_template

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_template

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_template

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.springOfFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.springOfFn_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tweenOfFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tweenOfFn_eq

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.set_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.set_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.quiet_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.quiet_before

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.of_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.of_last

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.of_current

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.of_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.of_reruns

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.of_ends

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.shape_ae' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.shape_ae

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.mkEff_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.mkEff_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.first_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.first_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.newSpring_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.newSpring_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.newTween_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.newTween_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.of_call

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_of_call

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_of_call

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.arrive_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.arrive_throw

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.arrive_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.arrive_ret

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.arrive_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.arrive_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.taken_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.taken_self

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.first_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.first_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_of_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_of_initial

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_of_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_of_initial

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.ofEff_reads' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.ofEff_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.of_current_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.of_current_derived

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.assigned_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.assigned_ns

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.assigned_sval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.assigned_sval

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.srv_rd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.srv_rd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.srv_asg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.srv_asg

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.srv_readAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.srv_readAll

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.asg_bind' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.asg_bind

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.bind_ret' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.bind_ret

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.srv_setCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.srv_setCode

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_set_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_set_then

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_set_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_set_server

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_set_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_set_server

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_assign_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_assign_server

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_assign_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_assign_server

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_instant_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_instant_server

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.s0_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.s0_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.s1_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.s1_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.s2_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.s2_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.fn2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.fn2

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.fn1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.fn1

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.s2_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.s2_flush

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.ne_of_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.ne_of_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.S_apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.S_apart

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.s2_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.s2_quiet

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_S

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_T

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_t

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_quiet

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.q0_own

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.code_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.code_bind

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.expr_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.expr_congr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.code_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.code_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.expr_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.expr_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.expr_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.expr_shows

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.expr_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.expr_template

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.condExpr_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.condExpr_open

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.of_current_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.of_current_expr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_set_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_set_untracked

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.tween_set_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.tween_set_untracked

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_assign_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_assign_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_assign_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_assign_untracked

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.spring_assign_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.spring_assign_outside

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.exprEff_reads' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.exprEff_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.expr_current_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.expr_current_derived

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.c0_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.c0_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion12.Examples.c1_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg21StdlibMotion12.Examples.c1_flush
