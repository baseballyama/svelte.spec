/-
  Annex D.1, package 06-props-04: the axioms on which the theorems of `Pkg06Props04*.lean` depend. The build fails if a
  theorem comes to depend on another axiom.
-/
import SvelteReactivity.Pkg06Props04Examples

/-- info: 'SvelteReactivity.Pkg06Props04.Stable.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Stable.refl

/-- info: 'SvelteReactivity.Pkg06Props04.Stable.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Stable.trans

/-- info: 'SvelteReactivity.Pkg06Props04.RV.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.RV.mono

/-- info: 'SvelteReactivity.Pkg06Props04.Pure.done' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Pure.done

/-- info: 'SvelteReactivity.Pkg06Props04.Pure.andThen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Pure.andThen

/-- info: 'SvelteReactivity.Pkg06Props04.Pure.weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Pure.weaken

/-- info: 'SvelteReactivity.Pkg06Props04.SV.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.SV.of

/-- info: 'SvelteReactivity.Pkg06Props04.Step.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.refl

/-- info: 'SvelteReactivity.Pkg06Props04.Step.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.trans

/-- info: 'SvelteReactivity.Pkg06Props04.Step.of_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.of_quiet

/-- info: 'SvelteReactivity.Pkg06Props04.Step.rd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.rd

/-- info: 'SvelteReactivity.Pkg06Props04.Step.asn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.asn

/-- info: 'SvelteReactivity.Pkg06Props04.Step.throwErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.throwErr

/-- info: 'SvelteReactivity.Pkg06Props04.Step.setS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.setS

/-- info: 'SvelteReactivity.Pkg06Props04.Step.writeSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.writeSrc

/-- info: 'SvelteReactivity.Pkg06Props04.Step.assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Step.assign

/-- info: 'SvelteReactivity.Pkg06Props04.VPost.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.VPost.trans

/-- info: 'SvelteReactivity.Pkg06Props04.VPost.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.VPost.same

/-- info: 'SvelteReactivity.Pkg06Props04.note_v' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.note_v

/-- info: 'SvelteReactivity.Pkg06Props04.readSig_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.readSig_v

/-- info: 'SvelteReactivity.Pkg06Props04.assignD_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.assignD_v

/-- info: 'SvelteReactivity.Pkg06Props04.step_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.step_v

/-- info: 'SvelteReactivity.Pkg06Props04.exec_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.exec_v

/-- info: 'SvelteReactivity.Pkg06Props04.recordX_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.recordX_mono

/-- info: 'SvelteReactivity.Pkg06Props04.recordX_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.recordX_val

/-- info: 'SvelteReactivity.Pkg06Props04.recordX_small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.recordX_small

/-- info: 'SvelteReactivity.Pkg06Props04.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.replay

/-- info: 'SvelteReactivity.Pkg06Props04.checkDeps_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.checkDeps_v

/-- info: 'SvelteReactivity.Pkg06Props04.commit_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.commit_v

/-- info: 'SvelteReactivity.Pkg06Props04.upd_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.upd_v

/-- info: 'SvelteReactivity.Pkg06Props04.der_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.der_now

/-- info: 'SvelteReactivity.Pkg06Props04.HInv.ofSt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.HInv.ofSt

/-- info: 'SvelteReactivity.Pkg06Props04.prog_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.prog_v

/-- info: 'SvelteReactivity.Pkg06Props04.runE_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.runE_v

/-- info: 'SvelteReactivity.Pkg06Props04.visit_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.visit_v

/-- info: 'SvelteReactivity.Pkg06Props04.visits_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.visits_v

/-- info: 'SvelteReactivity.Pkg06Props04.flush_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.flush_v

/-- info: 'SvelteReactivity.Pkg06Props04.declare_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.declare_step

/-- info: 'SvelteReactivity.Pkg06Props04.makeD_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.makeD_ok

/-- info: 'SvelteReactivity.Pkg06Props04.op_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.op_v

/-- info: 'SvelteReactivity.Pkg06Props04.exec_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.exec_i

/-- info: 'SvelteReactivity.Pkg06Props04.InitOK.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.InitOK.trans

/-- info: 'SvelteReactivity.Pkg06Props04.InitOK.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.InitOK.refl

/-- info: 'SvelteReactivity.Pkg06Props04.boundL_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.boundL_i

/-- info: 'SvelteReactivity.Pkg06Props04.isBound_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.isBound_i

/-- info: 'SvelteReactivity.Pkg06Props04.makeD_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.makeD_i

/-- info: 'SvelteReactivity.Pkg06Props04.makeLocal_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.makeLocal_i

/-- info: 'SvelteReactivity.Pkg06Props04.throwErr_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.throwErr_i

/-- info: 'SvelteReactivity.Pkg06Props04.initRest_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.initRest_i

/-- info: 'SvelteReactivity.Pkg06Props04.initProp_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.initProp_i

/-- info: 'SvelteReactivity.Pkg06Props04.init_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.init_v

/-- info: 'SvelteReactivity.Pkg06Props04.hop_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.hop_v

/-- info: 'SvelteReactivity.Pkg06Props04.runH_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.runH_v

/-- info: 'SvelteReactivity.Pkg06Props04.start_hinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.start_hinv

/-- info: 'SvelteReactivity.Pkg06Props04.Reach.hinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Reach.hinv

/-- info: 'SvelteReactivity.Pkg06Props04.Reach.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Reach.run

/-- info: 'SvelteReactivity.Pkg06Props04.get_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.get_static

/-- info: 'SvelteReactivity.Pkg06Props04.get_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.get_skip

/-- info: 'SvelteReactivity.Pkg06Props04.get_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.get_spread

/-- info: 'SvelteReactivity.Pkg06Props04.get_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.get_absent

/-- info: 'SvelteReactivity.Pkg06Props04.exec_getC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.exec_getC

/-- info: 'SvelteReactivity.Pkg06Props04.exec_andThen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.exec_andThen_ok

/-- info: 'SvelteReactivity.Pkg06Props04.acc_andThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.acc_andThen

/-- info: 'SvelteReactivity.Pkg06Props04.value_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.value_defined

/-- info: 'SvelteReactivity.Pkg06Props04.value_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.value_undefined

/-- info: 'SvelteReactivity.Pkg06Props04.read_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.read_defined

/-- info: 'SvelteReactivity.Pkg06Props04.read_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.read_undefined

/-- info: 'SvelteReactivity.Pkg06Props04.value_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.value_pure

/-- info: 'SvelteReactivity.Pkg06Props04.local_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_read

/-- info: 'SvelteReactivity.Pkg06Props04.local_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_now

/-- info: 'SvelteReactivity.Pkg06Props04.same_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.same_ok

/-- info: 'SvelteReactivity.Pkg06Props04.local_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_defined

/-- info: 'SvelteReactivity.Pkg06Props04.local_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_undefined

/-- info: 'SvelteReactivity.Pkg06Props04.getter_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.getter_recorded

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_recorded

/-- info: 'SvelteReactivity.Pkg06Props04.local_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_recorded

/-- info: 'SvelteReactivity.Pkg06Props04.local_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_deps

/-- info: 'SvelteReactivity.Pkg06Props04.eruns_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.eruns_le

/-- info: 'SvelteReactivity.Pkg06Props04.source_change_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.source_change_runs

/-- info: 'SvelteReactivity.Pkg06Props04.flush_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.flush_settles

/-- info: 'SvelteReactivity.Pkg06Props04.settled_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.settled_current

/-- info: 'SvelteReactivity.Pkg06Props04.stale_reader_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.stale_reader_runs

/-- info: 'SvelteReactivity.Pkg06Props04.setOp_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.setOp_run

/-- info: 'SvelteReactivity.Pkg06Props04.proxify_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.proxify_id

/-- info: 'SvelteReactivity.Pkg06Props04.bound_accessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.bound_accessor

/-- info: 'SvelteReactivity.Pkg06Props04.bound_getter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.bound_getter

/-- info: 'SvelteReactivity.Pkg06Props04.bound_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.bound_absent

/-- info: 'SvelteReactivity.Pkg06Props04.bound_proxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.bound_proxy

/-- info: 'SvelteReactivity.Pkg06Props04.Begins.bindable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Begins.bindable

/-- info: 'SvelteReactivity.Pkg06Props04.init_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.init_outcome

/-- info: 'SvelteReactivity.Pkg06Props04.read_evaluates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.read_evaluates

/-- info: 'SvelteReactivity.Pkg06Props04.init_evaluates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.init_evaluates

/-- info: 'SvelteReactivity.Pkg06Props04.Cnt.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Cnt.trans

/-- info: 'SvelteReactivity.Pkg06Props04.proxify_cnt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.proxify_cnt

/-- info: 'SvelteReactivity.Pkg06Props04.writeSrc_cnt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.writeSrc_cnt

/-- info: 'SvelteReactivity.Pkg06Props04.readSig_cnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.readSig_cnt

/-- info: 'SvelteReactivity.Pkg06Props04.assignD_cnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.assignD_cnt

/-- info: 'SvelteReactivity.Pkg06Props04.step_cnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.step_cnt

/-- info: 'SvelteReactivity.Pkg06Props04.newVar_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.newVar_post

/-- info: 'SvelteReactivity.Pkg06Props04.exec_cnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.exec_cnt

/-- info: 'SvelteReactivity.Pkg06Props04.flush_cnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.flush_cnt

/-- info: 'SvelteReactivity.Pkg06Props04.init_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.init_keeps

/-- info: 'SvelteReactivity.Pkg06Props04.runH_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.runH_counts

/-- info: 'SvelteReactivity.Pkg06Props04.asg_of_asn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.asg_of_asn

/-- info: 'SvelteReactivity.Pkg06Props04.andThen_ret' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.andThen_ret

/-- info: 'SvelteReactivity.Pkg06Props04.Via.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Via.value

/-- info: 'SvelteReactivity.Pkg06Props04.Plain.via' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Plain.via

/-- info: 'SvelteReactivity.Pkg06Props04.Unused.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Unused.of

/-- info: 'SvelteReactivity.Pkg06Props04.heap_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.heap_append

/-- info: 'SvelteReactivity.Pkg06Props04.Unused.throwErr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Unused.throwErr

/-- info: 'SvelteReactivity.Pkg06Props04.Unused.proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Unused.proxify

/-- info: 'SvelteReactivity.Pkg06Props04.cut_fset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.cut_fset

/-- info: 'SvelteReactivity.Pkg06Props04.Unused.writeSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Unused.writeSrc

/-- info: 'SvelteReactivity.Pkg06Props04.readSig_un' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.readSig_un

/-- info: 'SvelteReactivity.Pkg06Props04.assignD_un' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.assignD_un

/-- info: 'SvelteReactivity.Pkg06Props04.step_un' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.step_un

/-- info: 'SvelteReactivity.Pkg06Props04.newVar_un' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.newVar_un

/-- info: 'SvelteReactivity.Pkg06Props04.exec_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.exec_plain

/-- info: 'SvelteReactivity.Pkg06Props04.exec_un' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.exec_un

/-- info: 'SvelteReactivity.Pkg06Props04.checkDeps_un' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.checkDeps_un

/-- info: 'SvelteReactivity.Pkg06Props04.upd_un' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.upd_un

/-- info: 'SvelteReactivity.Pkg06Props04.hop_un' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.hop_un

/-- info: 'SvelteReactivity.Pkg06Props04.never_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.never_needed

/-- info: 'SvelteReactivity.Pkg06Props04.find_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.find_name

/-- info: 'SvelteReactivity.Pkg06Props04.local_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_binding

/-- info: 'SvelteReactivity.Pkg06Props04.read_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.read_value

/-- info: 'SvelteReactivity.Pkg06Props04.read_value_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.read_value_local

/-- info: 'SvelteReactivity.Pkg06Props04.rename_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.rename_other

/-- info: 'SvelteReactivity.Pkg06Props04.read_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.read_current

/-- info: 'SvelteReactivity.Pkg06Props04.local_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_src

/-- info: 'SvelteReactivity.Pkg06Props04.read_after_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.read_after_write

/-- info: 'SvelteReactivity.Pkg06Props04.runE_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.runE_deps

/-- info: 'SvelteReactivity.Pkg06Props04.effect_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.effect_deps

/-- info: 'SvelteReactivity.Pkg06Props04.child_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.child_reruns

/-- info: 'SvelteReactivity.Pkg06Props04.child_derived_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.child_derived_reruns

/-- info: 'SvelteReactivity.Pkg06Props04.local_reader_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_reader_current

/-- info: 'SvelteReactivity.Pkg06Props04.local_reader_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_reader_reruns

/-- info: 'SvelteReactivity.Pkg06Props04.local_reader_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.local_reader_fallback

/-- info: 'SvelteReactivity.Pkg06Props04.spread_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.spread_reads

/-- info: 'SvelteReactivity.Pkg06Props04.spread_key_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.spread_key_added

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_used

/-- info: 'SvelteReactivity.Pkg06Props04.absent_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.absent_undefined

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_evaluated

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_now

/-- info: 'SvelteReactivity.Pkg06Props04.read_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.read_result

/-- info: 'SvelteReactivity.Pkg06Props04.Readable.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Readable.later

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_again

/-- info: 'SvelteReactivity.Pkg06Props04.assigned_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.assigned_kept

/-- info: 'SvelteReactivity.Pkg06Props04.Low.avoids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Low.avoids

/-- info: 'SvelteReactivity.Pkg06Props04.upd_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.upd_low

/-- info: 'SvelteReactivity.Pkg06Props04.exec_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.exec_congr

/-- info: 'SvelteReactivity.Pkg06Props04.low_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.low_unread

/-- info: 'SvelteReactivity.Pkg06Props04.begins_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.begins_unread

/-- info: 'SvelteReactivity.Pkg06Props04.init_runs_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.init_runs_fallback

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_on_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_on_demand

/-- info: 'SvelteReactivity.Pkg06Props04.defined_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.defined_src

/-- info: 'SvelteReactivity.Pkg06Props04.keeps_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.keeps_src

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_update

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_reruns

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_memo

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_kept

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_plain

/-- info: 'SvelteReactivity.Pkg06Props04.plain_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.plain_mutation

/-- info: 'SvelteReactivity.Pkg06Props04.fallback_proxied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fallback_proxied

/-- info: 'SvelteReactivity.Pkg06Props04.Ext.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Ext.refl

/-- info: 'SvelteReactivity.Pkg06Props04.Ext.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Ext.trans

/-- info: 'SvelteReactivity.Pkg06Props04.Lit.Deep.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Lit.Deep.ext

/-- info: 'SvelteReactivity.Pkg06Props04.Fields.Deep.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Fields.Deep.ext

/-- info: 'SvelteReactivity.Pkg06Props04.Built.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Built.ext

/-- info: 'SvelteReactivity.Pkg06Props04.Built.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Built.keys

/-- info: 'SvelteReactivity.Pkg06Props04.idxOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.idxOf_append

/-- info: 'SvelteReactivity.Pkg06Props04.fields_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.fields_deep

/-- info: 'SvelteReactivity.Pkg06Props04.allocProxy_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.allocProxy_ext

/-- info: 'SvelteReactivity.Pkg06Props04.Built.proxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Built.proxy

/-- info: 'SvelteReactivity.Pkg06Props04.Lit.Ordinary.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Lit.Ordinary.ext

/-- info: 'SvelteReactivity.Pkg06Props04.Fields.Ordinary.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Fields.Ordinary.ext

/-- info: 'SvelteReactivity.Pkg06Props04.Fields.Ordinary.keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Fields.Ordinary.keys

/-- info: 'SvelteReactivity.Pkg06Props04.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.lookup_mem

/-- info: 'SvelteReactivity.Pkg06Props04.push_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.push_ext

/-- info: 'SvelteReactivity.Pkg06Props04.Lit.build_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Lit.build_ok

/-- info: 'SvelteReactivity.Pkg06Props04.Fields.build_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Fields.build_ok

/-- info: 'SvelteReactivity.Pkg06Props04.Lit.convert_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Lit.convert_ok

/-- info: 'SvelteReactivity.Pkg06Props04.Fields.convert_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Fields.convert_ok

/-- info: 'SvelteReactivity.Pkg06Props04.object_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.object_ok

/-- info: 'SvelteReactivity.Pkg06Props04.plain_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.plain_literal

/-- info: 'SvelteReactivity.Pkg06Props04.deep_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.deep_literal

/-- info: 'SvelteReactivity.Pkg06Props04.index_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.index_inj

/-- info: 'SvelteReactivity.Pkg06Props04.index_ne_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.index_ne_length

/-- info: 'SvelteReactivity.Pkg06Props04.elems_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.elems_keys

/-- info: 'SvelteReactivity.Pkg06Props04.elems_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.elems_distinct

/-- info: 'SvelteReactivity.Pkg06Props04.array_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.array_distinct

/-- info: 'SvelteReactivity.Pkg06Props04.elems_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.elems_deep

/-- info: 'SvelteReactivity.Pkg06Props04.array_proxied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.array_proxied

/-- info: 'SvelteReactivity.Pkg06Props04.propSrc_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.propSrc_inj

/-- info: 'SvelteReactivity.Pkg06Props04.writeSrc_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.writeSrc_other

/-- info: 'SvelteReactivity.Pkg06Props04.array_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.array_push

/-- info: 'SvelteReactivity.Pkg06Props04.proxy_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.proxy_mutation

/-- info: 'SvelteReactivity.Pkg06Props04.bind_undefined_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.bind_undefined_iff

/-- info: 'SvelteReactivity.Pkg06Props04.unbound_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.unbound_init

/-- info: 'SvelteReactivity.Pkg06Props04.bound_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.bound_read

/-- info: 'SvelteReactivity.Pkg06Props04.bound_read_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.bound_read_after

/-- info: 'SvelteReactivity.Pkg06Props04.unbound_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.unbound_after

/-- info: 'SvelteReactivity.Pkg06Props04.bound_read_proxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.bound_read_proxy

/-- info: 'SvelteReactivity.Pkg06Props04.Examples.pure_src' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Examples.pure_src

/-- info: 'SvelteReactivity.Pkg06Props04.Examples.low_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Examples.low_src

/-- info: 'SvelteReactivity.Pkg06Props04.Examples.low_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props04.Examples.low_get
