/-
  Annex D.1, package 05-derived-effects-02 (sec-derived-runtime-client, sec-derived-override,
  sec-derived-unsafe-mutation): axiom audit of the theorems of `Pkg05DerivedEffects02*.lean`. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg05DerivedEffects02Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg05DerivedEffects02Examples

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.upd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.upd_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.SameKind.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.SameKind.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.SameKind.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.SameKind.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.HeapLe.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.HeapLe.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.HeapLe.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.HeapLe.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.HeapLe.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.HeapLe.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.HeapLe.setPlain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.HeapLe.setPlain

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Kept.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Kept.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Grows.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Grows.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Grows.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Grows.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Eq1.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Eq1.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Eq1.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Eq1.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Eq1.kept' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Eq1.kept

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Eval.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Eval.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Grows.runs_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Grows.runs_le

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Eval.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Eval.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Eval.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Eval.weaken

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.init_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.fresh_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.fresh_frame

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.fresh_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.fresh_sig

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.RecOK.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.RecOK.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.RecFresh.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.RecFresh.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Grows.of_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Grows.of_quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Quiet.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Quiet.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Quiet.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Quiet.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Quiet.eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Quiet.eval

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Quiet.inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Quiet.inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.heap_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.heap_quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.proxify_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.proxify_quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.newVar_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.newVar_quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.setS_grows' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.setS_grows

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.fresh_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.fresh_src

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.checkDeps_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.checkDeps_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Post.pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Post.pre

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Post.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Post.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Post.quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Post.quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.throwErr_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.throwErr_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.note_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.note_acc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.below_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.below_lt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.readSig_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.readSig_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.assignStep_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.assignStep_cases

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.ovr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.ovr_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.asn_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.asn_grows

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.assignD_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.assignD_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.writeSrc_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.writeSrc_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.proxify_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.proxify_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.not_rejects_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.not_rejects_own

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.proxyWrite_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.proxyWrite_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.propSrc_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.propSrc_gt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.step_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.exec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.exec_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Pre.start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Pre.start

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.call_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.call_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.commit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.commit_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.updStep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.updStep_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.upd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.upd_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.upBelow_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.upBelow_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.upd_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.upd_cases

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.checkDeps_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.checkDeps_id

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.upd_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.upd_fresh

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.EffStep.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.EffStep.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Later.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Later.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Later.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Later.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Later.ofSt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Later.ofSt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.prog_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.prog_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.exists_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.exists_bound

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.checkAll_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.checkAll_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.runE_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.runE_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.visit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.visit_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.visits_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.visits_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.flush_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.flush_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.declare_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.declare_quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.disconnect_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.disconnect_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.op_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.op_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.runOps_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.runOps_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.init_winv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.init_winv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Reachable.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Reachable.inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Reachable.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Reachable.run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.readSig_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.readSig_der

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.exec_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.exec_done

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.readOp_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.readOp_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.read_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.read_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.no_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.no_eval

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.memo

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.memo_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.memo_value

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.error_thrown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.error_thrown

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.changed_reruns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.changed_reruns

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.changed_dependency_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.changed_dependency_reruns

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.recordX_sigs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.recordX_sigs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.readSig_sigs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.readSig_sigs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.throwErr_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.throwErr_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.proxify_acc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.proxify_acc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.assignD_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.assignD_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.step_sigs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.step_sigs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.exec_sigs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.exec_sigs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.deps_are_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.deps_are_reads

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.declare_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.declare_lazy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.first_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.first_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.evaluated_was_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.evaluated_was_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.proxify_counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.proxify_counts

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.writeSrc_counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.writeSrc_counts

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.readSig_unread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.readSig_unread

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.assignD_unread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.assignD_unread

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.step_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.step_unread

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.exec_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.exec_unread

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.checkDeps_unread' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.checkDeps_unread

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.commit_counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.commit_counts

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.upd_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.upd_unread

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.never_read_never_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.never_read_never_evaluated

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.not_callable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.not_callable

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.not_callable_memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.not_callable_memo

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.version_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.version_iff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.checkDeps_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.checkDeps_only

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.effect_reruns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.effect_reruns_iff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.derived_reruns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.derived_reruns_iff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.flush_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.flush_unchanged

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.nan_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.nan_changes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.object_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.object_changes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.literal_is_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.literal_is_new

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.zeros_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.zeros_equal

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.assignD_run'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.assignD_run'

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.assignOp_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.assignOp_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.assign_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.assign_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.assign_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.assign_first

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.override_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.override_reset

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.write_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.write_changes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.override_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.override_holds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.updateExpr_num' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.updateExpr_num

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.updateExpr_big' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.updateExpr_big

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.update_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.update_derived

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.value_as_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.value_as_returned

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.state_proxifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.state_proxifies

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.plain_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.plain_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.plain_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.plain_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.visit_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.visit_kept

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.visits_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.visits_kept

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.round_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.round_settles

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.visit_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.visit_settled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.flush_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.flush_settled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.plain_not_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.plain_not_reactive

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.proxy_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.proxy_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.visit_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.visit_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.visits_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.visits_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.proxy_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.proxy_reactive

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.write_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.write_rejected

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.update_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.update_rejected

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.evaluation_writes_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.evaluation_writes_nothing

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.exec_andThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.exec_andThen

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.unsafe_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.unsafe_completion

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.error_for_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.error_for_reader

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.ProxOK.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.ProxOK.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.propSrc_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.propSrc_lt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.WritesOld.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.WritesOld.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.error_as_thrown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.error_as_thrown

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.unsafe_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.unsafe_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Server.read_over' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Server.read_over

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Server.step_over' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Server.step_over

/-- info: 'SvelteReactivity.Pkg05DerivedEffects02.Server.server_update' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects02.Server.server_update
