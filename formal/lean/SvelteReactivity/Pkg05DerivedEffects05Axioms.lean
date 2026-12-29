/-
  Annex D.1, package 05-derived-effects-05 (sec-desugarderiveddestructuring, sec-derived-fields,
  sec-derived-runtime-client): axiom audit of the theorems of `Pkg05DerivedEffects05*.lean`. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg05DerivedEffects05Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg05DerivedEffects05Examples

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.strictEq_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.strictEq_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.upd_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.upd_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Poss.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Poss.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Poss.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Poss.bind

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Kept.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Kept.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Grows.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Grows.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Grows.runs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Grows.runs_le

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Grows.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Grows.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Eq1.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Eq1.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Eq1.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Eq1.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Eq1.kept' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Eq1.kept

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Eval.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Eval.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Eval.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Eval.weaken

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.fresh_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.fresh_src

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.fresh_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.fresh_frame

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Eval.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Eval.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.fresh_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.fresh_sig

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.quiet_eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.quiet_eval

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.DepOK.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.DepOK.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.init_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Inv.quiet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Inv.quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.oracleR_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.oracleR_mem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.consistent

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.RecOK.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.RecOK.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.RecFresh.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.RecFresh.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.checkDeps_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.checkDeps_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Post.pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Post.pre

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Post.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Post.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Post.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Post.same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.note_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.note_acc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.below_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.below_lt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.count_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.count_eval

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.count_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.count_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.readSig_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.readSig_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assignStep_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assignStep_cases

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.ovr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.ovr_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.asn_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.asn_grows

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assignD_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assignD_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.write_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.write_grows

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.setS_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.setS_cases

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.set_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.set_grows

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.newDer_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.newDer_grows

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.exec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.exec_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.lookup_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.lookup_fresh

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.oracleR_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.oracleR_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.exec_poss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.exec_poss

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Pre.start' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Pre.start

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.same_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.same_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.commit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.commit_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.updStep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.updStep_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.upd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.upd_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.upBelow_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.upBelow_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.upd_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.upd_cases

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.checkDeps_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.checkDeps_id

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.upd_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.upd_fresh

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.read_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.read_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.read_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.read_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.fresh_cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.fresh_cur

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.readAll_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.readAll_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.prog_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.prog_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.exists_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.exists_bound

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.runE_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.runE_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.effect_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.effect_check

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.visit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.visit_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.visits_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.visits_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.flush_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.flush_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.op_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.op_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.runOps_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.runOps_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.init_winv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.init_winv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.reach_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.exec_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.exec_bind

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.exec_then_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.exec_then_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.exec_then_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.exec_then_error

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.evaluated_was_read' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.evaluated_was_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.first_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.first_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.memo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.memo

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.changed_reruns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.changed_reruns

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.read_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.read_current

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.reads_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.reads_once

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.set_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.set_changes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.broughtUp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.broughtUp_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assign_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assign_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assign_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assign_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.ovr_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.ovr_fresh

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assign_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assign_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assign_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assign_holds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assign_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assign_reset

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assign_notifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assign_notifies

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assign_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assign_frame

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.reach_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.reach_le

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.effect_reruns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.effect_reruns_iff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.like.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.like.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.slots_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.slots_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.slots_ofList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.slots_ofList

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.slots_ofList_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.slots_ofList_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.props_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.props_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.props_ofList_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.props_ofList_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.findProp_erase' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.findProp_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.indexed_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.indexed_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.slotOf_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.slotOf_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.propsOf_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.propsOf_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.nullish_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.nullish_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.erase_undef' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.erase_undef

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.restOf_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.restOf_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_done' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_done

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_then' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_then

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_then_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_then_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_then_error' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_then_error

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_newId' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_newId

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_getDer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_getDer

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_readSlot' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_readSlot

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_getMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_getMem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_readVals' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_readVals

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.slotV_like' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.slotV_like

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.memV_like' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.memV_like

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.mapV_like' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.mapV_like

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.iterV_like' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.iterV_like

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.data_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.data_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.arr_like' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.arr_like

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.zip_like' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.zip_like

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.itemVal_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.itemVal_data

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Inst.left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Inst.left

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Inst.right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Inst.right

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Agree.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Agree.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Agree.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Agree.mem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.binds_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.binds_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.holds_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.holds_of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_withDefault' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_withDefault

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_src

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.sel_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.sel_nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.sel_hole' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.sel_hole

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.sel_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.sel_cons

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.elems_mapV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.elems_mapV

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.itTake_vals' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.itTake_vals

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.iterate_vals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.iterate_vals

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.mapV_data' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.mapV_data

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.sel_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.sel_map

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.poss_newArr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.poss_newArr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.list_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.list_holds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.itemVal_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.itemVal_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.like_arr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.like_arr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.listAt_like' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.listAt_like

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.tgt_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.tgt_binds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.props_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.props_binds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.elems_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.elems_binds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Installed.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Installed.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Installed.inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Installed.inst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.declare_lazy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.declare_lazy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.declare_live' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.declare_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.declare_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.declare_installs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.dTgt_nums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.dTgt_nums

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.dProps_nums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.dProps_nums

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.dElems_nums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.dElems_nums

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.declare_completes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.declare_completes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.declare_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.declare_pattern

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.From.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.From.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.from_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.from_src

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.dTgt_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.dTgt_head

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.tgt_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.tgt_from

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.props_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.props_from

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.elems_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.elems_from

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.destructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.destructure

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.fits_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.fits_value

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.destructure_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.destructure_value

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.destructure_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.destructure_once

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.destructure_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.destructure_reruns

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.elem_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.elem_decl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.itTake_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.itTake_host

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.iterate_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.iterate_host

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.iterated_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.iterated_once

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.not_iterated_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.not_iterated_again

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.element_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.element_value

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.one_shot_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.one_shot_values

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.element_read_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.element_read_host

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.destructure_override' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.destructure_override

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.assign_other_asg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.assign_other_asg

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.override_keeps_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.override_keeps_whole

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.override_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.override_others

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.declaration_is_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.declaration_is_lazy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.expression_at_first_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.expression_at_first_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.expression_at_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.expression_at_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.callee_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.callee_evaluated

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.callee_at_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.callee_at_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.derived_is_arrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.derived_is_arrow

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.FieldOK.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.FieldOK.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.prog_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.prog_grows

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.then_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.then_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.mkDer_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.mkDer_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.init_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.init_fields

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.props_ofList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.props_ofList

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.findProp_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.findProp_none

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.findProp_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.findProp_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.slots_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.slots_field

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.instance_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.instance_fields

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.field_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.field_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.class_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.class_field

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.field_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.field_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.class_field_override' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.class_field_override

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.Cmd.go_runOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.Cmd.go_runOps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.source_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.source_evaluated

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.elem_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.elem_evaluated

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.prop_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.prop_evaluated

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.iterate_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.iterate_length

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.iterated_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.iterated_binds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.tail_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.tail_value

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.rest_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.rest_decl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.holds_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.holds_error

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.props_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.props_nullish

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.nullish_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.nullish_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.siblings_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.siblings_independent

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.override_siblings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.override_siblings

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.elem_mentions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.elem_mentions

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.changed_value_new_version' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.changed_value_new_version

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.visit_runs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.visit_runs_le

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.visits_runs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.visits_runs_le

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.visit_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.visit_quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.visits_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.visits_quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.flush_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.flush_settled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.field_init_is_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.field_init_is_lazy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.var_read' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.var_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.var_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.var_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.logical_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.logical_short

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.logical_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.logical_takes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects05.logical_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects05.logical_unsafe
