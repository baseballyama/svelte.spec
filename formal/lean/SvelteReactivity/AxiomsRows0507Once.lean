/-
  Annex D.1, rows 05 and 07 of sec-annex-d-coverage (sec-annex-d-lean-rows-05-07-once): axiom
  audit. Each `#guard_msgs` fails the build if a theorem of `Rows0507OnceTree.lean` or
  `Rows0507OnceFlush.lean` depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. The `#guard` checks of
  `Rows0507OnceExamples.lean` and the command of `Rows0507OnceCommand.lean` are imported so that
  they are built.
-/
import SvelteReactivity.Rows0507OnceFlush
import SvelteReactivity.Rows0507OnceExamples
import SvelteReactivity.Rows0507OnceCommand

/-- info: 'SvelteReactivity.Once.onceRun_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.onceRun_append

/-- info: 'SvelteReactivity.Once.onceRun_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.onceRun_quiet

/-- info: 'SvelteReactivity.Once.onceRun_rerun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.onceRun_rerun

/-- info: 'SvelteReactivity.Once.onceRun_once' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.onceRun_once

/-- info: 'SvelteReactivity.Once.DFr.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Once.DFr.refl

/-- info: 'SvelteReactivity.Once.DFr.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.DFr.trans

/-- info: 'SvelteReactivity.Once.DFr.of_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.DFr.of_keep

/-- info: 'SvelteReactivity.Once.DFr.of_frame' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Once.DFr.of_frame

/-- info: 'SvelteReactivity.Once.linkEff_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.linkEff_keep

/-- info: 'SvelteReactivity.Once.OStep.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.OStep.refl

/-- info: 'SvelteReactivity.Once.OStep.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.OStep.trans

/-- info: 'SvelteReactivity.Once.OStep.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.OStep.of_eq

/-- info: 'SvelteReactivity.Once.Quiet.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.Quiet.refl

/-- info: 'SvelteReactivity.Once.Quiet.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.Quiet.trans

/-- info: 'SvelteReactivity.Once.Quiet.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.Quiet.of_eq

/-- info: 'SvelteReactivity.Once.Quiet.ostep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.Quiet.ostep

/-- info: 'SvelteReactivity.Once.runTd_ns' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Once.runTd_ns

/-- info: 'SvelteReactivity.Once.runTeardown_q' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.runTeardown_q

/-- info: 'SvelteReactivity.Once.destroyTail_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.destroyTail_q

/-- info: 'SvelteReactivity.Once.destroy_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.destroy_q

/-- info: 'SvelteReactivity.Once.destroyKids_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.destroyKids_q

/-- info: 'SvelteReactivity.Once.boundaryUp_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.boundaryUp_q

/-- info: 'SvelteReactivity.Once.invokeBoundary_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.invokeBoundary_q

/-- info: 'SvelteReactivity.Once.handleError_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.handleError_q

/-- info: 'SvelteReactivity.Once.execEff_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.execEff_ns

/-- info: 'SvelteReactivity.Once.runEff_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.runEff_ns

/-- info: 'SvelteReactivity.Once.checkDepsTop_dfr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.checkDepsTop_dfr

/-- info: 'SvelteReactivity.Once.isDirtyEff_dfr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.isDirtyEff_dfr

/-- info: 'SvelteReactivity.Once.fresh_ostep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Once.fresh_ostep

/-- info: 'SvelteReactivity.Once.fresh_tdns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.fresh_tdns

/-- info: 'SvelteReactivity.Once.runBody_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.runBody_ns

/-- info: 'SvelteReactivity.Once.runEffect_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.runEffect_ns

/-- info: 'SvelteReactivity.Once.visit_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.visit_ns

/-- info: 'SvelteReactivity.Once.foldl_visit_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.foldl_visit_ns

/-- info: 'SvelteReactivity.Once.step_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.step_ns

/-- info: 'SvelteReactivity.Once.reach_tdns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.reach_tdns

/-- info: 'SvelteReactivity.Once.flush_ostep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.flush_ostep

/-- info: 'SvelteReactivity.Once.flush_runs_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.flush_runs_once

/-- info: 'SvelteReactivity.Once.flush_batch_once_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.flush_batch_once_final

/-- info: 'SvelteReactivity.Once.flush_derived_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Once.flush_derived_once
