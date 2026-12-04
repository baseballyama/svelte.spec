/-
  Annex D.6 (SvelteRender): axiom audit of the command `render-options` (`RowsOptionsCommand.lean`),
  in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of `RowsOptionsCommand.lean` is listed here, in file order.
-/

import SvelteRender.RowsOptionsCommand

/-- info: 'SvelteRender.Rows.Cmd.runRender_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows.Cmd.runRender_eq

/-- info: 'SvelteRender.Rows.Cmd.runRenderCo_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows.Cmd.runRenderCo_default

