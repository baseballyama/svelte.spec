/-
  Annex D.3 (SvelteStatic): axiom audit of the early phase that the differential test runs
  (`RowsEarly.lean`), in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build
  if a theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). Every theorem of `RowsEarly.lean` is listed here, in file order.
-/

import SvelteStatic.RowsEarly

/-- info: 'SvelteStatic.earlyInt_checked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.earlyInt_checked_iff

/-- info: 'SvelteStatic.earlyInt_syntaxError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.earlyInt_syntaxError

