/-
  Annex D (SvelteLegacy): axiom audit of the files `SvelteLegacy/RB*.lean` (area "rb": the this
  value of component event listeners). Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of these files is listed here (sec-annex-d-lean-checking, sec-annex-d-legacy-rb).
-/

import SvelteLegacy.RBThis

/-- info: 'SvelteLegacy.RBThis.dce_this' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.RBThis.dce_this

/-- info: 'SvelteLegacy.RBThis.dce_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.RBThis.dce_inst

/-- info: 'SvelteLegacy.RBThis.fire_this' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.RBThis.fire_this

/-- info: 'SvelteLegacy.RBThis.fire_indep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.RBThis.fire_indep

/-- info: 'SvelteLegacy.RBThis.on_off_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.RBThis.on_off_this

/-- info: 'SvelteLegacy.RBThis.on_off_restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.RBThis.on_off_restore

/-- info: 'SvelteLegacy.RBThis.ref_spec_agree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.RBThis.ref_spec_agree
