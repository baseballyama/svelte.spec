/-
  Annex D (SvelteLegacy, area "ext"): the axiom audit of the theorems of SvelteLegacy/Ext*.lean
  (sec-annex-d-legacy-ext). Each theorem depends only on the standard axioms (propext,
  Classical.choice, Quot.sound) or on none, and on no axiom of the project.
-/

import SvelteLegacy.ExtDepth

/-- info: 'SvelteLegacy.LegacyFull.Ext.flushD_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.flushD_eq

/-- info: 'SvelteLegacy.LegacyFull.Ext.flushL_settled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.flushL_settled

/-- info: 'SvelteLegacy.LegacyFull.Ext.flushD_settles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.flushD_settles

/-- info: 'SvelteLegacy.LegacyFull.Ext.readsAt_cyc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.readsAt_cyc

/-- info: 'SvelteLegacy.LegacyFull.Ext.userAt_cyc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.userAt_cyc

/-- info: 'SvelteLegacy.LegacyFull.Ext.traverse_cyc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.traverse_cyc

/-- info: 'SvelteLegacy.LegacyFull.Ext.batch_cyc0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.batch_cyc0

/-- info: 'SvelteLegacy.LegacyFull.Ext.batch_cyc1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.batch_cyc1

/-- info: 'SvelteLegacy.LegacyFull.Ext.pending_cyc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.pending_cyc

/-- info: 'SvelteLegacy.LegacyFull.Ext.exceeds_of_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.exceeds_of_inv

/-- info: 'SvelteLegacy.LegacyFull.Ext.cyc_exceeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.cyc_exceeds

/-- info: 'SvelteLegacy.LegacyFull.Ext.cyc_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.cyc_first

/-- info: 'SvelteLegacy.LegacyFull.Ext.capBody_none' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.capBody_none
