/-
  Annex D (SvelteLegacy, area "r1920b"): the axiom audit of the theorems of
  SvelteLegacy/R1920BRing.lean and SvelteLegacy/R1920BRun.lean (sec-annex-d-legacy-r1920b). Each
  theorem depends only on the standard axioms (propext, Classical.choice, Quot.sound) or on none,
  and on no axiom of the project.
-/

import SvelteLegacy.R1920BRing
import SvelteLegacy.R1920BRun

/-- info: 'SvelteLegacy.LegacyFull.R1920B.ring_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.ring_length

/-- info: 'SvelteLegacy.LegacyFull.R1920B.userAt_ring' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.userAt_ring

/-- info: 'SvelteLegacy.LegacyFull.R1920B.readsAt_ring' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.readsAt_ring

/-- info: 'SvelteLegacy.LegacyFull.R1920B.traverse_ring' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.traverse_ring

/-- info: 'SvelteLegacy.LegacyFull.R1920B.write1_user_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.write1_user_stale

/-- info: 'SvelteLegacy.LegacyFull.R1920B.writes_user_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.writes_user_stale

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runEff_user_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runEff_user_stale

/-- info: 'SvelteLegacy.LegacyFull.R1920B.userSteps_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.userSteps_clean

/-- info: 'SvelteLegacy.LegacyFull.R1920B.userSteps_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.userSteps_single

/-- info: 'SvelteLegacy.LegacyFull.R1920B.batch_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.batch_ring

/-- info: 'SvelteLegacy.LegacyFull.R1920B.ringInv_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.ringInv_pending

/-- info: 'SvelteLegacy.LegacyFull.R1920B.ringInv_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.ringInv_batch

/-- info: 'SvelteLegacy.LegacyFull.R1920B.ring_exceeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.ring_exceeds

/-- info: 'SvelteLegacy.LegacyFull.R1920B.creation_ring' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.creation_ring

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runEff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runEff_one

/-- info: 'SvelteLegacy.LegacyFull.R1920B.first_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.first_step

/-- info: 'SvelteLegacy.LegacyFull.R1920B.first_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.first_steps

/-- info: 'SvelteLegacy.LegacyFull.R1920B.ring_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.ring_first

/-- info: 'SvelteLegacy.LegacyFull.R1920B.ring_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.ring_mount

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runEff_pre1' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runEff_pre1

/-- info: 'SvelteLegacy.LegacyFull.R1920B.writesRun_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.writesRun_agree

/-- info: 'SvelteLegacy.LegacyFull.R1920B.marks_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.marks_self

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runRun_warns_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runRun_warns_iff

/-- info: 'SvelteLegacy.LegacyFull.R1920B.run_recursive_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.run_recursive_clean

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runRun_eq_legacy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runRun_eq_legacy

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runBody_eq_of_nohit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runBody_eq_of_nohit

/-- info: 'SvelteLegacy.LegacyFull.R1920B.effSigs_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.effSigs_sub

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runRunes_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runRunes_eq

/-- info: 'SvelteLegacy.LegacyFull.R1920B.run_first_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.run_first_self

/-- info: 'SvelteLegacy.LegacyFull.R1920B.filter_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.filter_all

/-- info: 'SvelteLegacy.LegacyFull.R1920B.write1_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.write1_isSome

/-- info: 'SvelteLegacy.LegacyFull.R1920B.writes_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.writes_isSome

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runEff_ranInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runEff_ranInv

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runX_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runX_eq

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runX_ranInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runX_ranInv

/-- info: 'SvelteLegacy.LegacyFull.R1920B.travX_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.travX_fold

/-- info: 'SvelteLegacy.LegacyFull.R1920B.userX_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.userX_fold

/-- info: 'SvelteLegacy.LegacyFull.R1920B.batchX_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.batchX_eq

/-- info: 'SvelteLegacy.LegacyFull.R1920B.flushX_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.flushX_eq

/-- info: 'SvelteLegacy.LegacyFull.R1920B.run_before_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.run_before_template
