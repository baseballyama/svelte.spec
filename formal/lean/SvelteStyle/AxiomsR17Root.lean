/-
  Axiom audit of `R17Root.lean` and `R17RootExamples.lean` (Annex D.8, row 17 of sec-annex-d-coverage): only standard axioms.
-/
import SvelteStyle.R17Root
import SvelteStyle.R17RootExamples

/-- info: 'SvelteStyle.mS_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_root

/-- info: 'SvelteStyle.mCmp_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mCmp_root

/-- info: 'SvelteStyle.combCands_root' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.combCands_root

/-- info: 'SvelteStyle.mRels_root_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mRels_root_inner

/-- info: 'SvelteStyle.matchesWith_root_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.matchesWith_root_inner

/-- info: 'SvelteStyle.prevSibs_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prevSibs_ctx

/-- info: 'SvelteStyle.matchesWith_root_sib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.matchesWith_root_sib

/-- info: 'SvelteStyle.Integ.truncate_trail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.truncate_trail

/-- info: 'SvelteStyle.Integ.prune_keep_trail_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_keep_trail_doc

/-- info: 'SvelteStyle.Integ.prune_keep_trail_integ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_keep_trail_integ

/-- info: 'SvelteStyle.Integ.prune_keep_trail_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_keep_trail_named

/-- info: 'SvelteStyle.Integ.prune_keep_trail_namedV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_keep_trail_namedV

/-- info: 'SvelteStyle.Integ.cssSlots_keep_trail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.cssSlots_keep_trail

/-- info: 'SvelteStyle.IntegExamples.rootAfterPassed_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.rootAfterPassed_kept
