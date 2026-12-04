/-
  Axiom audit of `R17RootLead.lean` and `R17RootLeadExamples.lean` (Annex D.8, row 17 of
  sec-annex-d-coverage): only standard axioms.
-/
import SvelteStyle.R17RootLead
import SvelteStyle.R17RootLeadExamples

/-- info: 'SvelteStyle.Integ.chainB_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.chainB_apply

/-- info: 'SvelteStyle.Integ.chainB_of_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.chainB_of_doc

/-- info: 'SvelteStyle.Integ.frame_top_info' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.frame_top_info

/-- info: 'SvelteStyle.Integ.ancestorElements_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.ancestorElements_top

/-- info: 'SvelteStyle.Integ.rootChild_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rootChild_base

/-- info: 'SvelteStyle.Integ.prune_sound_rootChildQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_rootChildQ

/-- info: 'SvelteStyle.Integ.prune_sound_rootChild_integ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_rootChild_integ

/-- info: 'SvelteStyle.Integ.prune_sound_rootChild_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_rootChild_named

/-- info: 'SvelteStyle.Integ.mEls_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mEls_app

/-- info: 'SvelteStyle.Integ.mRels_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mRels_app

/-- info: 'SvelteStyle.Integ.mUsed_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mUsed_app

/-- info: 'SvelteStyle.Integ.mEls_empty' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mEls_empty

/-- info: 'SvelteStyle.Integ.mRels_empty' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mRels_empty

/-- info: 'SvelteStyle.Integ.mUsed_empty' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mUsed_empty

/-- info: 'SvelteStyle.Integ.mEls_empty'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mEls_empty'

/-- info: 'SvelteStyle.Integ.mRels_empty'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mRels_empty'

/-- info: 'SvelteStyle.Integ.mUsed_empty'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.mUsed_empty'

/-- info: 'SvelteStyle.Integ.simplesApplyP_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.simplesApplyP_flat

/-- info: 'SvelteStyle.Integ.flat_not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.flat_not_global

/-- info: 'SvelteStyle.Integ.mapM_noneOrFalse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mapM_noneOrFalse

/-- info: 'SvelteStyle.Integ.isGlobalFM_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.isGlobalFM_flat

/-- info: 'SvelteStyle.Integ.apply_root_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.apply_root_false

/-- info: 'SvelteStyle.Integ.foldl_noMarks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foldl_noMarks

/-- info: 'SvelteStyle.Integ.ancestorElements_adj_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.ancestorElements_adj_nil

/-- info: 'SvelteStyle.Integ.any_const_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.any_const_false

/-- info: 'SvelteStyle.Integ.map_noMarks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.map_noMarks

/-- info: 'SvelteStyle.Integ.apply_rootPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.apply_rootPair

/-- info: 'SvelteStyle.Integ.foldl_spec_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foldl_spec_mem

/-- info: 'SvelteStyle.Integ.pruneItemsP_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.pruneItemsP_decls

/-- info: 'SvelteStyle.Integ.prune_rootPair_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_rootPair_marks

/-- info: 'SvelteStyle.Integ.apply_flatOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.apply_flatOne

/-- info: 'SvelteStyle.Integ.prune_rootTrail_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_rootTrail_marks

/-- info: 'SvelteStyle.R17RootLeadExamples.tW_rootChild_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17RootLeadExamples.tW_rootChild_kept

/-- info: 'SvelteStyle.R17RootLeadExamples.pRel_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17RootLeadExamples.pRel_flat

/-- info: 'SvelteStyle.R17RootLeadExamples.rootPair_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17RootLeadExamples.rootPair_examples
