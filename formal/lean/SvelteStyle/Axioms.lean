/-
  Annex D.8 (SvelteStyle): axiom audit. Each `#guard_msgs` fails the build if a theorem of the
  library depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of the library is listed here
  (sec-annex-d-lean-checking).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.PruneProofs
import SvelteStyle.Examples

/-- info: 'SvelteStyle.sizeOf_rels_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sizeOf_rels_lt

/-- info: 'SvelteStyle.sizeOf_sels_lt_of_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sizeOf_sels_lt_of_get

/-- info: 'SvelteStyle.mRels_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mRels_zero

/-- info: 'SvelteStyle.mRels_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mRels_succ

/-- info: 'SvelteStyle.mCmp_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mCmp_nil

/-- info: 'SvelteStyle.mCmp_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mCmp_cons

/-- info: 'SvelteStyle.mCmp_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mCmp_append

/-- info: 'SvelteStyle.mCmp_eq_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mCmp_eq_all

/-- info: 'SvelteStyle.mS_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_scope

/-- info: 'SvelteStyle.mS_type_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_type_star

/-- info: 'SvelteStyle.mS_bare_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_bare_global

/-- info: 'SvelteStyle.mAny_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mAny_single

/-- info: 'SvelteStyle.mS_global_compound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_global_compound

/-- info: 'SvelteStyle.mS_where_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_where_scope

/-- info: 'SvelteStyle.mS_scopeMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_scopeMod

/-- info: 'SvelteStyle.mS_global_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_global_is

/-- info: 'SvelteStyle.mCmp_unwrapGlobals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mCmp_unwrapGlobals

/-- info: 'SvelteStyle.mRels_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mRels_congr

/-- info: 'SvelteStyle.scopeSimples_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scopeSimples_id

/-- info: 'SvelteStyle.getElem?_of_mem_zipIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.getElem?_of_mem_zipIdx

/-- info: 'SvelteStyle.mCmp_addScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mCmp_addScope

/-- info: 'SvelteStyle.scopeRels_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scopeRels_spec

/-- info: 'SvelteStyle.scope_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scope_matches

/-- info: 'SvelteStyle.scope_global_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scope_global_eq

/-- info: 'SvelteStyle.global_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.global_matches

/-- info: 'SvelteStyle.ciEq_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ciEq_comm

/-- info: 'SvelteStyle.ciEq_trans_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ciEq_trans_left

/-- info: 'SvelteStyle.isPrefix_append_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.isPrefix_append_right

/-- info: 'SvelteStyle.isPrefix_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.isPrefix_refl

/-- info: 'SvelteStyle.cssAttrTest_testAttribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cssAttrTest_testAttribute

/-- info: 'SvelteStyle.testAttribute_ci' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.testAttribute_ci

/-- info: 'SvelteStyle.attributeMightMatch_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.attributeMightMatch_sound

/-- info: 'SvelteStyle.ancestorElements_frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ancestorElements_frame

/-- info: 'SvelteStyle.ancestorElements_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ancestorElements_block

/-- info: 'SvelteStyle.fragsElems_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.fragsElems_get

/-- info: 'SvelteStyle.rend_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rend_good

/-- info: 'SvelteStyle.good_treePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_treePos

/-- info: 'SvelteStyle.good_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_parent

/-- info: 'SvelteStyle.good_none_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_none_up

/-- info: 'SvelteStyle.good_anc_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_anc_src

/-- info: 'SvelteStyle.good_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_anc

/-- info: 'SvelteStyle.mS_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mS_plain

/-- info: 'SvelteStyle.amm_of_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.amm_of_attr

/-- info: 'SvelteStyle.simplesApply_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.simplesApply_fst

/-- info: 'SvelteStyle.simplesApply_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.simplesApply_sound

/-- info: 'SvelteStyle.mightApply_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mightApply_sound

/-- info: 'SvelteStyle.good_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_loc

/-- info: 'SvelteStyle.good_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_src

/-- info: 'SvelteStyle.applySelector_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.applySelector_sound

/-- info: 'SvelteStyle.Marks.used_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Marks.used_append

/-- info: 'SvelteStyle.Marks.used_empty'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Marks.used_empty'

/-- info: 'SvelteStyle.foldl_used_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.foldl_used_mono

/-- info: 'SvelteStyle.foldl_used_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.foldl_used_of

/-- info: 'SvelteStyle.plain_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.plain_rel

/-- info: 'SvelteStyle.truncate_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.truncate_plain

/-- info: 'SvelteStyle.rule_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rule_used

/-- info: 'SvelteStyle.rule_used_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rule_used_global

/-- info: 'SvelteStyle.plainRels_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.plainRels_mem

/-- info: 'SvelteStyle.prune_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound

/-- info: 'SvelteStyle.global_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.global_used

/-- info: 'SvelteStyle.prune_sound_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_scoped

/-- info: 'SvelteStyle.pavSound_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.pavSound_single

/-- info: 'SvelteStyle.attrsHyp_of_gather' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.attrsHyp_of_gather

/-- info: 'SvelteStyle.prune_sound_gather' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_gather

/-- info: 'SvelteStyle.Examples.t1_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Examples.t1_renders
