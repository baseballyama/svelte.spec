/-
  Annex D.8 (SvelteStyle): axiom audit of the theorems of FullFix, FullAnalysis, FullErrors,
  FullSheet, FullRuntime, FullPrune, FullSiblings and FullLiterals. Each `#guard_msgs` fails the
  build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullExamples

/-- info: 'SvelteStyle.unionJ_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.unionJ_mem

/-- info: 'SvelteStyle.falsy_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.falsy_prim

/-- info: 'SvelteStyle.gatherJ_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.gatherJ_sound

/-- info: 'SvelteStyle.gatherStr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.gatherStr_sound

/-- info: 'SvelteStyle.scopeSimplesFix_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scopeSimplesFix_id

/-- info: 'SvelteStyle.scopeRelsFix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scopeRelsFix_spec

/-- info: 'SvelteStyle.scope_matches_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scope_matches_fix

/-- info: 'SvelteStyle.needsScopeFix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.needsScopeFix_eq

/-- info: 'SvelteStyle.ammListP_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ammListP_old

/-- info: 'SvelteStyle.ammP_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ammP_old

/-- info: 'SvelteStyle.analysisP_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.analysisP_old

/-- info: 'SvelteStyle.pruneItemsP_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.pruneItemsP_old

/-- info: 'SvelteStyle.prune_old_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_old_eq

/-- info: 'SvelteStyle.cxsErrs_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cxsErrs_append

/-- info: 'SvelteStyle.cxsErrs_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cxsErrs_perm

/-- info: 'SvelteStyle.cxsNestCount_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cxsNestCount_append

/-- info: 'SvelteStyle.cxsNestCount_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cxsNestCount_perm

/-- info: 'SvelteStyle.nestException_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.nestException_perm

/-- info: 'SvelteStyle.isGlobalBlockRule_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.isGlobalBlockRule_perm

/-- info: 'SvelteStyle.listMixed_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.listMixed_perm

/-- info: 'SvelteStyle.bareGlobalErrs_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.bareGlobalErrs_len

/-- info: 'SvelteStyle.ruleErrs_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ruleErrs_perm

/-- info: 'SvelteStyle.ruleErrs_globalBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ruleErrs_globalBlock

/-- info: 'SvelteStyle.ruleErrs_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ruleErrs_leading

/-- info: 'SvelteStyle.ruleErrs_lone_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ruleErrs_lone_decl

/-- info: 'SvelteStyle.tokSplit_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.tokSplit_ne

/-- info: 'SvelteStyle.tokSplit_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.tokSplit_free

/-- info: 'SvelteStyle.tokSplit_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.tokSplit_len

/-- info: 'SvelteStyle.tokSplit_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.tokSplit_cons

/-- info: 'SvelteStyle.joinToks_tokSplit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.joinToks_tokSplit

/-- info: 'SvelteStyle.tokSplit_append_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.tokSplit_append_free

/-- info: 'SvelteStyle.tokSplit_joinToks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.tokSplit_joinToks

/-- info: 'SvelteStyle.kfValue_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfValue_tokens

/-- info: 'SvelteStyle.kfValue_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfValue_nil

/-- info: 'SvelteStyle.kfTok_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfTok_ref

/-- info: 'SvelteStyle.kfTok_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfTok_unknown

/-- info: 'SvelteStyle.kfEffName_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfEffName_scoped

/-- info: 'SvelteStyle.kfEffName_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfEffName_global

/-- info: 'SvelteStyle.kfEffName_inGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfEffName_inGlobal

/-- info: 'SvelteStyle.kfRules_kfItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfRules_kfItems

/-- info: 'SvelteStyle.kfSheet_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfSheet_rules

/-- info: 'SvelteStyle.animValues_kfItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.animValues_kfItems

/-- info: 'SvelteStyle.kfSheet_anim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfSheet_anim

/-- info: 'SvelteStyle.append_dash_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.append_dash_inj

/-- info: 'SvelteStyle.kfScopedName_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfScopedName_inj

/-- info: 'SvelteStyle.kfScopedName_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfScopedName_ne

/-- info: 'SvelteStyle.appendStyles_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.appendStyles_mem

/-- info: 'SvelteStyle.appendStyles_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.appendStyles_mono

/-- info: 'SvelteStyle.cssRunOps_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.cssRunOps_mono

/-- info: 'SvelteStyle.injected_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.injected_present

/-- info: 'SvelteStyle.cssRunOps_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cssRunOps_nodup

/-- info: 'SvelteStyle.external_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.external_none

/-- info: 'SvelteStyle.appendTarget_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.appendTarget_ne

/-- info: 'SvelteStyle.mem_firstOcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mem_firstOcc

/-- info: 'SvelteStyle.nodup_firstOcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.nodup_firstOcc

/-- info: 'SvelteStyle.serverHead_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.serverHead_spec

/-- info: 'SvelteStyle.nested_style_analyzed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.nested_style_analyzed

/-- info: 'SvelteStyle.styleGet_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.styleGet_remove

/-- info: 'SvelteStyle.styleGet_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.styleGet_append

/-- info: 'SvelteStyle.styleGet_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.styleGet_set

/-- info: 'SvelteStyle.applyCustomProps_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.applyCustomProps_get

/-- info: 'SvelteStyle.cpExpected_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cpExpected_of_mem

/-- info: 'SvelteStyle.customProps_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.customProps_last

/-- info: 'SvelteStyle.propsPassed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.propsPassed_spec

/-- info: 'SvelteStyle.wrapperOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.wrapperOf_spec

/-- info: 'SvelteStyle.rendC_of_rend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendC_of_rend

/-- info: 'SvelteStyle.rendC_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendC_good

/-- info: 'SvelteStyle.good_of_rendersC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_of_rendersC

/-- info: 'SvelteStyle.ammListP_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ammListP_sound

/-- info: 'SvelteStyle.ammP_of_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ammP_of_attr

/-- info: 'SvelteStyle.marks_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.marks_any

/-- info: 'SvelteStyle.chain_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.chain_apply

/-- info: 'SvelteStyle.okFirst_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.okFirst_len

/-- info: 'SvelteStyle.mAny_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mAny_exists

/-- info: 'SvelteStyle.truncate_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.truncate_nil

/-- info: 'SvelteStyle.okFirst_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.okFirst_global

/-- info: 'SvelteStyle.okSimple_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.okSimple_root

/-- info: 'SvelteStyle.truncate_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.truncate_single

/-- info: 'SvelteStyle.simplesApplyP_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.simplesApplyP_sound

/-- info: 'SvelteStyle.mightApplyP_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mightApplyP_sound

/-- info: 'SvelteStyle.ok_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ok_rel

/-- info: 'SvelteStyle.truncate_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.truncate_ok

/-- info: 'SvelteStyle.chain_of_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.chain_of_doc

/-- info: 'SvelteStyle.rule_usedP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rule_usedP

/-- info: 'SvelteStyle.prune_sound_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_ext

/-- info: 'SvelteStyle.prune_sound_ext_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_ext_old

/-- info: 'SvelteStyle.prune_sound_ext_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_ext_fix

/-- info: 'SvelteStyle.gatherFix_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.gatherFix_sound

/-- info: 'SvelteStyle.pavSoundFix_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.pavSoundFix_single

/-- info: 'SvelteStyle.prune_sound_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_js

/-- info: 'SvelteStyle.toJWith_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.toJWith_nil

/-- info: 'SvelteStyle.possibleValuesFixWith_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.possibleValuesFixWith_nil

/-- info: 'SvelteStyle.pruneFixWith_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.pruneFixWith_nil

/-- info: 'SvelteStyle.pavSoundFixWith_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.pavSoundFixWith_single

/-- info: 'SvelteStyle.prune_sound_flat_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_flat_js

/-- info: 'SvelteStyle.treePos_up' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.treePos_up

/-- info: 'SvelteStyle.kidsPos_up' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.kidsPos_up

/-- info: 'SvelteStyle.treePos_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.treePos_trans

/-- info: 'SvelteStyle.kidsPos_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.kidsPos_trans

/-- info: 'SvelteStyle.kidsPos_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.kidsPos_mem

/-- info: 'SvelteStyle.mem_treePos_parent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.mem_treePos_parent

/-- info: 'SvelteStyle.mem_treePos_of_up' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.mem_treePos_of_up

/-- info: 'SvelteStyle.ancestors_up' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ancestors_up

/-- info: 'SvelteStyle.agreeCtx_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.agreeCtx_refl

/-- info: 'SvelteStyle.good_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.good_agree

/-- info: 'SvelteStyle.ancestors_agree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ancestors_agree

/-- info: 'SvelteStyle.prevAux_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prevAux_mem

/-- info: 'SvelteStyle.prevAux_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.prevAux_get

/-- info: 'SvelteStyle.sib_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sib_agree

/-- info: 'SvelteStyle.fragElems_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.fragElems_mid

/-- info: 'SvelteStyle.kfSheet_renamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfSheet_renamed

/-- info: 'SvelteStyle.kfSheet_per_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kfSheet_per_component

/-- info: 'SvelteStyle.flatList_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.flatList_mem

/-- info: 'SvelteStyle.rendC_flat_srcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendC_flat_srcs

/-- info: 'SvelteStyle.rendC_FT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendC_FT

/-- info: 'SvelteStyle.treePos_parentOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.treePos_parentOK

/-- info: 'SvelteStyle.kidsPos_parentOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kidsPos_parentOK

/-- info: 'SvelteStyle.refsFrom_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.refsFrom_get

/-- info: 'SvelteStyle.cntEl_take_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.cntEl_take_mono

/-- info: 'SvelteStyle.cntEl_take_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.cntEl_take_succ

/-- info: 'SvelteStyle.sibScan_mem_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibScan_mem_sub

/-- info: 'SvelteStyle.sibScan_mem_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibScan_mem_next

/-- info: 'SvelteStyle.mem_possibleSiblingsFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mem_possibleSiblingsFix

/-- info: 'SvelteStyle.sibHypDoc_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibHypDoc_flat

/-- info: 'SvelteStyle.prune_sound_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_flat

/-- info: 'SvelteStyle.FlatExample.tIP_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.FlatExample.tIP_renders
