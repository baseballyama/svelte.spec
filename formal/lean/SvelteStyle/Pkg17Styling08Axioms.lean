/-
  Axiom audit of the modules `Pkg17Styling08*.lean` (Annex D.8, work package 17-styling-08): only
  standard axioms.
-/
import SvelteStyle.Pkg17Styling08Examples

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.add_zero' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.add_zero

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.zero_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.zero_add

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.add_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.add_assoc

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.add_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.add_comm

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.max_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.max_zero

/-- info: 'SvelteStyle.Pkg17Styling08.Gain.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Gain.refl

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.le_add

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.cls_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.cls_add

/-- info: 'SvelteStyle.Pkg17Styling08.Gain.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Gain.add

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.le_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.le_total

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.le_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.le_refl

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.le_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.le_antisymm

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.le_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.le_trans

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.le_max_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.le_max_left

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.le_max_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.le_max_right

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.max_le' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.max_le

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.cls_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.cls_mono

/-- info: 'SvelteStyle.Pkg17Styling08.Spc.max_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Spc.max_cls

/-- info: 'SvelteStyle.Pkg17Styling08.Gain.max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Gain.max

/-- info: 'SvelteStyle.Pkg17Styling08.Gain.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Gain.mono

/-- info: 'SvelteStyle.Pkg17Styling08.Gain.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Gain.eq_zero

/-- info: 'SvelteStyle.Pkg17Styling08.fld_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.fld_append

/-- info: 'SvelteStyle.Pkg17Styling08.fldR_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.fldR_append

/-- info: 'SvelteStyle.Pkg17Styling08.fldR_reverse' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.fldR_reverse

/-- info: 'SvelteStyle.Pkg17Styling08.addScope_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.addScope_split

/-- info: 'SvelteStyle.Pkg17Styling08.fld_addScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.fld_addScope

/-- info: 'SvelteStyle.Pkg17Styling08.fld_unwrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.fld_unwrap

/-- info: 'SvelteStyle.Pkg17Styling08.fldR_scopeGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.fldR_scopeGlobal

/-- info: 'SvelteStyle.Pkg17Styling08.sSels_fld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.sSels_fld

/-- info: 'SvelteStyle.Pkg17Styling08.sRels_fld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.sRels_fld

/-- info: 'SvelteStyle.Pkg17Styling08.bSels_fld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bSels_fld

/-- info: 'SvelteStyle.Pkg17Styling08.bRels_fld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bRels_fld

/-- info: 'SvelteStyle.Pkg17Styling08.uSels_fld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.uSels_fld

/-- info: 'SvelteStyle.Pkg17Styling08.uRels_fld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.uRels_fld

/-- info: 'SvelteStyle.Pkg17Styling08.nSels_fld' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nSels_fld

/-- info: 'SvelteStyle.Pkg17Styling08.nRels_fld' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nRels_fld

/-- info: 'SvelteStyle.Pkg17Styling08.pcKind_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.pcKind_max

/-- info: 'SvelteStyle.Pkg17Styling08.pcKind_where' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.pcKind_where

/-- info: 'SvelteStyle.Pkg17Styling08.s_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.s_ok

/-- info: 'SvelteStyle.Pkg17Styling08.b_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.b_ok

/-- info: 'SvelteStyle.Pkg17Styling08.u_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.u_ok

/-- info: 'SvelteStyle.Pkg17Styling08.n_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.n_ok

/-- info: 'SvelteStyle.Pkg17Styling08.sRels_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.sRels_global

/-- info: 'SvelteStyle.Pkg17Styling08.bRels_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bRels_global

/-- info: 'SvelteStyle.Pkg17Styling08.uRels_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.uRels_global

/-- info: 'SvelteStyle.Pkg17Styling08.nRels_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nRels_global

/-- info: 'SvelteStyle.Pkg17Styling08.scopeMod_measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeMod_measures

/-- info: 'SvelteStyle.Pkg17Styling08.gidOk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.gidOk_append

/-- info: 'SvelteStyle.Pkg17Styling08.gidOk_of_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.gidOk_of_wf

/-- info: 'SvelteStyle.Pkg17Styling08.unwrap_measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.unwrap_measures

/-- info: 'SvelteStyle.Pkg17Styling08.scoped_measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scoped_measures

/-- info: 'SvelteStyle.Pkg17Styling08.scopeSimpleFix_logical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeSimpleFix_logical

/-- info: 'SvelteStyle.Pkg17Styling08.scopeSimpleFix_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeSimpleFix_other

/-- info: 'SvelteStyle.Pkg17Styling08.rootHostOnly_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.rootHostOnly_scope

/-- info: 'SvelteStyle.Pkg17Styling08.allOut_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.allOut_scope

/-- info: 'SvelteStyle.Pkg17Styling08.allOut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.allOut_zero

/-- info: 'SvelteStyle.Pkg17Styling08.gidOk_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.gidOk_scope

/-- info: 'SvelteStyle.Pkg17Styling08.bS_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bS_wf

/-- info: 'SvelteStyle.Pkg17Styling08.wRels_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.wRels_args

/-- info: 'SvelteStyle.Pkg17Styling08.gain_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.gain_simple

/-- info: 'SvelteStyle.Pkg17Styling08.gain_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.gain_list

/-- info: 'SvelteStyle.Pkg17Styling08.gain_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.gain_rels

/-- info: 'SvelteStyle.Pkg17Styling08.gain_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.gain_sels

/-- info: 'SvelteStyle.Pkg17Styling08.drop_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.drop_simple

/-- info: 'SvelteStyle.Pkg17Styling08.drop_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.drop_list

/-- info: 'SvelteStyle.Pkg17Styling08.drop_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.drop_rels

/-- info: 'SvelteStyle.Pkg17Styling08.drop_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.drop_sels

/-- info: 'SvelteStyle.Pkg17Styling08.nest_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nest_simple

/-- info: 'SvelteStyle.Pkg17Styling08.nest_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nest_list

/-- info: 'SvelteStyle.Pkg17Styling08.nest_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nest_rels

/-- info: 'SvelteStyle.Pkg17Styling08.nest_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nest_sels

/-- info: 'SvelteStyle.Pkg17Styling08.noNest_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.noNest_simple

/-- info: 'SvelteStyle.Pkg17Styling08.noNest_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.noNest_list

/-- info: 'SvelteStyle.Pkg17Styling08.noNest_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.noNest_rels

/-- info: 'SvelteStyle.Pkg17Styling08.noNest_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.noNest_sels

/-- info: 'SvelteStyle.Pkg17Styling08.desugar_specificity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.desugar_specificity

/-- info: 'SvelteStyle.Pkg17Styling08.scopeCxFix_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeCxFix_rels

/-- info: 'SvelteStyle.Pkg17Styling08.scopeGlobalRel_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeGlobalRel_ne

/-- info: 'SvelteStyle.Pkg17Styling08.scopeRelsFix_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeRelsFix_ne

/-- info: 'SvelteStyle.Pkg17Styling08.scope_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_ne_nil

/-- info: 'SvelteStyle.Pkg17Styling08.scope_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_gain

/-- info: 'SvelteStyle.Pkg17Styling08.bumped_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bumped_simple

/-- info: 'SvelteStyle.Pkg17Styling08.bumped_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bumped_list

/-- info: 'SvelteStyle.Pkg17Styling08.bumped_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bumped_rels

/-- info: 'SvelteStyle.Pkg17Styling08.bumped_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bumped_sels

/-- info: 'SvelteStyle.Pkg17Styling08.uni_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.uni_simple

/-- info: 'SvelteStyle.Pkg17Styling08.uni_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.uni_list

/-- info: 'SvelteStyle.Pkg17Styling08.uni_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.uni_rels

/-- info: 'SvelteStyle.Pkg17Styling08.uni_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.uni_sels

/-- info: 'SvelteStyle.Pkg17Styling08.bumped_uni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bumped_uni

/-- info: 'SvelteStyle.Pkg17Styling08.bRels_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.bRels_reverse

/-- info: 'SvelteStyle.Pkg17Styling08.uRels_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.uRels_reverse

/-- info: 'SvelteStyle.Pkg17Styling08.scopedAsClass_bumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopedAsClass_bumps

/-- info: 'SvelteStyle.Pkg17Styling08.scopedAsClass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopedAsClass_one

/-- info: 'SvelteStyle.Pkg17Styling08.scope_specificity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_specificity

/-- info: 'SvelteStyle.Pkg17Styling08.scope_specificity_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_specificity_kept

/-- info: 'SvelteStyle.Pkg17Styling08.scope_specificity_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_specificity_nested

/-- info: 'SvelteStyle.Pkg17Styling08.out_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.out_simple

/-- info: 'SvelteStyle.Pkg17Styling08.out_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.out_list

/-- info: 'SvelteStyle.Pkg17Styling08.out_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.out_rels

/-- info: 'SvelteStyle.Pkg17Styling08.out_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.out_sels

/-- info: 'SvelteStyle.Pkg17Styling08.scope_specificity_unscoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_specificity_unscoped

/-- info: 'SvelteStyle.Pkg17Styling08.scopeRelsFix_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeRelsFix_append

/-- info: 'SvelteStyle.Pkg17Styling08.scopeSimplesFix_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeSimplesFix_append

/-- info: 'SvelteStyle.Pkg17Styling08.scoped_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scoped_args

/-- info: 'SvelteStyle.Pkg17Styling08.scoped_arguments_specificity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scoped_arguments_specificity

/-- info: 'SvelteStyle.Pkg17Styling08.scope_specificity_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_specificity_is

/-- info: 'SvelteStyle.Pkg17Styling08.scopeGlobalRel_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeGlobalRel_keep

/-- info: 'SvelteStyle.Pkg17Styling08.scopeRelsFix_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeRelsFix_keep

/-- info: 'SvelteStyle.Pkg17Styling08.scope_where_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_where_shape

/-- info: 'SvelteStyle.Pkg17Styling08.mem_unwrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.mem_unwrap

/-- info: 'SvelteStyle.Pkg17Styling08.scope_receives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_receives

/-- info: 'SvelteStyle.Pkg17Styling08.scopeListFix_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeListFix_eq_map

/-- info: 'SvelteStyle.Pkg17Styling08.scopeRelsFix_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scopeRelsFix_parent

/-- info: 'SvelteStyle.Pkg17Styling08.mAny_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.mAny_any

/-- info: 'SvelteStyle.Pkg17Styling08.scope_where_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_where_matches

/-- info: 'SvelteStyle.Pkg17Styling08.scope_where_specificity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.scope_where_specificity

/-- info: 'SvelteStyle.Pkg17Styling08.drop_nil_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.drop_nil_simple

/-- info: 'SvelteStyle.Pkg17Styling08.drop_nil_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.drop_nil_list

/-- info: 'SvelteStyle.Pkg17Styling08.drop_nil_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.drop_nil_rels

/-- info: 'SvelteStyle.Pkg17Styling08.drop_nil_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.drop_nil_sels

/-- info: 'SvelteStyle.Pkg17Styling08.effCx_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.effCx_nil

/-- info: 'SvelteStyle.Pkg17Styling08.effItemsU_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.effItemsU_fix

/-- info: 'SvelteStyle.Pkg17Styling08.effectiveU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.effectiveU_eq

/-- info: 'SvelteStyle.Pkg17Styling08.nestSpc_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nestSpc_map

/-- info: 'SvelteStyle.Pkg17Styling08.map_effSpc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.map_effSpc

/-- info: 'SvelteStyle.Pkg17Styling08.lone_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.lone_head

/-- info: 'SvelteStyle.Pkg17Styling08.nested_specificity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.nested_specificity

/-- info: 'SvelteStyle.Pkg17Styling08.local_rule_specificity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.local_rule_specificity

/-- info: 'SvelteStyle.Pkg17Styling08.mem_effItemsU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.mem_effItemsU

/-- info: 'SvelteStyle.Pkg17Styling08.global_nested_specificity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.global_nested_specificity

/-- info: 'SvelteStyle.Pkg17Styling08.winner_most_specific' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.winner_most_specific

/-- info: 'SvelteStyle.Pkg17Styling08.Examples.twice_gains_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Examples.twice_gains_two

/-- info: 'SvelteStyle.Pkg17Styling08.syn_bS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.syn_bS

/-- info: 'SvelteStyle.Pkg17Styling08.syn_bList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.syn_bList

/-- info: 'SvelteStyle.Pkg17Styling08.syn_bRels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.syn_bRels

/-- info: 'SvelteStyle.Pkg17Styling08.syn_bSels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.syn_bSels

/-- info: 'SvelteStyle.Pkg17Styling08.startsBlock_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.startsBlock_global

/-- info: 'SvelteStyle.Pkg17Styling08.args_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.args_start

/-- info: 'SvelteStyle.Pkg17Styling08.syn_wfS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.syn_wfS

/-- info: 'SvelteStyle.Pkg17Styling08.syn_wfList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.syn_wfList

/-- info: 'SvelteStyle.Pkg17Styling08.syn_wfRels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.syn_wfRels

/-- info: 'SvelteStyle.Pkg17Styling08.syn_wfSels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.syn_wfSels

/-- info: 'SvelteStyle.Pkg17Styling08.synList_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.synList_mem

/-- info: 'SvelteStyle.Pkg17Styling08.cxsErrs_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.cxsErrs_mem

/-- info: 'SvelteStyle.Pkg17Styling08.globIds_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.globIds_mem

/-- info: 'SvelteStyle.Pkg17Styling08.argIds_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.argIds_mem

/-- info: 'SvelteStyle.Pkg17Styling08.head_of_errs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.head_of_errs

/-- info: 'SvelteStyle.Pkg17Styling08.wfItems_of_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.wfItems_of_errors

/-- info: 'SvelteStyle.Pkg17Styling08.wf_of_sheetErrors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.wf_of_sheetErrors

/-- info: 'SvelteStyle.Pkg17Styling08.Marks.rels_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.Marks.rels_append

/-- info: 'SvelteStyle.Pkg17Styling08.foldl_append_rels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.foldl_append_rels

/-- info: 'SvelteStyle.Pkg17Styling08.apply_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.apply_marks

/-- info: 'SvelteStyle.Pkg17Styling08.zipIdx_filter_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.zipIdx_filter_last

/-- info: 'SvelteStyle.Pkg17Styling08.combsOk_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.combsOk_get

/-- info: 'SvelteStyle.Pkg17Styling08.startsBlock_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.startsBlock_false

/-- info: 'SvelteStyle.Pkg17Styling08.truncate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.truncate_spec

/-- info: 'SvelteStyle.Pkg17Styling08.isGlobalFM_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.isGlobalFM_comb

/-- info: 'SvelteStyle.Pkg17Styling08.matching_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.matching_spec

/-- info: 'SvelteStyle.Pkg17Styling08.matching_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.matching_marks

/-- info: 'SvelteStyle.Pkg17Styling08.mapM_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.mapM_none

/-- info: 'SvelteStyle.Pkg17Styling08.ordinary_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.ordinary_named

/-- info: 'SvelteStyle.Pkg17Styling08.where_args_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.where_args_marked

/-- info: 'SvelteStyle.Pkg17Styling08.foldl_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.foldl_mono

/-- info: 'SvelteStyle.Pkg17Styling08.foldl_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.foldl_of

/-- info: 'SvelteStyle.Pkg17Styling08.prune_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.prune_here

/-- info: 'SvelteStyle.Pkg17Styling08.prune_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.prune_nested

/-- info: 'SvelteStyle.Pkg17Styling08.prune_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.prune_at

/-- info: 'SvelteStyle.Pkg17Styling08.plainRel_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.plainRel_needs

/-- info: 'SvelteStyle.Pkg17Styling08.matching_lone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.matching_lone

/-- info: 'SvelteStyle.Pkg17Styling08.apply_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.apply_last

/-- info: 'SvelteStyle.Pkg17Styling08.where_args_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.where_args_scoped

/-- info: 'SvelteStyle.Pkg17Styling08.GlobalAt.ruleAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.GlobalAt.ruleAt

/-- info: 'SvelteStyle.Pkg17Styling08.lone_not_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.lone_not_block

/-- info: 'SvelteStyle.Pkg17Styling08.sub_effItemsU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.sub_effItemsU

/-- info: 'SvelteStyle.Pkg17Styling08.GlobalAt.effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.GlobalAt.effective

/-- info: 'SvelteStyle.Pkg17Styling08.wf_rulesIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.wf_rulesIn

/-- info: 'SvelteStyle.Pkg17Styling08.GlobalAt.wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.GlobalAt.wf

/-- info: 'SvelteStyle.Pkg17Styling08.global_nested_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling08.global_nested_scoped
