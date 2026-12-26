/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed.
-/
import SvelteStyle.Pkg17Styling07Examples

/-- info: 'SvelteStyle.Pkg17Styling07.selsRep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.selsRep

/-- info: 'SvelteStyle.Pkg17Styling07.relsRep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.relsRep

/-- info: 'SvelteStyle.Pkg17Styling07.cxsRep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.cxsRep

/-- info: 'SvelteStyle.Pkg17Styling07.repR_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.repR_none

/-- info: 'SvelteStyle.Pkg17Styling07.repL_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.repL_none

/-- info: 'SvelteStyle.Pkg17Styling07.rep_args' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.rep_args

/-- info: 'SvelteStyle.Pkg17Styling07.repR_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.repR_append

/-- info: 'SvelteStyle.Pkg17Styling07.repR_reverse' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.repR_reverse

/-- info: 'SvelteStyle.Pkg17Styling07.repL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.repL_append

/-- info: 'SvelteStyle.Pkg17Styling07.mCmp_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mCmp_rep

/-- info: 'SvelteStyle.Pkg17Styling07.mRels_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mRels_prefix

/-- info: 'SvelteStyle.Pkg17Styling07.mRels_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mRels_den

/-- info: 'SvelteStyle.Pkg17Styling07.den_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_append

/-- info: 'SvelteStyle.Pkg17Styling07.den_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_some

/-- info: 'SvelteStyle.Pkg17Styling07.Vs_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.Vs_append

/-- info: 'SvelteStyle.Pkg17Styling07.den_addTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_addTo

/-- info: 'SvelteStyle.Pkg17Styling07.V_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.V_flat

/-- info: 'SvelteStyle.Pkg17Styling07.Vs_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.Vs_one

/-- info: 'SvelteStyle.Pkg17Styling07.den_putS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_putS

/-- info: 'SvelteStyle.Pkg17Styling07.den_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_put

/-- info: 'SvelteStyle.Pkg17Styling07.Vs_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.Vs_nil

/-- info: 'SvelteStyle.Pkg17Styling07.den_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_isSome

/-- info: 'SvelteStyle.Pkg17Styling07.den_putRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_putRel

/-- info: 'SvelteStyle.Pkg17Styling07.same_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.same_refl

/-- info: 'SvelteStyle.Pkg17Styling07.same_scS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.same_scS

/-- info: 'SvelteStyle.Pkg17Styling07.scSs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scSs_eq

/-- info: 'SvelteStyle.Pkg17Styling07.dSs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.dSs_eq

/-- info: 'SvelteStyle.Pkg17Styling07.V_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.V_star

/-- info: 'SvelteStyle.Pkg17Styling07.V_scopeMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.V_scopeMod

/-- info: 'SvelteStyle.Pkg17Styling07.viewOf_scopeMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.viewOf_scopeMod

/-- info: 'SvelteStyle.Pkg17Styling07.plug_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.plug_true

/-- info: 'SvelteStyle.Pkg17Styling07.plug_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.plug_test

/-- info: 'SvelteStyle.Pkg17Styling07.enter_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.enter_true

/-- info: 'SvelteStyle.Pkg17Styling07.addScope_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.addScope_at

/-- info: 'SvelteStyle.Pkg17Styling07.scopeAt_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scopeAt_same

/-- info: 'SvelteStyle.Pkg17Styling07.enter_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.enter_scope

/-- info: 'SvelteStyle.Pkg17Styling07.mAny_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mAny_append

/-- info: 'SvelteStyle.Pkg17Styling07.mHas_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mHas_any

/-- info: 'SvelteStyle.Pkg17Styling07.one_elems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.one_elems

/-- info: 'SvelteStyle.Pkg17Styling07.global_not_logical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_not_logical

/-- info: 'SvelteStyle.Pkg17Styling07.den_scS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_scS

/-- info: 'SvelteStyle.Pkg17Styling07.den_scL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_scL

/-- info: 'SvelteStyle.Pkg17Styling07.den_scR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_scR

/-- info: 'SvelteStyle.Pkg17Styling07.den_scSs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.den_scSs

/-- info: 'SvelteStyle.Pkg17Styling07.noNest_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.noNest_rep

/-- info: 'SvelteStyle.Pkg17Styling07.noNest_cxs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.noNest_cxs

/-- info: 'SvelteStyle.Pkg17Styling07.noNest_rels'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.noNest_rels'

/-- info: 'SvelteStyle.Pkg17Styling07.noNest_sels'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.noNest_sels'

/-- info: 'SvelteStyle.Pkg17Styling07.desugar_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.desugar_matches

/-- info: 'SvelteStyle.Pkg17Styling07.selsHasNest_any' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.selsHasNest_any

/-- info: 'SvelteStyle.Pkg17Styling07.relsHasNest_any' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.relsHasNest_any

/-- info: 'SvelteStyle.Pkg17Styling07.cxsHasNest_any' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.cxsHasNest_any

/-- info: 'SvelteStyle.Pkg17Styling07.N_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.N_append

/-- info: 'SvelteStyle.Pkg17Styling07.N_reverse' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.N_reverse

/-- info: 'SvelteStyle.Pkg17Styling07.N_addTo' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.N_addTo

/-- info: 'SvelteStyle.Pkg17Styling07.addTo_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.addTo_ne

/-- info: 'SvelteStyle.Pkg17Styling07.view_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.view_nest

/-- info: 'SvelteStyle.Pkg17Styling07.N_putS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.N_putS

/-- info: 'SvelteStyle.Pkg17Styling07.N_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.N_put

/-- info: 'SvelteStyle.Pkg17Styling07.bare_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.bare_starts

/-- info: 'SvelteStyle.Pkg17Styling07.isDesc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.isDesc

/-- info: 'SvelteStyle.Pkg17Styling07.N_putRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.N_putRel

/-- info: 'SvelteStyle.Pkg17Styling07.oneArg_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.oneArg_nest

/-- info: 'SvelteStyle.Pkg17Styling07.addScope_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.addScope_nest

/-- info: 'SvelteStyle.Pkg17Styling07.loneArgs_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.loneArgs_some

/-- info: 'SvelteStyle.Pkg17Styling07.nest_scS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nest_scS

/-- info: 'SvelteStyle.Pkg17Styling07.nest_scL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nest_scL

/-- info: 'SvelteStyle.Pkg17Styling07.nest_scR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nest_scR

/-- info: 'SvelteStyle.Pkg17Styling07.nest_scSs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nest_scSs

/-- info: 'SvelteStyle.Pkg17Styling07.eff_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.eff_matches

/-- info: 'SvelteStyle.Pkg17Styling07.glob_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.glob_other

/-- info: 'SvelteStyle.Pkg17Styling07.glob_lone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.glob_lone

/-- info: 'SvelteStyle.Pkg17Styling07.put_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.put_plain

/-- info: 'SvelteStyle.Pkg17Styling07.putRel_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.putRel_plain

/-- info: 'SvelteStyle.Pkg17Styling07.receives_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.receives_nil

/-- info: 'SvelteStyle.Pkg17Styling07.scS_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scS_id

/-- info: 'SvelteStyle.Pkg17Styling07.scL_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scL_id

/-- info: 'SvelteStyle.Pkg17Styling07.scR_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scR_id

/-- info: 'SvelteStyle.Pkg17Styling07.scSs_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scSs_id

/-- info: 'SvelteStyle.Pkg17Styling07.effSel_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.effSel_plain

/-- info: 'SvelteStyle.Pkg17Styling07.dS_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.dS_plain

/-- info: 'SvelteStyle.Pkg17Styling07.dR_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.dR_append

/-- info: 'SvelteStyle.Pkg17Styling07.foldl_plug' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.foldl_plug

/-- info: 'SvelteStyle.Pkg17Styling07.dR_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.dR_step

/-- info: 'SvelteStyle.Pkg17Styling07.globSs_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.globSs_mem

/-- info: 'SvelteStyle.Pkg17Styling07.plain_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.plain_single

/-- info: 'SvelteStyle.Pkg17Styling07.plain_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.plain_starts

/-- info: 'SvelteStyle.Pkg17Styling07.allows_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.allows_plain

/-- info: 'SvelteStyle.Pkg17Styling07.dR_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.dR_plain

/-- info: 'SvelteStyle.Pkg17Styling07.only_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.only_iff

/-- info: 'SvelteStyle.Pkg17Styling07.lin_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_congr

/-- info: 'SvelteStyle.Pkg17Styling07.lin_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_id

/-- info: 'SvelteStyle.Pkg17Styling07.lin_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_comp

/-- info: 'SvelteStyle.Pkg17Styling07.lin_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_foldl

/-- info: 'SvelteStyle.Pkg17Styling07.lin_andS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_andS

/-- info: 'SvelteStyle.Pkg17Styling07.lin_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_grow

/-- info: 'SvelteStyle.Pkg17Styling07.lin_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_plain

/-- info: 'SvelteStyle.Pkg17Styling07.lin_plug' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_plug

/-- info: 'SvelteStyle.Pkg17Styling07.lin_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_enter

/-- info: 'SvelteStyle.Pkg17Styling07.lin_dR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lin_dR

/-- info: 'SvelteStyle.Pkg17Styling07.leads_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.leads_nil

/-- info: 'SvelteStyle.Pkg17Styling07.dR_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.dR_iff

/-- info: 'SvelteStyle.Pkg17Styling07.related_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.related_nil

/-- info: 'SvelteStyle.Pkg17Styling07.related_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.related_some

/-- info: 'SvelteStyle.Pkg17Styling07.scope_descendant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scope_descendant

/-- info: 'SvelteStyle.Pkg17Styling07.scope_descendant_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scope_descendant_any

/-- info: 'SvelteStyle.Pkg17Styling07.receives_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.receives_free

/-- info: 'SvelteStyle.Pkg17Styling07.free_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.free_S

/-- info: 'SvelteStyle.Pkg17Styling07.free_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.free_L

/-- info: 'SvelteStyle.Pkg17Styling07.free_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.free_R

/-- info: 'SvelteStyle.Pkg17Styling07.free_Ss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.free_Ss

/-- info: 'SvelteStyle.Pkg17Styling07.receives_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.receives_global

/-- info: 'SvelteStyle.Pkg17Styling07.single_N' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.single_N

/-- info: 'SvelteStyle.Pkg17Styling07.silent_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.silent_S

/-- info: 'SvelteStyle.Pkg17Styling07.silent_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.silent_L

/-- info: 'SvelteStyle.Pkg17Styling07.silent_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.silent_R

/-- info: 'SvelteStyle.Pkg17Styling07.silent_Ss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.silent_Ss

/-- info: 'SvelteStyle.Pkg17Styling07.global_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_head

/-- info: 'SvelteStyle.Pkg17Styling07.glob_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.glob_S

/-- info: 'SvelteStyle.Pkg17Styling07.glob_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.glob_L

/-- info: 'SvelteStyle.Pkg17Styling07.glob_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.glob_R

/-- info: 'SvelteStyle.Pkg17Styling07.glob_Ss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.glob_Ss

/-- info: 'SvelteStyle.Pkg17Styling07.dR_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.dR_cons

/-- info: 'SvelteStyle.Pkg17Styling07.fn_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.fn_step

/-- info: 'SvelteStyle.Pkg17Styling07.global_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_fn

/-- info: 'SvelteStyle.Pkg17Styling07.global_fn_compound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_fn_compound

/-- info: 'SvelteStyle.Pkg17Styling07.global_fn_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_fn_list

/-- info: 'SvelteStyle.Pkg17Styling07.dR_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.dR_isSome

/-- info: 'SvelteStyle.Pkg17Styling07.block_inline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.block_inline

/-- info: 'SvelteStyle.Pkg17Styling07.block_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.block_nested

/-- info: 'SvelteStyle.Pkg17Styling07.global_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_root

/-- info: 'SvelteStyle.Pkg17Styling07.allows_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.allows_nest

/-- info: 'SvelteStyle.Pkg17Styling07.amp_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.amp_some

/-- info: 'SvelteStyle.Pkg17Styling07.nesting_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nesting_scope

/-- info: 'SvelteStyle.Pkg17Styling07.elems_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.elems_eq

/-- info: 'SvelteStyle.Pkg17Styling07.nesting_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nesting_implicit

/-- info: 'SvelteStyle.Pkg17Styling07.mem_canR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_canR

/-- info: 'SvelteStyle.Pkg17Styling07.mem_canSs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_canSs

/-- info: 'SvelteStyle.Pkg17Styling07.mem_canL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_canL

/-- info: 'SvelteStyle.Pkg17Styling07.mem_canN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_canN

/-- info: 'SvelteStyle.Pkg17Styling07.truncate_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.truncate_sub

/-- info: 'SvelteStyle.Pkg17Styling07.can_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.can_sub

/-- info: 'SvelteStyle.Pkg17Styling07.inV_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.inV_append

/-- info: 'SvelteStyle.Pkg17Styling07.inV_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.inV_none

/-- info: 'SvelteStyle.Pkg17Styling07.inV_foldl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.inV_foldl

/-- info: 'SvelteStyle.Pkg17Styling07.inV_collect' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.inV_collect

/-- info: 'SvelteStyle.Pkg17Styling07.inV_someOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.inV_someOf

/-- info: 'SvelteStyle.Pkg17Styling07.inV_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.inV_ite

/-- info: 'SvelteStyle.Pkg17Styling07.can_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.can_matching

/-- info: 'SvelteStyle.Pkg17Styling07.marks_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.marks_in

/-- info: 'SvelteStyle.Pkg17Styling07.prune_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.prune_in

/-- info: 'SvelteStyle.Pkg17Styling07.nodup_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nodup_apart

/-- info: 'SvelteStyle.Pkg17Styling07.ids_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.ids_sub

/-- info: 'SvelteStyle.Pkg17Styling07.ids_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.ids_apart

/-- info: 'SvelteStyle.Pkg17Styling07.can_ids_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.can_ids_S

/-- info: 'SvelteStyle.Pkg17Styling07.can_ids_N' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.can_ids_N

/-- info: 'SvelteStyle.Pkg17Styling07.can_ids_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.can_ids_L

/-- info: 'SvelteStyle.Pkg17Styling07.can_ids_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.can_ids_R

/-- info: 'SvelteStyle.Pkg17Styling07.can_ids_Ss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.can_ids_Ss

/-- info: 'SvelteStyle.Pkg17Styling07.can_not_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.can_not_silent

/-- info: 'SvelteStyle.Pkg17Styling07.flatMap_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.flatMap_inj

/-- info: 'SvelteStyle.Pkg17Styling07.flatMap_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.flatMap_nodup

/-- info: 'SvelteStyle.Pkg17Styling07.marked_can' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.marked_can

/-- info: 'SvelteStyle.Pkg17Styling07.silent_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.silent_unmarked

/-- info: 'SvelteStyle.Pkg17Styling07.after_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.after_mem

/-- info: 'SvelteStyle.Pkg17Styling07.after_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.after_drop

/-- info: 'SvelteStyle.Pkg17Styling07.after_like' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.after_like

/-- info: 'SvelteStyle.Pkg17Styling07.after_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.after_unmarked

/-- info: 'SvelteStyle.Pkg17Styling07.sSels_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.sSels_app

/-- info: 'SvelteStyle.Pkg17Styling07.sRels_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.sRels_app

/-- info: 'SvelteStyle.Pkg17Styling07.sRels_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.sRels_rev

/-- info: 'SvelteStyle.Pkg17Styling07.sRels_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.sRels_one

/-- info: 'SvelteStyle.Pkg17Styling07.addTo_spc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.addTo_spc

/-- info: 'SvelteStyle.Pkg17Styling07.view_spc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.view_spc

/-- info: 'SvelteStyle.Pkg17Styling07.putS_spc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.putS_spc

/-- info: 'SvelteStyle.Pkg17Styling07.put_spc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.put_spc

/-- info: 'SvelteStyle.Pkg17Styling07.putRel_spc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.putRel_spc

/-- info: 'SvelteStyle.Pkg17Styling07.addScope_spc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.addScope_spc

/-- info: 'SvelteStyle.Pkg17Styling07.starts_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.starts_scoped

/-- info: 'SvelteStyle.Pkg17Styling07.bumped_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.bumped_S

/-- info: 'SvelteStyle.Pkg17Styling07.bumped_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.bumped_L

/-- info: 'SvelteStyle.Pkg17Styling07.bumped_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.bumped_R

/-- info: 'SvelteStyle.Pkg17Styling07.bumped_Ss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.bumped_Ss

/-- info: 'SvelteStyle.Pkg17Styling07.root_specificity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.root_specificity

/-- info: 'SvelteStyle.Pkg17Styling07.scopedSs_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scopedSs_app

/-- info: 'SvelteStyle.Pkg17Styling07.scopedR_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scopedR_app

/-- info: 'SvelteStyle.Pkg17Styling07.scopedR_rev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scopedR_rev

/-- info: 'SvelteStyle.Pkg17Styling07.scopedL_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scopedL_app

/-- info: 'SvelteStyle.Pkg17Styling07.addTo_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.addTo_clean

/-- info: 'SvelteStyle.Pkg17Styling07.view_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.view_clean

/-- info: 'SvelteStyle.Pkg17Styling07.putS_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.putS_clean

/-- info: 'SvelteStyle.Pkg17Styling07.put_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.put_clean

/-- info: 'SvelteStyle.Pkg17Styling07.putRel_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.putRel_clean

/-- info: 'SvelteStyle.Pkg17Styling07.clean_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.clean_S

/-- info: 'SvelteStyle.Pkg17Styling07.clean_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.clean_L

/-- info: 'SvelteStyle.Pkg17Styling07.clean_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.clean_R

/-- info: 'SvelteStyle.Pkg17Styling07.clean_Ss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.clean_Ss

/-- info: 'SvelteStyle.Pkg17Styling07.args_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.args_clean

/-- info: 'SvelteStyle.Pkg17Styling07.scC_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scC_clean

/-- info: 'SvelteStyle.Pkg17Styling07.scC_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scC_plain

/-- info: 'SvelteStyle.Pkg17Styling07.flat_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.flat_plain

/-- info: 'SvelteStyle.Pkg17Styling07.unwrapI_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.unwrapI_plain

/-- info: 'SvelteStyle.Pkg17Styling07.flat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.flat_clean

/-- info: 'SvelteStyle.Pkg17Styling07.unwrapI_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.unwrapI_clean

/-- info: 'SvelteStyle.Pkg17Styling07.flat_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.flat_eff

/-- info: 'SvelteStyle.Pkg17Styling07.inGlobal_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.inGlobal_css

/-- info: 'SvelteStyle.Pkg17Styling07.ruleAt_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.ruleAt_all

/-- info: 'SvelteStyle.Pkg17Styling07.lone_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lone_used

/-- info: 'SvelteStyle.Pkg17Styling07.global_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_block

/-- info: 'SvelteStyle.Pkg17Styling07.nestR_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nestR_app

/-- info: 'SvelteStyle.Pkg17Styling07.lone_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lone_long

/-- info: 'SvelteStyle.Pkg17Styling07.global_block_prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_block_prefixed

/-- info: 'SvelteStyle.Pkg17Styling07.applies_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.applies_marked

/-- info: 'SvelteStyle.Pkg17Styling07.might_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.might_scoped

/-- info: 'SvelteStyle.Pkg17Styling07.argIds_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.argIds_deep

/-- info: 'SvelteStyle.Pkg17Styling07.kept_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.kept_args

/-- info: 'SvelteStyle.Pkg17Styling07.startsBlock_isGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.startsBlock_isGlobal

/-- info: 'SvelteStyle.Pkg17Styling07.allows_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.allows_free

/-- info: 'SvelteStyle.Pkg17Styling07.argIdsRels_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.argIdsRels_mem

/-- info: 'SvelteStyle.Pkg17Styling07.global_block_inline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_block_inline

/-- info: 'SvelteStyle.Pkg17Styling07.global_block_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_block_nested

/-- info: 'SvelteStyle.Pkg17Styling07.silentR_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.silentR_mid

/-- info: 'SvelteStyle.Pkg17Styling07.global_fn_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_fn_marks

/-- info: 'SvelteStyle.Pkg17Styling07.root_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.root_marked

/-- info: 'SvelteStyle.Pkg17Styling07.effItemsG_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.effItemsG_sub

/-- info: 'SvelteStyle.Pkg17Styling07.effItemsG_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.effItemsG_here

/-- info: 'SvelteStyle.Pkg17Styling07.kept_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.kept_applies

/-- info: 'SvelteStyle.Pkg17Styling07.fwd_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.fwd_marks

/-- info: 'SvelteStyle.Pkg17Styling07.cR_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.cR_length

/-- info: 'SvelteStyle.Pkg17Styling07.hasArg_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.hasArg_marks

/-- info: 'SvelteStyle.Pkg17Styling07.has_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.has_marks

/-- info: 'SvelteStyle.Pkg17Styling07.root_has_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.root_has_scoped

/-- info: 'SvelteStyle.Pkg17Styling07.kept_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.kept_block

/-- info: 'SvelteStyle.Pkg17Styling07.nested_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.nested_applies

/-- info: 'SvelteStyle.Pkg17Styling07.effItemsG_lone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.effItemsG_lone

/-- info: 'SvelteStyle.Pkg17Styling07.ruleAt_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.ruleAt_in

/-- info: 'SvelteStyle.Pkg17Styling07.lone_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lone_applies

/-- info: 'SvelteStyle.Pkg17Styling07.Reached.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.Reached.mono

/-- info: 'SvelteStyle.Pkg17Styling07.apply_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.apply_reached

/-- info: 'SvelteStyle.Pkg17Styling07.takeWhile_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.takeWhile_all

/-- info: 'SvelteStyle.Pkg17Styling07.root_has_anywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.root_has_anywhere

/-- info: 'SvelteStyle.Pkg17Styling07.mem_idsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_idsL

/-- info: 'SvelteStyle.Pkg17Styling07.mem_idsSs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_idsSs

/-- info: 'SvelteStyle.Pkg17Styling07.mem_idsR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_idsR

/-- info: 'SvelteStyle.Pkg17Styling07.mem_silentL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_silentL

/-- info: 'SvelteStyle.Pkg17Styling07.mem_silentSs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_silentSs

/-- info: 'SvelteStyle.Pkg17Styling07.mem_silentR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_silentR

/-- info: 'SvelteStyle.Pkg17Styling07.mem_silentN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.mem_silentN

/-- info: 'SvelteStyle.Pkg17Styling07.silent_idsSs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.silent_idsSs

/-- info: 'SvelteStyle.Pkg17Styling07.silent_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.silent_args

/-- info: 'SvelteStyle.Pkg17Styling07.inArgs_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.inArgs_occ

/-- info: 'SvelteStyle.Pkg17Styling07.global_fn_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_fn_args

/-- info: 'SvelteStyle.Pkg17Styling07.argElems_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.argElems_plain

/-- info: 'SvelteStyle.Pkg17Styling07.global_fn_list_args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.global_fn_list_args

/-- info: 'SvelteStyle.Pkg17Styling07.lone_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.lone_glob

/-- info: 'SvelteStyle.Pkg17Styling07.scopedI_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.scopedI_app

/-- info: 'SvelteStyle.Pkg17Styling07.noDecl_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.noDecl_scoped

/-- info: 'SvelteStyle.Pkg17Styling07.cssItems_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.cssItems_app

/-- info: 'SvelteStyle.Pkg17Styling07.noDecl_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.noDecl_css

/-- info: 'SvelteStyle.Pkg17Styling07.propsOf_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.propsOf_app

/-- info: 'SvelteStyle.Pkg17Styling07.noDecl_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.noDecl_props

/-- info: 'SvelteStyle.Pkg17Styling07.unwrapI_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling07.unwrapI_props
