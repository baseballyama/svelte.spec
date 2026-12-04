/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: axiom audit of `R17Slots.lean`,
  `R17SlotsOrder.lean`, `R17SlotsCommand.lean` and `R17SlotsExamples.lean`. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17SlotsCommand
import SvelteStyle.R17SlotsExamples

/-- info: 'SvelteStyle.Integ.groupU_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.groupU_nil

/-- info: 'SvelteStyle.Integ.slotU_eq_slotP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.slotU_eq_slotP

/-- info: 'SvelteStyle.Integ.pruneSlotU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.pruneSlotU_eq

/-- info: 'SvelteStyle.Integ.possibleSiblingsS_sub_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.possibleSiblingsS_sub_U

/-- info: 'SvelteStyle.Integ.combCands_ancOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.combCands_ancOf

/-- info: 'SvelteStyle.Integ.sib_grp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sib_grp

/-- info: 'SvelteStyle.Integ.groupU_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.groupU_mem

/-- info: 'SvelteStyle.Integ.sibHypDoc_namedU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibHypDoc_namedU

/-- info: 'SvelteStyle.Integ.prune_sound_namedU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_namedU

/-- info: 'SvelteStyle.Integ.prune_sound_integU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_integU

/-- info: 'SvelteStyle.Integ.lexLt_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lexLt_mid

/-- info: 'SvelteStyle.Integ.shareGo_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.shareGo_mid

/-- info: 'SvelteStyle.Integ.addrRev_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.addrRev_mid

/-- info: 'SvelteStyle.Integ.shareRe_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.shareRe_mid

/-- info: 'SvelteStyle.Integ.reorders_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.reorders_comp

/-- info: 'SvelteStyle.Integ.reorders_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.reorders_each

/-- info: 'SvelteStyle.Integ.lay_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_src

/-- info: 'SvelteStyle.Integ.rendX_suf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_suf

/-- info: 'SvelteStyle.Integ.ordR_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.ordR_left

/-- info: 'SvelteStyle.Integ.ordR_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.ordR_right

/-- info: 'SvelteStyle.Integ.pw_nosrc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.pw_nosrc

/-- info: 'SvelteStyle.Integ.pw_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.pw_pad

/-- info: 'SvelteStyle.Integ.pw_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.pw_all

/-- info: 'SvelteStyle.Integ.foreign_ordT' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foreign_ordT

/-- info: 'SvelteStyle.Integ.around_ord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.around_ord

/-- info: 'SvelteStyle.Integ.pw_inComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.pw_inComp

/-- info: 'SvelteStyle.Integ.lay_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_ord

/-- info: 'SvelteStyle.Integ.rendX_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_ord

/-- info: 'SvelteStyle.Integ.treePos_ord' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.treePos_ord

/-- info: 'SvelteStyle.Integ.kidsPos_ord' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.kidsPos_ord

/-- info: 'SvelteStyle.Integ.sib_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sib_order

/-- info: 'SvelteStyle.Integ.groupV_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.groupV_mem

/-- info: 'SvelteStyle.Integ.sibHypDoc_namedV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibHypDoc_namedV

/-- info: 'SvelteStyle.Integ.prune_sound_namedV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_namedV

/-- info: 'SvelteStyle.Integ.groupV_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.groupV_sub

/-- info: 'SvelteStyle.Integ.possibleSiblingsV_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.possibleSiblingsV_between

/-- info: 'SvelteStyle.Integ.slotV_eq_slotP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.slotV_eq_slotP

/-- info: 'SvelteStyle.Integ.pruneSlotV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.pruneSlotV_eq

/-- info: 'SvelteStyle.Integ.hasPassed_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.hasPassed_false

/-- info: 'SvelteStyle.Integ.cssSlots_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.cssSlots_sound

/-- info: 'SvelteStyle.Integ.cssSlots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.cssSlots_eq

/-- info: 'SvelteStyle.IntegExamples.attrsHyp_noExpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.attrsHyp_noExpr

/-- info: 'SvelteStyle.IntegExamples.slotTop_keptU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotTop_keptU

/-- info: 'SvelteStyle.IntegExamples.slotAdjacent_keptU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotAdjacent_keptU

/-- info: 'SvelteStyle.IntegExamples.slotTop_keptV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotTop_keptV

/-- info: 'SvelteStyle.IntegExamples.slotAdjacent_keptV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotAdjacent_keptV
