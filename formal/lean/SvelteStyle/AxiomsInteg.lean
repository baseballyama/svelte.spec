/-
  Annex D.8 (SvelteStyle): axiom audit of the theorems of the `Integ` files (`slot` attributes,
  `{@html ...}`, the markup of components and components that render their children more than
  once, sec-possibleelementsiblings, sec-prunestylesheet). Each `#guard_msgs` fails the build if a
  theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegTwice
import SvelteStyle.IntegExamples
import SvelteStyle.IntegCommand
import SvelteStyle.IntegNamed
import SvelteStyle.IntegExec

/-- info: 'SvelteStyle.Integ.rendI_of_rendA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_of_rendA

/-- info: 'SvelteStyle.Integ.ta_treePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.ta_treePos

/-- info: 'SvelteStyle.Integ.foreign_ta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foreign_ta

/-- info: 'SvelteStyle.Integ.around_ta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.around_ta

/-- info: 'SvelteStyle.Integ.inst_ta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.inst_ta

/-- info: 'SvelteStyle.Integ.rendI_ta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_ta

/-- info: 'SvelteStyle.Integ.goodI_of_rendersI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.goodI_of_rendersI

/-- info: 'SvelteStyle.Integ.scanOneS_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_el

/-- info: 'SvelteStyle.Integ.scanOneS_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_dyn

/-- info: 'SvelteStyle.Integ.scanOneS_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_cond

/-- info: 'SvelteStyle.Integ.scanOneS_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_each

/-- info: 'SvelteStyle.Integ.scanOneS_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_comp

/-- info: 'SvelteStyle.Integ.scanOneS_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_text

/-- info: 'SvelteStyle.Integ.scanOneS_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_html

/-- info: 'SvelteStyle.Integ.scanBwdS_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanBwdS_nil

/-- info: 'SvelteStyle.Integ.scanBwdS_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanBwdS_cons

/-- info: 'SvelteStyle.Integ.nestedOptS_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nestedOptS_none

/-- info: 'SvelteStyle.Integ.nestedOptS_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nestedOptS_some

/-- info: 'SvelteStyle.Integ.nestedFragsS_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nestedFragsS_cons

/-- info: 'SvelteStyle.Integ.nestedFragsS_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nestedFragsS_none

/-- info: 'SvelteStyle.Integ.nestedFragsS_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nestedFragsS_get

/-- info: 'SvelteStyle.Integ.scanOneS_stop_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_stop_def

/-- info: 'SvelteStyle.Integ.scanBwdS_stop_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanBwdS_stop_def

/-- info: 'SvelteStyle.Integ.scanOneS_nostop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanOneS_nostop

/-- info: 'SvelteStyle.Integ.scanBwdS_nostop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.scanBwdS_nostop

/-- info: 'SvelteStyle.Integ.foreign_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.foreign_src

/-- info: 'SvelteStyle.Integ.around_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.around_split

/-- info: 'SvelteStyle.Integ.nosrc_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.nosrc_mem

/-- info: 'SvelteStyle.Integ.mem_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mem_mid

/-- info: 'SvelteStyle.Integ.mem_mid2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mem_mid2

/-- info: 'SvelteStyle.Integ.rendI_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_def

/-- info: 'SvelteStyle.Integ.rendI_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_stop

/-- info: 'SvelteStyle.Integ.foreign_all_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foreign_all_src

/-- info: 'SvelteStyle.Integ.rendI_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_last

/-- info: 'SvelteStyle.Integ.psS_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psS_cons

/-- info: 'SvelteStyle.Integ.sibScanS_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibScanS_cons

/-- info: 'SvelteStyle.Integ.sibNodeS_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibNodeS_mem

/-- info: 'SvelteStyle.Integ.sibNodeS_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibNodeS_stop

/-- info: 'SvelteStyle.Integ.sibNodeS_nostop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibNodeS_nostop

/-- info: 'SvelteStyle.Integ.sibScanS_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibScanS_shift

/-- info: 'SvelteStyle.Integ.psS_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psS_zero

/-- info: 'SvelteStyle.Integ.psS_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psS_first

/-- info: 'SvelteStyle.Integ.psS_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psS_shift

/-- info: 'SvelteStyle.Integ.mem_nestedS_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mem_nestedS_each

/-- info: 'SvelteStyle.Integ.rendI_slot_nosrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_slot_nosrc

/-- info: 'SvelteStyle.Integ.rendI_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_walk

/-- info: 'SvelteStyle.Integ.nosrc_sparse' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nosrc_sparse

/-- info: 'SvelteStyle.Integ.sparse_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sparse_single

/-- info: 'SvelteStyle.Integ.foreign_fti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foreign_fti

/-- info: 'SvelteStyle.Integ.around_fti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.around_fti

/-- info: 'SvelteStyle.Integ.rendI_fti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_fti

/-- info: 'SvelteStyle.Integ.treePos_parentOKI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.treePos_parentOKI

/-- info: 'SvelteStyle.Integ.kidsPos_parentOKI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.kidsPos_parentOKI

/-- info: 'SvelteStyle.Integ.sibHypDoc_integ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibHypDoc_integ

/-- info: 'SvelteStyle.Integ.ancestorElements_adj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.ancestorElements_adj

/-- info: 'SvelteStyle.Integ.ancOf_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.ancOf_mem

/-- info: 'SvelteStyle.Integ.ancOf_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.ancOf_agree

/-- info: 'SvelteStyle.Integ.goodI_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.goodI_agree

/-- info: 'SvelteStyle.Integ.chain_of_docI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.chain_of_docI

/-- info: 'SvelteStyle.Integ.prune_sound_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_doc

/-- info: 'SvelteStyle.Integ.prune_sound_integ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_integ

/-- info: 'SvelteStyle.Integ.prune_sound_integ_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_integ_js

/-- info: 'SvelteStyle.IntegExamples.noAttrs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.noAttrs_ok

/-- info: 'SvelteStyle.IntegExamples.tSlot_rendersI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.tSlot_rendersI

/-- info: 'SvelteStyle.IntegExamples.tSlot_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.tSlot_kept

/-- info: 'SvelteStyle.IntegExamples.foreign_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.foreign_leaf

/-- info: 'SvelteStyle.IntegExamples.tW_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.tW_renders

/-- info: 'SvelteStyle.IntegExamples.tW_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.tW_kept

/-- info: 'SvelteStyle.IntegExamples.slotNested_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotNested_counter

/-- info: 'SvelteStyle.IntegExamples.slotAdjacent_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotAdjacent_counter

/-- info: 'SvelteStyle.IntegExamples.slotTop_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotTop_counter

/-- info: 'SvelteStyle.Integ.rendT_of_rendI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendT_of_rendI

/-- info: 'SvelteStyle.Integ.rendT_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendT_def

/-- info: 'SvelteStyle.Integ.rendT_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendT_stop

/-- info: 'SvelteStyle.Integ.rendT_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendT_last

/-- info: 'SvelteStyle.Integ.psT_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psT_cons

/-- info: 'SvelteStyle.Integ.psT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psT_zero

/-- info: 'SvelteStyle.Integ.psT_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psT_first

/-- info: 'SvelteStyle.Integ.psT_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psT_shift

/-- info: 'SvelteStyle.Integ.mem_nestedS_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mem_nestedS_comp

/-- info: 'SvelteStyle.Integ.rendT_slot_nosrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendT_slot_nosrc

/-- info: 'SvelteStyle.Integ.rendT_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendT_walk

/-- info: 'SvelteStyle.Integ.foreign_ftt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foreign_ftt

/-- info: 'SvelteStyle.Integ.around_ftt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.around_ftt

/-- info: 'SvelteStyle.Integ.rendT_ftt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendT_ftt

/-- info: 'SvelteStyle.Integ.treePos_parentOKT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.treePos_parentOKT

/-- info: 'SvelteStyle.Integ.kidsPos_parentOKT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.kidsPos_parentOKT

/-- info: 'SvelteStyle.Integ.sibHypDoc_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibHypDoc_twice

/-- info: 'SvelteStyle.Integ.rendT_ta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendT_ta

/-- info: 'SvelteStyle.Integ.goodI_of_rendersT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.goodI_of_rendersT

/-- info: 'SvelteStyle.Integ.prune_sound_twice_nosib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_twice_nosib

/-- info: 'SvelteStyle.Integ.prune_sound_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_twice

/-- info: 'SvelteStyle.Integ.psT_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.psT_sub

/-- info: 'SvelteStyle.Integ.sibHypDoc_twice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibHypDoc_twice_spec

/-- info: 'SvelteStyle.Integ.tTwice_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.tTwice_kept

/-- info: 'SvelteStyle.Integ.around_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.around_ne

/-- info: 'SvelteStyle.Integ.cssInt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.cssInt_sound

/-- info: 'SvelteStyle.Integ.documentI_rendersI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.documentI_rendersI

/-- info: 'SvelteStyle.Integ.flatMap_range_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.flatMap_range_succ

/-- info: 'SvelteStyle.Integ.foreign_leaf'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foreign_leaf'

/-- info: 'SvelteStyle.Integ.mark_around' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mark_around

/-- info: 'SvelteStyle.Integ.mark_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mark_foreign

/-- info: 'SvelteStyle.Integ.mark_info' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mark_info

/-- info: 'SvelteStyle.Integ.mark_rendI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mark_rendI

/-- info: 'SvelteStyle.Integ.renderI_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.renderI_frag

/-- info: 'SvelteStyle.Integ.renderI_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.renderI_frags

/-- info: 'SvelteStyle.Integ.renderI_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.renderI_node

/-- info: 'SvelteStyle.Integ.renderPickI_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.renderPickI_eq

/-- info: 'SvelteStyle.Integ.rendersN_of_rendersI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendersN_of_rendersI

/-- info: 'SvelteStyle.Integ.rendI_iter_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendI_iter_range

/-- info: 'SvelteStyle.Integ.rendN_of_rendI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendN_of_rendI

/-- info: 'SvelteStyle.IntegExamples.slotAdjacent_rendersN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotAdjacent_rendersN

/-- info: 'SvelteStyle.IntegExamples.slotAfter_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotAfter_renders

/-- info: 'SvelteStyle.IntegExamples.slotAttr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotAttr_ok

/-- info: 'SvelteStyle.IntegExamples.slotWrapPos_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.slotWrapPos_renders

/-- info: 'SvelteStyle.IntegExamples.tD_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.tD_default

/-- info: 'SvelteStyle.IntegExamples.tD_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.tD_div

/-- info: 'SvelteStyle.IntegExamples.tD_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.tD_named

/-- info: 'SvelteStyle.IntegExamples.tHr_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.IntegExamples.tHr_kept
