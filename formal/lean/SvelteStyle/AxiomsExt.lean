/-
  Annex D.8 (SvelteStyle): axiom audit of the theorems of ExtSiblings, ExtCounter,
  ExtZeroAnalysis and ExtZeroSiblings (the sibling search on templates with blocks,
  `svelte:element` and components, sec-possibleelementsiblings). Each `#guard_msgs` fails the
  build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.ExtZeroSiblings

/-- info: 'SvelteStyle.rendE_rendC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendE_rendC

/-- info: 'SvelteStyle.hasDef_allProbably' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.hasDef_allProbably

/-- info: 'SvelteStyle.hasDef_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.hasDef_append

/-- info: 'SvelteStyle.mem_allProbably' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mem_allProbably

/-- info: 'SvelteStyle.mem_ite_allProbably' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mem_ite_allProbably

/-- info: 'SvelteStyle.scanOneFix_el' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.scanOneFix_el

/-- info: 'SvelteStyle.scanOneFix_dyn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.scanOneFix_dyn

/-- info: 'SvelteStyle.scanOneFix_cond' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.scanOneFix_cond

/-- info: 'SvelteStyle.scanOneFix_each' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.scanOneFix_each

/-- info: 'SvelteStyle.scanOneFix_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.scanOneFix_comp

/-- info: 'SvelteStyle.scanOneFix_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scanOneFix_text

/-- info: 'SvelteStyle.scanBwdFix_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.scanBwdFix_nil

/-- info: 'SvelteStyle.scanBwdFix_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.scanBwdFix_cons

/-- info: 'SvelteStyle.nestedOptFix_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.nestedOptFix_none

/-- info: 'SvelteStyle.nestedOptFix_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.nestedOptFix_some

/-- info: 'SvelteStyle.nestedFragsFix_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.nestedFragsFix_nil

/-- info: 'SvelteStyle.nestedFragsFix_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.nestedFragsFix_cons

/-- info: 'SvelteStyle.nestedFragsFix_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.nestedFragsFix_none

/-- info: 'SvelteStyle.nestedFragsFix_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.nestedFragsFix_get

/-- info: 'SvelteStyle.scanOneFix_stop_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scanOneFix_stop_def

/-- info: 'SvelteStyle.scanBwdFix_stop_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scanBwdFix_stop_def

/-- info: 'SvelteStyle.scanOneFix_nostop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scanOneFix_nostop

/-- info: 'SvelteStyle.scanBwdFix_nostop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scanBwdFix_nostop

/-- info: 'SvelteStyle.scanT_nostop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.scanT_nostop

/-- info: 'SvelteStyle.rendE_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendE_def

/-- info: 'SvelteStyle.rendE_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendE_stop

/-- info: 'SvelteStyle.split_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.split_app

/-- info: 'SvelteStyle.single_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.single_split

/-- info: 'SvelteStyle.rendE_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendE_last

/-- info: 'SvelteStyle.ps_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ps_cons

/-- info: 'SvelteStyle.sibScan_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibScan_cons

/-- info: 'SvelteStyle.sibNode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibNode_eq

/-- info: 'SvelteStyle.sibNode_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibNode_stop

/-- info: 'SvelteStyle.sibNode_nostop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibNode_nostop

/-- info: 'SvelteStyle.sibScan_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibScan_shift

/-- info: 'SvelteStyle.before_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.before_succ

/-- info: 'SvelteStyle.before_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.before_zero

/-- info: 'SvelteStyle.ps_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ps_zero

/-- info: 'SvelteStyle.ps_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ps_first

/-- info: 'SvelteStyle.ps_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ps_shift

/-- info: 'SvelteStyle.mem_nestedFix_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.mem_nestedFix_each

/-- info: 'SvelteStyle.rendE_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendE_walk

/-- info: 'SvelteStyle.rendE_FTE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.rendE_FTE

/-- info: 'SvelteStyle.treePos_parentOKE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.treePos_parentOKE

/-- info: 'SvelteStyle.kidsPos_parentOKE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.kidsPos_parentOKE

/-- info: 'SvelteStyle.sibHypDoc_sib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.sibHypDoc_sib

/-- info: 'SvelteStyle.prune_sound_sib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_sib

/-- info: 'SvelteStyle.prune_sound_sib_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.prune_sound_sib_js

/-- info: 'SvelteStyle.ExtCounter.comb_next_beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.ExtCounter.comb_next_beq

/-- info: 'SvelteStyle.ExtCounter.tMix_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ExtCounter.tMix_renders

/-- info: 'SvelteStyle.ExtCounter.tMix_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ExtCounter.tMix_kept

/-- info: 'SvelteStyle.ExtCounter.twice_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ExtCounter.twice_counter

/-- info: 'SvelteStyle.ExtCounter.zero_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ExtCounter.zero_counter

/-- info: 'SvelteStyle.ExtCounter.slot_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ExtCounter.slot_counter

/-- info: 'SvelteStyle.ZeroFix.rendA_rendC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.rendA_rendC

/-- info: 'SvelteStyle.ZeroFix.scanOneFix_el' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanOneFix_el

/-- info: 'SvelteStyle.ZeroFix.scanOneFix_dyn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanOneFix_dyn

/-- info: 'SvelteStyle.ZeroFix.scanOneFix_cond' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanOneFix_cond

/-- info: 'SvelteStyle.ZeroFix.scanOneFix_each' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanOneFix_each

/-- info: 'SvelteStyle.ZeroFix.scanOneFix_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanOneFix_comp

/-- info: 'SvelteStyle.ZeroFix.scanOneFix_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanOneFix_text

/-- info: 'SvelteStyle.ZeroFix.scanBwdFix_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanBwdFix_nil

/-- info: 'SvelteStyle.ZeroFix.scanBwdFix_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanBwdFix_cons

/-- info: 'SvelteStyle.ZeroFix.nestedOptFix_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.nestedOptFix_none

/-- info: 'SvelteStyle.ZeroFix.nestedOptFix_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.nestedOptFix_some

/-- info: 'SvelteStyle.ZeroFix.nestedFragsFix_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.nestedFragsFix_nil

/-- info: 'SvelteStyle.ZeroFix.nestedFragsFix_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.nestedFragsFix_cons

/-- info: 'SvelteStyle.ZeroFix.nestedFragsFix_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.nestedFragsFix_none

/-- info: 'SvelteStyle.ZeroFix.nestedFragsFix_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.nestedFragsFix_get

/-- info: 'SvelteStyle.ZeroFix.scanOneFix_stop_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanOneFix_stop_def

/-- info: 'SvelteStyle.ZeroFix.scanBwdFix_stop_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanBwdFix_stop_def

/-- info: 'SvelteStyle.ZeroFix.scanOneFix_nostop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanOneFix_nostop

/-- info: 'SvelteStyle.ZeroFix.scanBwdFix_nostop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanBwdFix_nostop

/-- info: 'SvelteStyle.ZeroFix.scanT_nostop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.scanT_nostop

/-- info: 'SvelteStyle.ZeroFix.rendA_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.rendA_def

/-- info: 'SvelteStyle.ZeroFix.rendA_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.rendA_stop

/-- info: 'SvelteStyle.ZeroFix.rendA_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.rendA_last

/-- info: 'SvelteStyle.ZeroFix.ps_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.ps_cons

/-- info: 'SvelteStyle.ZeroFix.sibScan_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.sibScan_cons

/-- info: 'SvelteStyle.ZeroFix.sibNode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.sibNode_mem

/-- info: 'SvelteStyle.ZeroFix.sibNode_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.sibNode_stop

/-- info: 'SvelteStyle.ZeroFix.sibNode_nostop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.sibNode_nostop

/-- info: 'SvelteStyle.ZeroFix.sibScan_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.sibScan_shift

/-- info: 'SvelteStyle.ZeroFix.ps_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.ps_zero

/-- info: 'SvelteStyle.ZeroFix.ps_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.ps_first

/-- info: 'SvelteStyle.ZeroFix.ps_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.ps_shift

/-- info: 'SvelteStyle.ZeroFix.mem_nestedFix_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.mem_nestedFix_each

/-- info: 'SvelteStyle.ZeroFix.rendA_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.rendA_walk

/-- info: 'SvelteStyle.ZeroFix.rendA_FTE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.rendA_FTE

/-- info: 'SvelteStyle.ZeroFix.treePos_parentOKE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.treePos_parentOKE

/-- info: 'SvelteStyle.ZeroFix.kidsPos_parentOKE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.kidsPos_parentOKE

/-- info: 'SvelteStyle.ZeroFix.sibHypDoc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.sibHypDoc_zero

/-- info: 'SvelteStyle.ZeroFix.prune_sound_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.ZeroFix.prune_sound_zero
