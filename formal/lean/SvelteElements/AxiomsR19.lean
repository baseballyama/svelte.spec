/-
  Annex D.12 (SvelteElements): axiom audit of the files `SvelteElements/R19*.lean` (area "r19":
  listeners added with `once` on custom element hosts, DOM and component dispatches). Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of these files is listed here
  (sec-annex-d-lean-checking, sec-annex-d-elements-r19).
-/

import SvelteElements.R19Once

/-- info: 'SvelteElements.CE.R19.xfirst_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xfirst_dom

/-- info: 'SvelteElements.CE.R19.xlife_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xlife_dom

/-- info: 'SvelteElements.CE.R19.xfirst_nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xfirst_nd

/-- info: 'SvelteElements.CE.R19.xlife_nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xlife_nd

/-- info: 'SvelteElements.CE.R19.nd_xpost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.nd_xpost

/-- info: 'SvelteElements.CE.R19.nd_xstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.nd_xstep

/-- info: 'SvelteElements.CE.R19.nd_dispatchC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.nd_dispatchC

/-- info: 'SvelteElements.CE.R19.domCalls_lsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.domCalls_lsOf

/-- info: 'SvelteElements.CE.R19.domFire_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.domFire_path

/-- info: 'SvelteElements.CE.R19.domFire_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.domFire_nested

/-- info: 'SvelteElements.CE.R19.mem_domCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.mem_domCalls

/-- info: 'SvelteElements.CE.R19.mem_domCalls_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.mem_domCalls_entry

/-- info: 'SvelteElements.CE.R19.ostep_domFire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.ostep_domFire

/-- info: 'SvelteElements.CE.R19.xstep_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xstep_dom

/-- info: 'SvelteElements.CE.R19.mem_addDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.mem_addDom

/-- info: 'SvelteElements.CE.R19.mem_addDom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.mem_addDom_iff

/-- info: 'SvelteElements.CE.R19.ostep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.ostep_inv

/-- info: 'SvelteElements.CE.R19.orun_cons_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.orun_cons_ok

/-- info: 'SvelteElements.CE.R19.orun_cons_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.orun_cons_eq

/-- info: 'SvelteElements.CE.R19.orun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.orun_inv

/-- info: 'SvelteElements.CE.R19.once_sub_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.once_sub_dom

/-- info: 'SvelteElements.CE.R19.orun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.orun_append

/-- info: 'SvelteElements.CE.R19.orun_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.orun_split

/-- info: 'SvelteElements.CE.R19.ostep_not_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.ostep_not_add

/-- info: 'SvelteElements.CE.R19.orun_not_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.orun_not_add

/-- info: 'SvelteElements.CE.R19.ostep_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.ostep_keep

/-- info: 'SvelteElements.CE.R19.orun_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.orun_keep

/-- info: 'SvelteElements.CE.R19.once_dom_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.once_dom_once

/-- info: 'SvelteElements.CE.R19.xrunT_cons_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xrunT_cons_eq

/-- info: 'SvelteElements.CE.R19.orun_xrun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.orun_xrun

/-- info: 'SvelteElements.CE.R19.comp_fire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.comp_fire

/-- info: 'SvelteElements.CE.R19.xops_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xops_append

/-- info: 'SvelteElements.CE.R19.xactive_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xactive_append

/-- info: 'SvelteElements.CE.R19.xactive_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xactive_keep

/-- info: 'SvelteElements.CE.R19.xops_no_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.xops_no_remove

/-- info: 'SvelteElements.CE.R19.once_comp_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.once_comp_called

/-- info: 'SvelteElements.CE.R19.once_dom_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.once_dom_comp

/-- info: 'SvelteElements.CE.R19.comp_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.comp_sim

/-- info: 'SvelteElements.CE.R19.comp_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R19.comp_same
