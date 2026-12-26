/-
  Annex D (SvelteElements): axiom audit of the package 02-markup-08, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteElements.Pkg02Markup08Destroy
import SvelteElements.Pkg02Markup08Examples

/-- info: 'SvelteElements.Pkg02Markup08.new_mList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.new_mList

/-- info: 'SvelteElements.Pkg02Markup08.lookupKey_item' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.lookupKey_item

/-- info: 'SvelteElements.Pkg02Markup08.reuse_item' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.reuse_item

/-- info: 'SvelteElements.Pkg02Markup08.mapR_items' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.mapR_items

/-- info: 'SvelteElements.Pkg02Markup08.uNode_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.uNode_step

/-- info: 'SvelteElements.Pkg02Markup08.uList_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.uList_step

/-- info: 'SvelteElements.Pkg02Markup08.update_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.update_step

/-- info: 'SvelteElements.Pkg02Markup08.step_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.step_ids

/-- info: 'SvelteElements.Pkg02Markup08.stepL_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.stepL_ids

/-- info: 'SvelteElements.Pkg02Markup08.stepI_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.stepI_ids

/-- info: 'SvelteElements.Pkg02Markup08.stepF_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.stepF_ids

/-- info: 'SvelteElements.Pkg02Markup08.ids_item' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.ids_item

/-- info: 'SvelteElements.Pkg02Markup08.destroys_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.destroys_sub

/-- info: 'SvelteElements.Pkg02Markup08.destroysL_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.destroysL_sub

/-- info: 'SvelteElements.Pkg02Markup08.item_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.item_eq

/-- info: 'SvelteElements.Pkg02Markup08.item_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.item_nodup

/-- info: 'SvelteElements.Pkg02Markup08.stepI_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.stepI_mem

/-- info: 'SvelteElements.Pkg02Markup08.destroys_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.destroys_gone

/-- info: 'SvelteElements.Pkg02Markup08.destroysL_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.destroysL_gone

/-- info: 'SvelteElements.Pkg02Markup08.nodeIdsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.nodeIdsL_append

/-- info: 'SvelteElements.Pkg02Markup08.mkNode_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.mkNode_ids

/-- info: 'SvelteElements.Pkg02Markup08.dom_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.dom_ids

/-- info: 'SvelteElements.Pkg02Markup08.domL_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.domL_ids

/-- info: 'SvelteElements.Pkg02Markup08.destroyed_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.destroyed_removed

/-- info: 'SvelteElements.Pkg02Markup08.unmount_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg02Markup08.unmount_removes
