/-
  Annex D.12 (SvelteElements): axiom audit of `SvelteElements/RendererInt.lean`
  (sec-annex-d-elements-rint): renderer programs derived from the client model. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the file is listed here
  (sec-annex-d-lean-checking).
-/
import SvelteElements.RendererInt

/-- info: 'SvelteElements.Ext.listenerCalls_mountNode' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.listenerCalls_mountNode

/-- info: 'SvelteElements.Ext.listenerCalls_mountList' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.listenerCalls_mountList

/-- info: 'SvelteElements.Ext.addsT_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.addsT_add

/-- info: 'SvelteElements.Ext.addsL_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.addsL_add

/-- info: 'SvelteElements.Ext.lisOf_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.lisOf_length

/-- info: 'SvelteElements.Ext.addsL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.addsL_append

/-- info: 'SvelteElements.Ext.adds_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.adds_count

/-- info: 'SvelteElements.Ext.adds_countL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.adds_countL

/-- info: 'SvelteElements.Ext.compiled_mount_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.compiled_mount_destroy

/-- info: 'SvelteElements.Ext.compiled_destroy_keeps_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.compiled_destroy_keeps_listeners

/-- info: 'SvelteElements.Ext.getAttr_setAttr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_setAttr

/-- info: 'SvelteElements.Ext.getAttr_remAttr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_remAttr

/-- info: 'SvelteElements.Ext.setAttrs_ref' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.setAttrs_ref

/-- info: 'SvelteElements.Ext.remsRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.remsRef

/-- info: 'SvelteElements.Ext.getAttr_none_of_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_none_of_not_mem

/-- info: 'SvelteElements.Ext.getAttr_some_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_some_mem

/-- info: 'SvelteElements.Ext.getAttr_of_mem_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_of_mem_nodup

/-- info: 'SvelteElements.Ext.attrPatch_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrPatch_ref

/-- info: 'SvelteElements.Ext.foldr_rem_calls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.foldr_rem_calls

/-- info: 'SvelteElements.Ext.attrPatch_calls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrPatch_calls

/-- info: 'SvelteElements.Ext.setAttrs_ref.getAttr_append_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.setAttrs_ref.getAttr_append_some

/-- info: 'SvelteElements.Ext.setAttrs_ref.getAttr_append_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.setAttrs_ref.getAttr_append_none

/-- info: 'SvelteElements.Ext.nodup_filter_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.nodup_filter_append

/-- info: 'SvelteElements.Ext.attrStep_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrStep_nodup

/-- info: 'SvelteElements.Ext.foldlM_attrStep_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.foldlM_attrStep_nodup

/-- info: 'SvelteElements.Ext.attrsOf_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrsOf_nodup

/-- info: 'SvelteElements.Ext.uNode_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.uNode_element

/-- info: 'SvelteElements.Ext.uNode_dynamic_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.uNode_dynamic_same

/-- info: 'SvelteElements.Ext.uNode_dynamic_same.bindOkEq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.uNode_dynamic_same.bindOkEq

/-- info: 'SvelteElements.Ext.attrPatch_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrPatch_update

/-- info: 'SvelteElements.Ext.attrPatch_update_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrPatch_update_dyn
