/-
  Annex D.6 (SvelteRender): axiom audit of the models of bindings, events and element directives
  (`SvelteRender/BindEventsDispatch.lean`, `SvelteRender/BindEventsBindings.lean`,
  `SvelteRender/BindEventsDirectives.lean`) and of the executable's oracle
  (`SvelteRender/BindEventsCommand.lean`, `oracle_laws`). Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
  for example `sorryAx` (sec-annex-d-lean-checking).
-/
import SvelteRender.BindEventsCommand
import SvelteRender.ActionOrder

/-- info: 'SvelteRender.BindEvents.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.Ext.refl

/-- info: 'SvelteRender.BindEvents.Ext.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.Ext.trans

/-- info: 'SvelteRender.BindEvents.Ext.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.Ext.mono

/-- info: 'SvelteRender.BindEvents.Ext.callH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.Ext.callH

/-- info: 'SvelteRender.BindEvents.Ext.foldl'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.Ext.foldl'

/-- info: 'SvelteRender.BindEvents.Ext.foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.Ext.foldl

/-- info: 'SvelteRender.BindEvents.ddelEntry_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddelEntry_log

/-- info: 'SvelteRender.BindEvents.ddelEntry_handledAt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddelEntry_handledAt

/-- info: 'SvelteRender.BindEvents.ddelEntry_stop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddelEntry_stop

/-- info: 'SvelteRender.BindEvents.wstep_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.wstep_ext

/-- info: 'SvelteRender.BindEvents.walk_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.walk_ext

/-- info: 'SvelteRender.BindEvents.ddelGo_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddelGo_ext

/-- info: 'SvelteRender.BindEvents.ddel_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddel_ext

/-- info: 'SvelteRender.BindEvents.invoke_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invoke_ext

/-- info: 'SvelteRender.BindEvents.invokeNode_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invokeNode_ext

/-- info: 'SvelteRender.BindEvents.capture_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.capture_first

/-- info: 'SvelteRender.BindEvents.nonbubbling_no_delegated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.nonbubbling_no_delegated

/-- info: 'SvelteRender.BindEvents.delegs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.delegs_append

/-- info: 'SvelteRender.BindEvents.wstep_delegs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.wstep_delegs

/-- info: 'SvelteRender.BindEvents.walk_delegs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.walk_delegs

/-- info: 'SvelteRender.BindEvents.ddelGo_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddelGo_inv

/-- info: 'SvelteRender.BindEvents.ddel_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddel_inv

/-- info: 'SvelteRender.BindEvents.invoke_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invoke_inv

/-- info: 'SvelteRender.BindEvents.Inv.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.Inv.mono

/-- info: 'SvelteRender.BindEvents.invokeNode_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invokeNode_inv

/-- info: 'SvelteRender.BindEvents.capture_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.capture_inv

/-- info: 'SvelteRender.BindEvents.bubble_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.bubble_inv

/-- info: 'SvelteRender.BindEvents.delegated_path_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.delegated_path_order

/-- info: 'SvelteRender.BindEvents.bubble_inv'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.bubble_inv'

/-- info: 'SvelteRender.BindEvents.split_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.split_after

/-- info: 'SvelteRender.BindEvents.native_before_delegated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.native_before_delegated

/-- info: 'SvelteRender.BindEvents.disabled_skipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.disabled_skipped

/-- info: 'SvelteRender.BindEvents.StopEq.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.StopEq.refl

/-- info: 'SvelteRender.BindEvents.StopEq.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.StopEq.trans

/-- info: 'SvelteRender.BindEvents.StopEq.callH' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.StopEq.callH

/-- info: 'SvelteRender.BindEvents.StopEq.of_log' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.StopEq.of_log

/-- info: 'SvelteRender.BindEvents.StopEq.foldl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.StopEq.foldl

/-- info: 'SvelteRender.BindEvents.wstep_stopEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.wstep_stopEq

/-- info: 'SvelteRender.BindEvents.walk_stopEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.walk_stopEq

/-- info: 'SvelteRender.BindEvents.ddel_stopEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddel_stopEq

/-- info: 'SvelteRender.BindEvents.invoke_stopEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invoke_stopEq

/-- info: 'SvelteRender.BindEvents.invokeNode_stopEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invokeNode_stopEq

/-- info: 'SvelteRender.BindEvents.domDispatch_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.domDispatch_phases

/-- info: 'SvelteRender.BindEvents.fold_first_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.fold_first_stop

/-- info: 'SvelteRender.BindEvents.stop_confines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.stop_confines

/-- info: 'SvelteRender.BindEvents.split_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.split_mid

/-- info: 'SvelteRender.BindEvents.wstep_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.wstep_log

/-- info: 'SvelteRender.BindEvents.no_stop_of_flag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.no_stop_of_flag

/-- info: 'SvelteRender.BindEvents.walk_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.walk_fresh

/-- info: 'SvelteRender.BindEvents.ddelGo_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddelGo_fresh

/-- info: 'SvelteRender.BindEvents.ddel_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.ddel_fresh

/-- info: 'SvelteRender.BindEvents.invoke_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invoke_fresh

/-- info: 'SvelteRender.BindEvents.invoke_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invoke_stopped

/-- info: 'SvelteRender.BindEvents.StopFlag.of_stopEq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.StopFlag.of_stopEq

/-- info: 'SvelteRender.BindEvents.invokeNode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invokeNode_clean

/-- info: 'SvelteRender.BindEvents.domDispatch_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.domDispatch_clean

/-- info: 'SvelteRender.BindEvents.stop_delegated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.stop_delegated

/-- info: 'SvelteRender.BindEvents.dispatch_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.dispatch_any

/-- info: 'SvelteRender.BindEvents.invokeNode_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.invokeNode_nil

/-- info: 'SvelteRender.BindEvents.walk_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.walk_nil

/-- info: 'SvelteRender.BindEvents.managed_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.managed_fold

/-- info: 'SvelteRender.BindEvents.getElem?_appPath_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.getElem?_appPath_el

/-- info: 'SvelteRender.BindEvents.getElem?_appPath_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.getElem?_appPath_root

/-- info: 'SvelteRender.BindEvents.getElem?_appPath_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.getElem?_appPath_gap

/-- info: 'SvelteRender.BindEvents.getElem?_appPath_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.getElem?_appPath_special

/-- info: 'SvelteRender.BindEvents.appPath_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.appPath_length

/-- info: 'SvelteRender.BindEvents.walk_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.walk_els

/-- info: 'SvelteRender.BindEvents.delegation_eq_dispatch'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.delegation_eq_dispatch'

/-- info: 'SvelteRender.BindEvents.delegation_eq_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.delegation_eq_dispatch

/-- info: 'SvelteRender.BindEvents.place_put_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.place_put_get

/-- info: 'SvelteRender.BindEvents.place_get_put' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.place_get_put

/-- info: 'SvelteRender.BindEvents.place_put_put' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.place_put_put

/-- info: 'SvelteRender.BindEvents.place_set_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.place_set_other

/-- info: 'SvelteRender.BindEvents.member_set_current_key' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.member_set_current_key

/-- info: 'SvelteRender.BindEvents.prop_chain' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.prop_chain

/-- info: 'SvelteRender.BindEvents.props_bound_wins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.props_bound_wins

/-- info: 'SvelteRender.BindEvents.twoWay_sync' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.twoWay_sync

/-- info: 'SvelteRender.BindEvents.user_roundtrip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.user_roundtrip

/-- info: 'SvelteRender.BindEvents.assign_roundtrip' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.assign_roundtrip

/-- info: 'SvelteRender.BindEvents.resync_shows_getter' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.resync_shows_getter

/-- info: 'SvelteRender.BindEvents.textValue_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.textValue_laws

/-- info: 'SvelteRender.BindEvents.numberValue_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.numberValue_laws

/-- info: 'SvelteRender.BindEvents.checked_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.checked_laws

/-- info: 'SvelteRender.BindEvents.content_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.content_laws

/-- info: 'SvelteRender.BindEvents.radioGroup_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.radioGroup_laws

/-- info: 'SvelteRender.BindEvents.checkboxGroup_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.checkboxGroup_laws

/-- info: 'SvelteRender.BindEvents.selectSingle_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.selectSingle_laws

/-- info: 'SvelteRender.BindEvents.readOnly_tracks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.readOnly_tracks

/-- info: 'SvelteRender.BindEvents.this_run_assigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.this_run_assigns

/-- info: 'SvelteRender.BindEvents.this_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.this_move

/-- info: 'SvelteRender.BindEvents.this_no_clobber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.this_no_clobber

/-- info: 'SvelteRender.BindEvents.hydrate_value_eq_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.hydrate_value_eq_mount

/-- info: 'SvelteRender.BindEvents.hydrate_value_user_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.hydrate_value_user_input

/-- info: 'SvelteRender.BindEvents.hydrate_checked_eq_mount' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.hydrate_checked_eq_mount

/-- info: 'SvelteRender.BindEvents.hydrate_checked_user_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.hydrate_checked_user_input

/-- info: 'SvelteRender.BindEvents.attach_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.attach_same

/-- info: 'SvelteRender.BindEvents.attach_change' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.attach_change

/-- info: 'SvelteRender.BindEvents.attach_to_falsy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.attach_to_falsy

/-- info: 'SvelteRender.BindEvents.calls_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.calls_append

/-- info: 'SvelteRender.BindEvents.cleanups_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.cleanups_append

/-- info: 'SvelteRender.BindEvents.attach_balanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.attach_balanced

/-- info: 'SvelteRender.BindEvents.alt_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.alt_append

/-- info: 'SvelteRender.BindEvents.alt_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.alt_step

/-- info: 'SvelteRender.BindEvents.attach_alternates' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.attach_alternates

/-- info: 'SvelteRender.BindEvents.actionUpdates_no_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.actionUpdates_no_call

/-- info: 'SvelteRender.BindEvents.action_called_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.action_called_once

/-- info: 'SvelteRender.BindEvents.action_first_update' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.action_first_update

/-- info: 'SvelteRender.BindEvents.action_update_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.action_update_iff

/-- info: 'SvelteRender.BindEvents.action_destroy_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.action_destroy_last

/-- info: 'SvelteRender.BindEvents.teardown_example' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.teardown_example

/-- info: 'SvelteRender.BindEvents.pre_eq_post_of_flat' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.pre_eq_post_of_flat

/-- info: 'SvelteRender.BindEvents.preL_eq_postL_of_flat' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.preL_eq_postL_of_flat

/-- info: 'SvelteRender.BindEvents.flatL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.flatL_append

/-- info: 'SvelteRender.BindEvents.flatL_leaves' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.flatL_leaves

/-- info: 'SvelteRender.BindEvents.effects_flat' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.effects_flat

/-- info: 'SvelteRender.BindEvents.effectsL_flat' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.effectsL_flat

/-- info: 'SvelteRender.BindEvents.destroy_order_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.destroy_order_eq

/-- info: 'SvelteRender.BindEvents.preL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.preL_append

/-- info: 'SvelteRender.BindEvents.preL_leaves' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.preL_leaves

/-- info: 'SvelteRender.BindEvents.children_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.children_first

/-- info: 'SvelteRender.BindEvents.svelte_element_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.svelte_element_first

/-- info: 'SvelteRender.BindEvents.order_example' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEvents.order_example

/-- info: 'SvelteRender.BindEvents.Cmd.oracle_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEvents.Cmd.oracle_laws

/-! ### SvelteRender.ActionOrder -/

/-- info: 'SvelteRender.ActionOrder.update_sees_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ActionOrder.update_sees_blocks

/-- info: 'SvelteRender.ActionOrder.batch_updates' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.ActionOrder.batch_updates

/-- info: 'SvelteRender.ActionOrder.order_matters' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.ActionOrder.order_matters
