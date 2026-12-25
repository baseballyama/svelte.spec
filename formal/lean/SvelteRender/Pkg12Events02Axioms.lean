/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg12Events02*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed here.
-/
import SvelteRender.Pkg12Events02Examples

/-- info: 'SvelteRender.Pkg12Events02.addRootP_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.addRootP_map

/-- info: 'SvelteRender.Pkg12Events02.addRootsP_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.addRootsP_map

/-- info: 'SvelteRender.Pkg12Events02.addRootsP_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.addRootsP_ok

/-- info: 'SvelteRender.Pkg12Events02.listenLs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.listenLs_ok

/-- info: 'SvelteRender.Pkg12Events02.listenLs_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.listenLs_sync

/-- info: 'SvelteRender.Pkg12Events02.PInv.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.init

/-- info: 'SvelteRender.Pkg12Events02.Page.register_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Page.register_doc

/-- info: 'SvelteRender.Pkg12Events02.PInv.register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.register

/-- info: 'SvelteRender.Pkg12Events02.mem_setDel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.mem_setDel

/-- info: 'SvelteRender.Pkg12Events02.PInv.setDelegated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.setDelegated

/-- info: 'SvelteRender.Pkg12Events02.PInv.updListeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.updListeners

/-- info: 'SvelteRender.Pkg12Events02.PInv.addListener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.addListener

/-- info: 'SvelteRender.Pkg12Events02.PInv.removeSpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.removeSpread

/-- info: 'SvelteRender.Pkg12Events02.PInv.attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.attach

/-- info: 'SvelteRender.Pkg12Events02.PInv.applySpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.applySpread

/-- info: 'SvelteRender.Pkg12Events02.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.step_ok

/-- info: 'SvelteRender.Pkg12Events02.PInv.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.move

/-- info: 'SvelteRender.Pkg12Events02.upd_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.upd_same

/-- info: 'SvelteRender.Pkg12Events02.PInv.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.fresh

/-- info: 'SvelteRender.Pkg12Events02.PInv.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.PInv.step

/-- info: 'SvelteRender.Pkg12Events02.preach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.preach_inv

/-- info: 'SvelteRender.Pkg12Events02.callFn_called' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.callFn_called

/-- info: 'SvelteRender.Pkg12Events02.CallsOK.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.CallsOK.congr

/-- info: 'SvelteRender.Pkg12Events02.xcall_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xcall_ok

/-- info: 'SvelteRender.Pkg12Events02.xdstep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xdstep_ok

/-- info: 'SvelteRender.Pkg12Events02.xwalk_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xwalk_ok

/-- info: 'SvelteRender.Pkg12Events02.xdgo_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xdgo_ok

/-- info: 'SvelteRender.Pkg12Events02.xddel_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xddel_ok

/-- info: 'SvelteRender.Pkg12Events02.xinvoke_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xinvoke_ok

/-- info: 'SvelteRender.Pkg12Events02.xfold_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xfold_ok

/-- info: 'SvelteRender.Pkg12Events02.xinvokeNode_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xinvokeNode_ok

/-- info: 'SvelteRender.Pkg12Events02.xnodes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xnodes_ok

/-- info: 'SvelteRender.Pkg12Events02.xdispatch_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xdispatch_ok

/-- info: 'SvelteRender.Pkg12Events02.xdispatch_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.xdispatch_base

/-- info: 'SvelteRender.Pkg12Events02.page_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.page_sync

/-- info: 'SvelteRender.Pkg12Events02.page_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.page_dispatch

/-- info: 'SvelteRender.Pkg12Events02.calls_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.calls_eq

/-- info: 'SvelteRender.Pkg12Events02.calls_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.calls_from

/-- info: 'SvelteRender.Pkg12Events02.canceled_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.canceled_eq

/-- info: 'SvelteRender.Pkg12Events02.upTo_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.upTo_none

/-- info: 'SvelteRender.Pkg12Events02.adds_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.adds_nil

/-- info: 'SvelteRender.Pkg12Events02.adds_adds' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.adds_adds

/-- info: 'SvelteRender.Pkg12Events02.call_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.call_eq

/-- info: 'SvelteRender.Pkg12Events02.dstep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.dstep_eq

/-- info: 'SvelteRender.Pkg12Events02.delCall_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.delCall_one

/-- info: 'SvelteRender.Pkg12Events02.walkL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.walkL_eq

/-- info: 'SvelteRender.Pkg12Events02.mem_upTo' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.mem_upTo

/-- info: 'SvelteRender.Pkg12Events02.mem_walkCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.mem_walkCalls

/-- info: 'SvelteRender.Pkg12Events02.walk_stoppedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.walk_stoppedAt

/-- info: 'SvelteRender.Pkg12Events02.ddel_stoppedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.ddel_stoppedAt

/-- info: 'SvelteRender.Pkg12Events02.ddel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.ddel_eq

/-- info: 'SvelteRender.Pkg12Events02.ownCall_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.ownCall_one

/-- info: 'SvelteRender.Pkg12Events02.invokeI_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.invokeI_adds

/-- info: 'SvelteRender.Pkg12Events02.invokeI_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.invokeI_grow

/-- info: 'SvelteRender.Pkg12Events02.invokeI_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.invokeI_settled

/-- info: 'SvelteRender.Pkg12Events02.foldL_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.foldL_settled

/-- info: 'SvelteRender.Pkg12Events02.foldL_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.foldL_capture

/-- info: 'SvelteRender.Pkg12Events02.fold_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.fold_locate

/-- info: 'SvelteRender.Pkg12Events02.invokeI_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.invokeI_flags

/-- info: 'SvelteRender.Pkg12Events02.node_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.node_keeps

/-- info: 'SvelteRender.Pkg12Events02.nodes_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.nodes_keep

/-- info: 'SvelteRender.Pkg12Events02.fold_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.fold_keeps

/-- info: 'SvelteRender.Pkg12Events02.before_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.before_keeps

/-- info: 'SvelteRender.Pkg12Events02.before_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.before_flags

/-- info: 'SvelteRender.Pkg12Events02.find_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.find_none

/-- info: 'SvelteRender.Pkg12Events02.invokeI_stopper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.invokeI_stopper

/-- info: 'SvelteRender.Pkg12Events02.reached_stopper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.reached_stopper

/-- info: 'SvelteRender.Pkg12Events02.entries_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.entries_split

/-- info: 'SvelteRender.Pkg12Events02.mem_ownCall' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.mem_ownCall

/-- info: 'SvelteRender.Pkg12Events02.invokeI_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.invokeI_calls

/-- info: 'SvelteRender.Pkg12Events02.foldL_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.foldL_calls

/-- info: 'SvelteRender.Pkg12Events02.foldN_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.foldN_calls

/-- info: 'SvelteRender.Pkg12Events02.node_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.node_entry

/-- info: 'SvelteRender.Pkg12Events02.dispatch_invoked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.dispatch_invoked

/-- info: 'SvelteRender.Pkg12Events02.afterCapture_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.afterCapture_calls

/-- info: 'SvelteRender.Pkg12Events02.dispatch_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.dispatch_locate

/-- info: 'SvelteRender.Pkg12Events02.invokeI_managed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.invokeI_managed

/-- info: 'SvelteRender.Pkg12Events02.before_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.before_order

/-- info: 'SvelteRender.Pkg12Events02.before_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.before_done

/-- info: 'SvelteRender.Pkg12Events02.managed_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.managed_first

/-- info: 'SvelteRender.Pkg12Events02.ddel_partOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.ddel_partOver

/-- info: 'SvelteRender.Pkg12Events02.invokeI_partOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.invokeI_partOver

/-- info: 'SvelteRender.Pkg12Events02.foldL_partOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.foldL_partOver

/-- info: 'SvelteRender.Pkg12Events02.managed_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.managed_later

/-- info: 'SvelteRender.Pkg12Events02.managed_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.managed_call

/-- info: 'SvelteRender.Pkg12Events02.managed_call_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.managed_call_after

/-- info: 'SvelteRender.Pkg12Events02.stop_managed_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.stop_managed_none

/-- info: 'SvelteRender.Pkg12Events02.stop_managed_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.stop_managed_others

/-- info: 'SvelteRender.Pkg12Events02.before_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.before_calls

/-- info: 'SvelteRender.Pkg12Events02.after_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.after_native

/-- info: 'SvelteRender.Pkg12Events02.after_native_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.after_native_root

/-- info: 'SvelteRender.Pkg12Events02.mem_of_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.mem_of_lookup

/-- info: 'SvelteRender.Pkg12Events02.call_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.call_site

/-- info: 'SvelteRender.Pkg12Events02.default_delegated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.default_delegated

/-- info: 'SvelteRender.Pkg12Events02.every_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.every_call

/-- info: 'SvelteRender.Pkg12Events02.handler_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.handler_this

/-- info: 'SvelteRender.Pkg12Events02.spread_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.spread_this

/-- info: 'SvelteRender.Pkg12Events02.delegate_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.delegate_this

/-- info: 'SvelteRender.Pkg12Events02.attach_passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.attach_passive

/-- info: 'SvelteRender.Pkg12Events02.spread_passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.spread_passive

/-- info: 'SvelteRender.Pkg12Events02.spread_touch_delegated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.spread_touch_delegated

/-- info: 'SvelteRender.Pkg12Events02.touch_not_canceled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.touch_not_canceled

/-- info: 'SvelteRender.Pkg12Events02.page_managed_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.page_managed_first

/-- info: 'SvelteRender.Pkg12Events02.page_managed_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.page_managed_later

/-- info: 'SvelteRender.Pkg12Events02.page_stop_managed_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.page_stop_managed_none

/-- info: 'SvelteRender.Pkg12Events02.page_stop_managed_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.page_stop_managed_others

/-- info: 'SvelteRender.Pkg12Events02.page_after_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.page_after_native

/-- info: 'SvelteRender.Pkg12Events02.root_listens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.root_listens

/-- info: 'SvelteRender.Pkg12Events02.Examples.page_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Examples.page_reach

/-- info: 'SvelteRender.Pkg12Events02.Examples.this_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Examples.this_values

/-- info: 'SvelteRender.Pkg12Events02.Examples.managed_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Examples.managed_order

/-- info: 'SvelteRender.Pkg12Events02.Examples.native_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Examples.native_stop

/-- info: 'SvelteRender.Pkg12Events02.Examples.managed_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Examples.managed_stop

/-- info: 'SvelteRender.Pkg12Events02.Examples.passive_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Examples.passive_types

/-- info: 'SvelteRender.Pkg12Events02.Examples.on_not_passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Examples.on_not_passive

/-- info: 'SvelteRender.Pkg12Events02.addRootsP_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.addRootsP_fn

/-- info: 'SvelteRender.Pkg12Events02.listenLs_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.listenLs_fn

/-- info: 'SvelteRender.Pkg12Events02.VInv.regLs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.regLs

/-- info: 'SvelteRender.Pkg12Events02.isElement_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.isElement_reg

/-- info: 'SvelteRender.Pkg12Events02.VInv.register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.register

/-- info: 'SvelteRender.Pkg12Events02.mem_setDel'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.mem_setDel'

/-- info: 'SvelteRender.Pkg12Events02.VInv.setDelegated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.setDelegated

/-- info: 'SvelteRender.Pkg12Events02.VInv.updListeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.updListeners

/-- info: 'SvelteRender.Pkg12Events02.VInv.addListener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.addListener

/-- info: 'SvelteRender.Pkg12Events02.VInv.removeSpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.removeSpread

/-- info: 'SvelteRender.Pkg12Events02.VInv.attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.attach

/-- info: 'SvelteRender.Pkg12Events02.VInv.applySpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.applySpread

/-- info: 'SvelteRender.Pkg12Events02.VInv.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.keep

/-- info: 'SvelteRender.Pkg12Events02.VInv.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.VInv.step

/-- info: 'SvelteRender.Pkg12Events02.vinv_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.vinv_of

/-- info: 'SvelteRender.Pkg12Events02.merged_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.merged_last

/-- info: 'SvelteRender.Pkg12Events02.called_of_expr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.called_of_expr

/-- info: 'SvelteRender.Pkg12Events02.called_of_value' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.called_of_value

/-- info: 'SvelteRender.Pkg12Events02.call_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.call_fn

/-- info: 'SvelteRender.Pkg12Events02.attribute_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.attribute_value

/-- info: 'SvelteRender.Pkg12Events02.spread_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.spread_value

/-- info: 'SvelteRender.Pkg12Events02.delegate_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.delegate_value

/-- info: 'SvelteRender.Pkg12Events02.managed_later_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.managed_later_done

/-- info: 'SvelteRender.Pkg12Events02.page_managed_later_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.page_managed_later_done

/-- info: 'SvelteRender.Pkg12Events02.Examples.values_at_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events02.Examples.values_at_dispatch
