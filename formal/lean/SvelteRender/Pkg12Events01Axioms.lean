/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg12Events01*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed here, in file order.
-/
import SvelteRender.Pkg12Events01Examples

/-- info: 'SvelteRender.Pkg12Events01.cstart_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.cstart_le

/-- info: 'SvelteRender.Pkg12Events01.cstart_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.cstart_mono

/-- info: 'SvelteRender.Pkg12Events01.cstart_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.cstart_le_of

/-- info: 'SvelteRender.Pkg12Events01.cstart_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.cstart_pred

/-- info: 'SvelteRender.Pkg12Events01.visOut_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.visOut_all

/-- info: 'SvelteRender.Pkg12Events01.visIn_hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.visIn_hidden

/-- info: 'SvelteRender.Pkg12Events01.visIn_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.visIn_eq

/-- info: 'SvelteRender.Pkg12Events01.composedPath_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.composedPath_eq

/-- info: 'SvelteRender.Pkg12Events01.idxOf_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.idxOf_of

/-- info: 'SvelteRender.Pkg12Events01.inj_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.inj_of

/-- info: 'SvelteRender.Pkg12Events01.absStart_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.absStart_ge

/-- info: 'SvelteRender.Pkg12Events01.absStart_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.absStart_le

/-- info: 'SvelteRender.Pkg12Events01.walk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.walk_eq

/-- info: 'SvelteRender.Pkg12Events01.Same.rfl'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Same.rfl'

/-- info: 'SvelteRender.Pkg12Events01.mem_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.mem_seg

/-- info: 'SvelteRender.Pkg12Events01.ddel_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_cases

/-- info: 'SvelteRender.Pkg12Events01.dn_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dn_append

/-- info: 'SvelteRender.Pkg12Events01.dstep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dstep_spec

/-- info: 'SvelteRender.Pkg12Events01.walkL_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.walkL_spec

/-- info: 'SvelteRender.Pkg12Events01.ddel_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_log

/-- info: 'SvelteRender.Pkg12Events01.invoke_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invoke_log

/-- info: 'SvelteRender.Pkg12Events01.invokeI_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_log

/-- info: 'SvelteRender.Pkg12Events01.foldL_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_log

/-- info: 'SvelteRender.Pkg12Events01.node_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.node_at

/-- info: 'SvelteRender.Pkg12Events01.invokeNode_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeNode_log

/-- info: 'SvelteRender.Pkg12Events01.foldN_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_log

/-- info: 'SvelteRender.Pkg12Events01.invoke_cap_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invoke_cap_slots

/-- info: 'SvelteRender.Pkg12Events01.foldL_cap_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_cap_slots

/-- info: 'SvelteRender.Pkg12Events01.foldN_cap_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_cap_slots

/-- info: 'SvelteRender.Pkg12Events01.afterCapture_dn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.afterCapture_dn

/-- info: 'SvelteRender.Pkg12Events01.afterCapture_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.afterCapture_slot

/-- info: 'SvelteRender.Pkg12Events01.OInv.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.OInv.mono

/-- info: 'SvelteRender.Pkg12Events01.OInv.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.OInv.congr

/-- info: 'SvelteRender.Pkg12Events01.take_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.take_split

/-- info: 'SvelteRender.Pkg12Events01.absStart_ge_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.absStart_ge_slot

/-- info: 'SvelteRender.Pkg12Events01.ddel_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_order

/-- info: 'SvelteRender.Pkg12Events01.dn_call' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dn_call

/-- info: 'SvelteRender.Pkg12Events01.invoke_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invoke_order

/-- info: 'SvelteRender.Pkg12Events01.invokeNode_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeNode_order

/-- info: 'SvelteRender.Pkg12Events01.foldN_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_order

/-- info: 'SvelteRender.Pkg12Events01.path_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.path_order

/-- info: 'SvelteRender.Pkg12Events01.calls_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.calls_good

/-- info: 'SvelteRender.Pkg12Events01.Called.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Called.append

/-- info: 'SvelteRender.Pkg12Events01.deleg_fx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.deleg_fx

/-- info: 'SvelteRender.Pkg12Events01.call_ns' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.call_ns

/-- info: 'SvelteRender.Pkg12Events01.walkL_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.walkL_all

/-- info: 'SvelteRender.Pkg12Events01.Done.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Done.append

/-- info: 'SvelteRender.Pkg12Events01.CInv.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.CInv.next

/-- info: 'SvelteRender.Pkg12Events01.lt_of_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.lt_of_get

/-- info: 'SvelteRender.Pkg12Events01.ddel_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_ns

/-- info: 'SvelteRender.Pkg12Events01.ddel_walk_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_walk_done

/-- info: 'SvelteRender.Pkg12Events01.ddel_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_done

/-- info: 'SvelteRender.Pkg12Events01.ddel_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_doc

/-- info: 'SvelteRender.Pkg12Events01.invokeI_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_cases

/-- info: 'SvelteRender.Pkg12Events01.CInv.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.CInv.start

/-- info: 'SvelteRender.Pkg12Events01.invokeI_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_done

/-- info: 'SvelteRender.Pkg12Events01.foldL_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_done

/-- info: 'SvelteRender.Pkg12Events01.invokeNode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeNode_eq

/-- info: 'SvelteRender.Pkg12Events01.foldN_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_done

/-- info: 'SvelteRender.Pkg12Events01.foldL_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_ns

/-- info: 'SvelteRender.Pkg12Events01.foldN_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_ns

/-- info: 'SvelteRender.Pkg12Events01.afterCapture_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.afterCapture_ns

/-- info: 'SvelteRender.Pkg12Events01.range_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.range_split

/-- info: 'SvelteRender.Pkg12Events01.dispatch_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dispatch_split

/-- info: 'SvelteRender.Pkg12Events01.not_global_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.not_global_before

/-- info: 'SvelteRender.Pkg12Events01.beforeNode_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.beforeNode_inv

/-- info: 'SvelteRender.Pkg12Events01.covered_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.covered_called

/-- info: 'SvelteRender.Pkg12Events01.foldN_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_new

/-- info: 'SvelteRender.Pkg12Events01.target_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.target_called

/-- info: 'SvelteRender.Pkg12Events01.call_stop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.call_stop

/-- info: 'SvelteRender.Pkg12Events01.walkL_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.walkL_stop

/-- info: 'SvelteRender.Pkg12Events01.ddel_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_stop

/-- info: 'SvelteRender.Pkg12Events01.invokeI_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_stop

/-- info: 'SvelteRender.Pkg12Events01.foldL_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_stop

/-- info: 'SvelteRender.Pkg12Events01.invokeNode_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeNode_stop

/-- info: 'SvelteRender.Pkg12Events01.foldN_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_stop

/-- info: 'SvelteRender.Pkg12Events01.invokeI_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_clean

/-- info: 'SvelteRender.Pkg12Events01.foldL_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_clean

/-- info: 'SvelteRender.Pkg12Events01.reached_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.reached_clean

/-- info: 'SvelteRender.Pkg12Events01.native_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.native_split

/-- info: 'SvelteRender.Pkg12Events01.ddel_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_past

/-- info: 'SvelteRender.Pkg12Events01.invokeI_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_past

/-- info: 'SvelteRender.Pkg12Events01.From.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.From.append

/-- info: 'SvelteRender.Pkg12Events01.foldL_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_past

/-- info: 'SvelteRender.Pkg12Events01.foldN_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_past

/-- info: 'SvelteRender.Pkg12Events01.invokeI_becomes_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_becomes_past

/-- info: 'SvelteRender.Pkg12Events01.after_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.after_root

/-- info: 'SvelteRender.Pkg12Events01.before_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.before_root

/-- info: 'SvelteRender.Pkg12Events01.ran_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ran_eq

/-- info: 'SvelteRender.Pkg12Events01.eq_of_sublist_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.eq_of_sublist_of_mem

/-- info: 'SvelteRender.Pkg12Events01.any_isRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.any_isRoot

/-- info: 'SvelteRender.Pkg12Events01.mem_addRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.mem_addRoot

/-- info: 'SvelteRender.Pkg12Events01.mem_addRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.mem_addRoots

/-- info: 'SvelteRender.Pkg12Events01.addRoots_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.addRoots_append

/-- info: 'SvelteRender.Pkg12Events01.above_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.above_eq

/-- info: 'SvelteRender.Pkg12Events01.acc_of_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.acc_of_eq

/-- info: 'SvelteRender.Pkg12Events01.listen_nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.listen_nd

/-- info: 'SvelteRender.Pkg12Events01.register_nd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.register_nd

/-- info: 'SvelteRender.Pkg12Events01.upd_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.upd_self

/-- info: 'SvelteRender.Pkg12Events01.upd_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.upd_other

/-- info: 'SvelteRender.Pkg12Events01.listening_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.listening_lt

/-- info: 'SvelteRender.Pkg12Events01.dinv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dinv_init

/-- info: 'SvelteRender.Pkg12Events01.dinv_register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dinv_register

/-- info: 'SvelteRender.Pkg12Events01.lookup_setDel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.lookup_setDel

/-- info: 'SvelteRender.Pkg12Events01.lookup_setDel_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.lookup_setDel_self

/-- info: 'SvelteRender.Pkg12Events01.dinv_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dinv_upd

/-- info: 'SvelteRender.Pkg12Events01.acc_irrefl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.acc_irrefl

/-- info: 'SvelteRender.Pkg12Events01.not_trans_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.not_trans_self

/-- info: 'SvelteRender.Pkg12Events01.mem_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.mem_chain

/-- info: 'SvelteRender.Pkg12Events01.chain_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.chain_nodup

/-- info: 'SvelteRender.Pkg12Events01.up_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.up_lt

/-- info: 'SvelteRender.Pkg12Events01.chain_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.chain_lt

/-- info: 'SvelteRender.Pkg12Events01.chain_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.chain_length

/-- info: 'SvelteRender.Pkg12Events01.chain_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.chain_closed

/-- info: 'SvelteRender.Pkg12Events01.chain_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.chain_complete

/-- info: 'SvelteRender.Pkg12Events01.acc_insert' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.acc_insert

/-- info: 'SvelteRender.Pkg12Events01.listening_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.listening_mono

/-- info: 'SvelteRender.Pkg12Events01.dinv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dinv_run

/-- info: 'SvelteRender.Pkg12Events01.dinv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dinv_step

/-- info: 'SvelteRender.Pkg12Events01.dinv_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dinv_steps

/-- info: 'SvelteRender.Pkg12Events01.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Reach.inv

/-- info: 'SvelteRender.Pkg12Events01.Reach.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Reach.steps

/-- info: 'SvelteRender.Pkg12Events01.Reach.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Reach.step

/-- info: 'SvelteRender.Pkg12Events01.mem_pathFrom' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.mem_pathFrom

/-- info: 'SvelteRender.Pkg12Events01.pathFrom_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.pathFrom_head

/-- info: 'SvelteRender.Pkg12Events01.pathFrom_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.pathFrom_ok

/-- info: 'SvelteRender.Pkg12Events01.eventPath_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.eventPath_ok

/-- info: 'SvelteRender.Pkg12Events01.below_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.below_chain

/-- info: 'SvelteRender.Pkg12Events01.below_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.below_path

/-- info: 'SvelteRender.Pkg12Events01.path_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.path_drop

/-- info: 'SvelteRender.Pkg12Events01.below_on_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.below_on_path

/-- info: 'SvelteRender.Pkg12Events01.below_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.below_lt

/-- info: 'SvelteRender.Pkg12Events01.below_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.below_mem

/-- info: 'SvelteRender.Pkg12Events01.path_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.path_target

/-- info: 'SvelteRender.Pkg12Events01.late_listens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.late_listens

/-- info: 'SvelteRender.Pkg12Events01.event_path_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.event_path_order

/-- info: 'SvelteRender.Pkg12Events01.once_below_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.once_below_root

/-- info: 'SvelteRender.Pkg12Events01.nested_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.nested_roots

/-- info: 'SvelteRender.Pkg12Events01.shadow_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.shadow_root

/-- info: 'SvelteRender.Pkg12Events01.light_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.light_target

/-- info: 'SvelteRender.Pkg12Events01.tgtAt_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.tgtAt_first

/-- info: 'SvelteRender.Pkg12Events01.outside_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.outside_root

/-- info: 'SvelteRender.Pkg12Events01.below_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.below_congr

/-- info: 'SvelteRender.Pkg12Events01.outside_root_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.outside_root_moved

/-- info: 'SvelteRender.Pkg12Events01.late_registration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.late_registration

/-- info: 'SvelteRender.Pkg12Events01.redispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.redispatch

/-- info: 'SvelteRender.Pkg12Events01.step_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.step_listeners

/-- info: 'SvelteRender.Pkg12Events01.steps_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.steps_listeners

/-- info: 'SvelteRender.Pkg12Events01.native_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.native_step

/-- info: 'SvelteRender.Pkg12Events01.root_listener_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.root_listener_after

/-- info: 'SvelteRender.Pkg12Events01.root_listener_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.root_listener_before

/-- info: 'SvelteRender.Pkg12Events01.Cut.grow' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Cut.grow

/-- info: 'SvelteRender.Pkg12Events01.call_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.call_sim

/-- info: 'SvelteRender.Pkg12Events01.dstep_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dstep_grow

/-- info: 'SvelteRender.Pkg12Events01.walk_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.walk_grow

/-- info: 'SvelteRender.Pkg12Events01.dstep_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dstep_sim

/-- info: 'SvelteRender.Pkg12Events01.walk_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.walk_sim

/-- info: 'SvelteRender.Pkg12Events01.dgo_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dgo_sim

/-- info: 'SvelteRender.Pkg12Events01.ddel_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_sim

/-- info: 'SvelteRender.Pkg12Events01.invokeI_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_sim

/-- info: 'SvelteRender.Pkg12Events01.fold_sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.fold_sim

/-- info: 'SvelteRender.Pkg12Events01.invokeNode_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeNode_sim

/-- info: 'SvelteRender.Pkg12Events01.dispatch_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.dispatch_cut

/-- info: 'SvelteRender.Pkg12Events01.noStop_hush' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.noStop_hush

/-- info: 'SvelteRender.Pkg12Events01.of_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.of_quiet

/-- info: 'SvelteRender.Pkg12Events01.once_or_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.once_or_stopped

/-- info: 'SvelteRender.Pkg12Events01.outside_root_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.outside_root_any

/-- info: 'SvelteRender.Pkg12Events01.shadow_root_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.shadow_root_any

/-- info: 'SvelteRender.Pkg12Events01.late_registration_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.late_registration_any

/-- info: 'SvelteRender.Pkg12Events01.invokeI_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_slot

/-- info: 'SvelteRender.Pkg12Events01.foldN_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_slot

/-- info: 'SvelteRender.Pkg12Events01.doc_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.doc_called

/-- info: 'SvelteRender.Pkg12Events01.once_in_document' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.once_in_document

/-- info: 'SvelteRender.Pkg12Events01.foldL_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_native

/-- info: 'SvelteRender.Pkg12Events01.foldN_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldN_stopped

/-- info: 'SvelteRender.Pkg12Events01.foldL_imm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_imm

/-- info: 'SvelteRender.Pkg12Events01.ddel_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.ddel_stopped

/-- info: 'SvelteRender.Pkg12Events01.invokeI_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_over

/-- info: 'SvelteRender.Pkg12Events01.foldL_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.foldL_over

/-- info: 'SvelteRender.Pkg12Events01.invokeI_becomes_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.invokeI_becomes_over

/-- info: 'SvelteRender.Pkg12Events01.beforeNode_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.beforeNode_calls

/-- info: 'SvelteRender.Pkg12Events01.after_root_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.after_root_any

/-- info: 'SvelteRender.Pkg12Events01.before_root_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.before_root_any

/-- info: 'SvelteRender.Pkg12Events01.user_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.user_after

/-- info: 'SvelteRender.Pkg12Events01.user_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.user_before

/-- info: 'SvelteRender.Pkg12Events01.Examples.noStop_noFx' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.noStop_noFx

/-- info: 'SvelteRender.Pkg12Events01.Examples.page_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.page_reach

/-- info: 'SvelteRender.Pkg12Events01.Examples.closed_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.closed_nested

/-- info: 'SvelteRender.Pkg12Events01.Examples.below7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.below7

/-- info: 'SvelteRender.Pkg12Events01.Examples.below5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.below5

/-- info: 'SvelteRender.Pkg12Events01.Examples.below4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.below4

/-- info: 'SvelteRender.Pkg12Events01.Examples.page_in_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.page_in_target

/-- info: 'SvelteRender.Pkg12Events01.Examples.user_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.user_order

/-- info: 'SvelteRender.Pkg12Events01.Examples.user_after_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.user_after_stop

/-- info: 'SvelteRender.Pkg12Events01.Examples.user_before_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.user_before_stop

/-- info: 'SvelteRender.Pkg12Events01.Examples.inner_boundary_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.inner_boundary_first

/-- info: 'SvelteRender.Pkg12Events01.Examples.closed_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.closed_moved

/-- info: 'SvelteRender.Pkg12Events01.Examples.slot_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.slot_twice

/-- info: 'SvelteRender.Pkg12Events01.Examples.document_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.document_target

/-- info: 'SvelteRender.Pkg12Events01.Examples.redispatch_unreached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.redispatch_unreached

/-- info: 'SvelteRender.Pkg12Events01.Examples.redispatch_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events01.Examples.redispatch_moved
