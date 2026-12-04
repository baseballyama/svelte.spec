/-
  Annex D.6 (SvelteRender): axiom audit of the models of the remaining parts of rows 11 and 12 of
  the coverage table (bindings on the reactivity machine, the whole log of a dispatch on every
  path, events forwarded by spread props: `SvelteRender/Rows1112AllBind.lean`,
  `SvelteRender/Rows1112AllLog.lean`, `SvelteRender/Rows1112AllForward.lean`;
  sec-annex-d-render-rows-1112-all). Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx` (sec-annex-d-lean-checking).
-/
import SvelteRender.Rows1112AllBind
import SvelteRender.Rows1112AllLog
import SvelteRender.Rows1112AllForward

/-- info: 'SvelteRender.Rows1112All.plainMB_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.plainMB_laws

/-- info: 'SvelteRender.Rows1112All.rs_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.rs_nil

/-- info: 'SvelteRender.Rows1112All.plain_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.plain_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.plain_saned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.plain_saned

/-- info: 'SvelteRender.Rows1112All.fixLen_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.fixLen_length

/-- info: 'SvelteRender.Rows1112All.fixLen_of_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.fixLen_of_length

/-- info: 'SvelteRender.Rows1112All.fixLen_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.fixLen_idem

/-- info: 'SvelteRender.Rows1112All.fixLen_length_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.fixLen_length_of

/-- info: 'SvelteRender.Rows1112All.mem_selVals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.mem_selVals

/-- info: 'SvelteRender.Rows1112All.group_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.group_roundtrip

/-- info: 'SvelteRender.Rows1112All.groupMB_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.groupMB_laws

/-- info: 'SvelteRender.Rows1112All.group_idem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.group_idem

/-- info: 'SvelteRender.Rows1112All.group_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.group_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.lastT_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.lastT_lt

/-- info: 'SvelteRender.Rows1112All.radioRun_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.radioRun_last

/-- info: 'SvelteRender.Rows1112All.radioRun_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.radioRun_keep

/-- info: 'SvelteRender.Rows1112All.radioRun_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.radioRun_none

/-- info: 'SvelteRender.Rows1112All.radioRun_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.radioRun_eq

/-- info: 'SvelteRender.Rows1112All.lastT_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.lastT_unique

/-- info: 'SvelteRender.Rows1112All.lastT_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.lastT_none

/-- info: 'SvelteRender.Rows1112All.optSan_idem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.optSan_idem

/-- info: 'SvelteRender.Rows1112All.optSan_valid' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.optSan_valid

/-- info: 'SvelteRender.Rows1112All.radio_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.radio_unique

/-- info: 'SvelteRender.Rows1112All.radioMB_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.radioMB_laws

/-- info: 'SvelteRender.Rows1112All.radio_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.radio_idem

/-- info: 'SvelteRender.Rows1112All.radio_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.radio_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.firstSame_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.firstSame_lt

/-- info: 'SvelteRender.Rows1112All.optSan_firstSame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.optSan_firstSame

/-- info: 'SvelteRender.Rows1112All.firstSame_congr' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.firstSame_congr

/-- info: 'SvelteRender.Rows1112All.selectMB_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.selectMB_laws

/-- info: 'SvelteRender.Rows1112All.select_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.select_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.multiMB_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.multiMB_laws

/-- info: 'SvelteRender.Rows1112All.multi_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.multi_idem

/-- info: 'SvelteRender.Rows1112All.multi_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.multi_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.contentMB_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.contentMB_laws

/-- info: 'SvelteRender.Rows1112All.content_idem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.content_idem

/-- info: 'SvelteRender.Rows1112All.content_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.content_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.filesMB_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.filesMB_laws

/-- info: 'SvelteRender.Rows1112All.files_idem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.files_idem

/-- info: 'SvelteRender.Rows1112All.files_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.files_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.muted_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.muted_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.paused_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.paused_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.currentTime_shows_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.currentTime_shows_after_flush

/-- info: 'SvelteRender.Rows1112All.plainCells_wf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.plainCells_wf

/-- info: 'SvelteRender.Rows1112All.all_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.all_wf

/-- info: 'SvelteRender.Rows1112All.media_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.media_wf

/-- info: 'SvelteRender.Rows1112All.sreach_breach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.sreach_breach

/-- info: 'SvelteRender.Rows1112All.setupVals_el' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.setupVals_el

/-- info: 'SvelteRender.Rows1112All.setupVals_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.setupVals_src

/-- info: 'SvelteRender.Rows1112All.firstSame_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.firstSame_at

/-- info: 'SvelteRender.Rows1112All.select_setup_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.select_setup_selected

/-- info: 'SvelteRender.Rows1112All.select_setup_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.select_setup_none

/-- info: 'SvelteRender.Rows1112All.multi_setup_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.multi_setup_keeps

/-- info: 'SvelteRender.Rows1112All.media_setup_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.media_setup_keeps

/-- info: 'SvelteRender.Rows1112All.WV.beq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.WV.beq_iff

/-- info: 'SvelteRender.Rows1112All.WV.beqL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.WV.beqL_iff

/-- info: 'SvelteRender.Rows1112All.wO_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.wO_laws

/-- info: 'SvelteRender.Rows1112All.wGv_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.wGv_distinct

/-- info: 'SvelteRender.Rows1112All.witness_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.witness_heq

/-- info: 'SvelteRender.Rows1112All.decL_encL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.decL_encL

/-- info: 'SvelteRender.Rows1112All.group_multi_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.group_multi_nonvacuous

/-- info: 'SvelteRender.Rows1112All.foldl_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.foldl_cap

/-- info: 'SvelteRender.Rows1112All.pnode_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.pnode_cap

/-- info: 'SvelteRender.Rows1112All.fold_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.fold_cap

/-- info: 'SvelteRender.Rows1112All.bstep_dAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.bstep_dAt

/-- info: 'SvelteRender.Rows1112All.pinvoke_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.pinvoke_native

/-- info: 'SvelteRender.Rows1112All.pinvoke_managed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.pinvoke_managed

/-- info: 'SvelteRender.Rows1112All.pinvoke_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.pinvoke_root

/-- info: 'SvelteRender.Rows1112All.lis_after_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.lis_after_log

/-- info: 'SvelteRender.Rows1112All.lis_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.lis_log

/-- info: 'SvelteRender.Rows1112All.pnode_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.pnode_log

/-- info: 'SvelteRender.Rows1112All.bubble_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.bubble_log

/-- info: 'SvelteRender.Rows1112All.algo_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.algo_log

/-- info: 'SvelteRender.Rows1112All.dcall_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.dcall_node

/-- info: 'SvelteRender.Rows1112All.rdAt_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.rdAt_filter

/-- info: 'SvelteRender.Rows1112All.capLis_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.capLis_filter

/-- info: 'SvelteRender.Rows1112All.lisLog_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.lisLog_filter

/-- info: 'SvelteRender.Rows1112All.logWith_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.logWith_filter

/-- info: 'SvelteRender.Rows1112All.noStop_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.noStop_of

/-- info: 'SvelteRender.Rows1112All.full_log_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.full_log_skip

/-- info: 'SvelteRender.Rows1112All.rdAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.rdAt_eq

/-- info: 'SvelteRender.Rows1112All.full_log_nostop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.full_log_nostop

/-- info: 'SvelteRender.Rows1112All.rlog_noStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.rlog_noStop

/-- info: 'SvelteRender.Rows1112All.full_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.full_log

/-- info: 'SvelteRender.Rows1112All.full_log_imm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.full_log_imm

/-- info: 'SvelteRender.Rows1112All.stopped_entry_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.stopped_entry_one

/-- info: 'SvelteRender.Rows1112All.native_stop_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.native_stop_example

/-- info: 'SvelteRender.Rows1112All.global_skip_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.global_skip_example

/-- info: 'SvelteRender.Rows1112All.handlerOf_performAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.handlerOf_performAll

/-- info: 'SvelteRender.Rows1112All.evOf_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.evOf_other

/-- info: 'SvelteRender.Rows1112All.step6_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.step6_ev

/-- info: 'SvelteRender.Rows1112All.doKey_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.doKey_ev

/-- info: 'SvelteRender.Rows1112All.doKey_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.doKey_other

/-- info: 'SvelteRender.Rows1112All.fold_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.fold_ev

/-- info: 'SvelteRender.Rows1112All.apply_HOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.apply_HOK

/-- info: 'SvelteRender.Rows1112All.spread_handler_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.spread_handler_reach

/-- info: 'SvelteRender.Rows1112All.oget_merge_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.oget_merge_append

/-- info: 'SvelteRender.Rows1112All.oget_merge_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.oget_merge_last

/-- info: 'SvelteRender.Rows1112All.forward_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.forward_handler

/-- info: 'SvelteRender.Rows1112All.hrun_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.hrun_spec

/-- info: 'SvelteRender.Rows1112All.spreadNode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.spreadNode_spec

/-- info: 'SvelteRender.Rows1112All.mem_capLis_managed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.mem_capLis_managed

/-- info: 'SvelteRender.Rows1112All.mem_lisLog_managed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.mem_lisLog_managed

/-- info: 'SvelteRender.Rows1112All.capLis_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.capLis_src

/-- info: 'SvelteRender.Rows1112All.lisLog_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.lisLog_src

/-- info: 'SvelteRender.Rows1112All.dAt_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.dAt_src

/-- info: 'SvelteRender.Rows1112All.log_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.log_src

/-- info: 'SvelteRender.Rows1112All.innerWalker_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.innerWalker_zero

/-- info: 'SvelteRender.Rows1112All.spread_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.spread_dispatch

/-- info: 'SvelteRender.Rows1112All.forward_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112All.forward_called
