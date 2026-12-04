/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-handle,
  sec-annex-d-async-row08-discard): axiom audit. Each `#guard_msgs` fails the build if a theorem of
  the files `Row08Handle.lean`, `Row08HandleExe.lean` and `Row08Discard.lean` depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx`. Every theorem of those files is listed here: 96, the 78 stated theorems and the 18
  fields of the structures of propositions `ErrPost`, `HLog` and `HInv`
  (sec-annex-d-lean-checking, sec-annex-d-async-row08-handle, sec-annex-d-async-row08-discard).
-/
import SvelteAsync.Row08HandleExe
import SvelteAsync.Row08Discard

/-- info: 'SvelteAsync.Full.Row08.ErrPost.mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.ErrPost.mem

/-- info: 'SvelteAsync.Full.Row08.ErrPost.trace' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.ErrPost.trace

/-- info: 'SvelteAsync.Full.Row08.ErrPost.run' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.ErrPost.run

/-- info: 'SvelteAsync.Full.Row08.ErrPost.follows' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.ErrPost.follows

/-- info: 'SvelteAsync.Full.Row08.ErrPost.complete' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.ErrPost.complete

/-- info: 'SvelteAsync.Full.Row08.ErrPost.nodup' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.ErrPost.nodup

/-- info: 'SvelteAsync.Full.Row08.HLog.trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.trace

/-- info: 'SvelteAsync.Full.Row08.HLog.run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.run

/-- info: 'SvelteAsync.Full.Row08.HLog.failedOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.failedOf

/-- info: 'SvelteAsync.Full.Row08.HLog.onerror' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.onerror

/-- info: 'SvelteAsync.Full.Row08.HLog.throwOn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.throwOn

/-- info: 'SvelteAsync.Full.Row08.HLog.render' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.render

/-- info: 'SvelteAsync.Full.Row08.HLog.uncaught' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.uncaught

/-- info: 'SvelteAsync.Full.Row08.HLog.complete' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.complete

/-- info: 'SvelteAsync.Full.Row08.HLog.nodup' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.nodup

/-- info: 'SvelteAsync.Full.Row08.HLog.order' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HLog.order

/-- info: 'SvelteAsync.Full.Row08.HInv.zr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HInv.zr

/-- info: 'SvelteAsync.Full.Row08.HInv.log' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.HInv.log

/-- info: 'SvelteAsync.Full.Row08.roundsE_proj' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.roundsE_proj

/-- info: 'SvelteAsync.Full.Row08.postE_fst' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.postE_fst

/-- info: 'SvelteAsync.Full.Row08.mem_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_uniq

/-- info: 'SvelteAsync.Full.Row08.nodup_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.nodup_uniq

/-- info: 'SvelteAsync.Full.Row08.errOf_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.errOf_spec

/-- info: 'SvelteAsync.Full.Row08.errOf_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.errOf_isSome

/-- info: 'SvelteAsync.Full.Row08.map_fst_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.map_fst_filterMap

/-- info: 'SvelteAsync.Full.Row08.newErrs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.newErrs_spec

/-- info: 'SvelteAsync.Full.Row08.roundsE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.roundsE_spec

/-- info: 'SvelteAsync.Full.Row08.postE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.postE_spec

/-- info: 'SvelteAsync.Full.Row08.Before.append_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.Before.append_right

/-- info: 'SvelteAsync.Full.Row08.Before.append_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.Before.append_left

/-- info: 'SvelteAsync.Full.Row08.before_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.before_of_mem

/-- info: 'SvelteAsync.Full.Row08.nodup_filterMap_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.nodup_filterMap_unique

/-- info: 'SvelteAsync.Full.Row08.hidB_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hidB_mono

/-- info: 'SvelteAsync.Full.Row08.tasks_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.tasks_eq

/-- info: 'SvelteAsync.Full.Row08.chunk_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.chunk_kind

/-- info: 'SvelteAsync.Full.Row08.flatMap_kind_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.flatMap_kind_sub

/-- info: 'SvelteAsync.Full.Row08.removes_rmB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.removes_rmB

/-- info: 'SvelteAsync.Full.Row08.removes_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.removes_other

/-- info: 'SvelteAsync.Full.Row08.mem_chunk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_chunk

/-- info: 'SvelteAsync.Full.Row08.tasks_rmB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.tasks_rmB

/-- info: 'SvelteAsync.Full.Row08.mem_tasks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_tasks

/-- info: 'SvelteAsync.Full.Row08.mem_chunk_onerror' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_chunk_onerror

/-- info: 'SvelteAsync.Full.Row08.mem_chunk_throw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_chunk_throw

/-- info: 'SvelteAsync.Full.Row08.mem_chunk_render' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_chunk_render

/-- info: 'SvelteAsync.Full.Row08.mem_chunk_uncaught' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_chunk_uncaught

/-- info: 'SvelteAsync.Full.Row08.mem_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_removes

/-- info: 'SvelteAsync.Full.Row08.removes_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.removes_kind

/-- info: 'SvelteAsync.Full.Row08.rejIn_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.rejIn_mono

/-- info: 'SvelteAsync.Full.Row08.hfinish_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hfinish_inv

/-- info: 'SvelteAsync.Full.Row08.hlog_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hlog_nil

/-- info: 'SvelteAsync.Full.Row08.hstep_z' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hstep_z

/-- info: 'SvelteAsync.Full.Row08.hinit_z' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hinit_z

/-- info: 'SvelteAsync.Full.Row08.hreach_zreach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hreach_zreach

/-- info: 'SvelteAsync.Full.Row08.hreach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hreach_inv

/-- info: 'SvelteAsync.Full.Row08.row08_handle_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_trace

/-- info: 'SvelteAsync.Full.Row08.render_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.render_unique

/-- info: 'SvelteAsync.Full.Row08.onerror_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.onerror_unique

/-- info: 'SvelteAsync.Full.Row08.row08_handle_onerror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_onerror

/-- info: 'SvelteAsync.Full.Row08.row08_handle_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_throw

/-- info: 'SvelteAsync.Full.Row08.row08_handle_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_render

/-- info: 'SvelteAsync.Full.Row08.row08_handle_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_order

/-- info: 'SvelteAsync.Full.Row08.row08_handle_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_once

/-- info: 'SvelteAsync.Full.Row08.row08_handle_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_called

/-- info: 'SvelteAsync.Full.Row08.row08_handle_uncaught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_uncaught

/-- info: 'SvelteAsync.Full.Row08.argOf_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.argOf_some

/-- info: 'SvelteAsync.Full.Row08.argOf_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.argOf_of

/-- info: 'SvelteAsync.Full.Row08.mem_htok_snip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mem_htok_snip

/-- info: 'SvelteAsync.Full.Row08.row08_handle_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_handle_dom

/-- info: 'SvelteAsync.Full.Row08.pvJ_lawful' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.pvJ_lawful

/-- info: 'SvelteAsync.Full.Row08.hxstep_h' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.hxstep_h

/-- info: 'SvelteAsync.Full.Row08.sorted_revalAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.sorted_revalAll

/-- info: 'SvelteAsync.Full.Row08.sorted_commitB' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.sorted_commitB

/-- info: 'SvelteAsync.Full.Row08.mergeSt_id' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mergeSt_id

/-- info: 'SvelteAsync.Full.Row08.sorted_mergeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.sorted_mergeSt

/-- info: 'SvelteAsync.Full.Row08.sorted_revealB' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.sorted_revealB

/-- info: 'SvelteAsync.Full.Row08.sorted_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.sorted_advance

/-- info: 'SvelteAsync.Full.Row08.sorted_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.sorted_stab

/-- info: 'SvelteAsync.Full.Row08.sorted_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.sorted_pre

/-- info: 'SvelteAsync.Full.Row08.reach_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.reach_sorted

/-- info: 'SvelteAsync.Full.Row08.stab_loop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.stab_loop

/-- info: 'SvelteAsync.Full.Row08.reach_loop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.reach_loop

/-- info: 'SvelteAsync.Full.Row08.loopSt_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.loopSt_inv

/-- info: 'SvelteAsync.Full.Row08.commits_advance' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.commits_advance

/-- info: 'SvelteAsync.Full.Row08.no_discard_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.no_discard_of

/-- info: 'SvelteAsync.Full.Row08.row08_no_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_no_discard

/-- info: 'SvelteAsync.Full.Row08.advance_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.advance_cases

/-- info: 'SvelteAsync.Full.Row08.row08_discard_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_discard_step

/-- info: 'SvelteAsync.Full.Row08.advM_inv5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.advM_inv5

/-- info: 'SvelteAsync.Full.Row08.stabM_inv5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.stabM_inv5

/-- info: 'SvelteAsync.Full.Row08.start_inv5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.start_inv5

/-- info: 'SvelteAsync.Full.Row08.mreach_inv5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mreach_inv5

/-- info: 'SvelteAsync.Full.Row08.loopStM_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.loopStM_inv

/-- info: 'SvelteAsync.Full.Row08.stabM_loop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.stabM_loop

/-- info: 'SvelteAsync.Full.Row08.mreach_loop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.mreach_loop

/-- info: 'SvelteAsync.Full.Row08.row08_discard_stepM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_discard_stepM

/-- info: 'SvelteAsync.Full.Row08.row08_settled_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.Row08.row08_settled_carried
