/-
  Annex D.5 (SvelteStatic): axiom audit of the package 00-front-17, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

import SvelteStatic.Pkg00Front17Command

/-- info: 'SvelteStatic.Pkg00Front17.RaisesA.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.RaisesA.code

/-- info: 'SvelteStatic.Pkg00Front17.log_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.log_get

/-- info: 'SvelteStatic.Pkg00Front17.RaisesB.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.RaisesB.code

/-- info: 'SvelteStatic.Pkg00Front17.RaisesC.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.RaisesC.code

/-- info: 'SvelteStatic.Pkg00Front17.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.error

/-- info: 'SvelteStatic.Pkg00Front17.error_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.error_code

/-- info: 'SvelteStatic.Pkg00Front17.clauses_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.clauses_defined

/-- info: 'SvelteStatic.Pkg00Front17.clauses_nodup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.clauses_nodup

/-- info: 'SvelteStatic.Pkg00Front17.catalogue_clauses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.catalogue_clauses

/-- info: 'SvelteStatic.Pkg00Front17.thrown_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.thrown_code

/-- info: 'SvelteStatic.Pkg00Front17.run_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.run_codes

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.template_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.template_

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.depth_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.depth_

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.depthMicro_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.depthMicro_

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.inspectUnsafe_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.inspectUnsafe_

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.bindUndefined_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.bindUndefined_

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.mem_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.mem_

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.lit_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.lit_

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.gvar_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.gvar_

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.idleM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.idleM

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.depthBoundary_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.depthBoundary_

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.setContext_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.setContext_

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.commit_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.commit_

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.s7_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.s7_reach

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.s8_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.s8_reach

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.top_code' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.top_code

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.setAfterInit_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.setAfterInit_

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.lifecycleOutside_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.lifecycleOutside_

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.legacyOnly_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.legacyOnly_

/-- info: 'SvelteStatic.Pkg00Front17.FoundB.resetOnerror_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundB.resetOnerror_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.find_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.find_mem

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.legacyMethods_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.legacyMethods_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.idPrefix_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.idPrefix_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.html_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.html_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.hydrateMismatch_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.hydrateMismatch_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.hydrateUser_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.hydrateUser_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.hydratableContext_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.hydratableContext_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.clobbering_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.clobbering_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.reactiveClass_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.reactiveClass_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.subscriberUpdate_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.subscriberUpdate_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.springSet_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.springSet_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.springAssign_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.springAssign_

/-- info: 'SvelteStatic.Pkg00Front17.covered_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.covered_clauses

/-- info: 'SvelteStatic.Pkg00Front17.found_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.found_clauses

/-- info: 'SvelteStatic.Pkg00Front17.found_got' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.found_got

/-- info: 'SvelteStatic.Pkg00Front17WarnState.attempt_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.attempt_ok

/-- info: 'SvelteStatic.Pkg00Front17WarnState.attempt_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.attempt_err

/-- info: 'SvelteStatic.Pkg00Front17WarnState.keep_exec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.keep_exec

/-- info: 'SvelteStatic.Pkg00Front17WarnState.scan_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.scan_exec

/-- info: 'SvelteStatic.Pkg00Front17WarnState.search_every' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.search_every

/-- info: 'SvelteStatic.Pkg00Front17WarnState.assign_every' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.assign_every

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Late.of_keep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Late.of_keep

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Late.warn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Late.warn

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Late.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Late.bind

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Late.run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Late.run

/-- info: 'SvelteStatic.Pkg00Front17WarnState.keep_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.keep_new

/-- info: 'SvelteStatic.Pkg00Front17WarnState.mutate_threw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.mutate_threw

/-- info: 'SvelteStatic.Pkg00Front17WarnState.mutate_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.mutate_quiet

/-- info: 'SvelteStatic.Pkg00Front17WarnState.mutate_undefined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.mutate_undefined

/-- info: 'SvelteStatic.Pkg00Front17WarnState.binding_commented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.binding_commented

/-- info: 'SvelteStatic.Pkg00Front17WarnState.snapshot_commented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.snapshot_commented

/-- info: 'SvelteStatic.Pkg00Front17WarnState.site_commented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.site_commented

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Wd.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Wd.trans

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Wd.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Wd.same

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Wd.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Wd.refl

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Wd.emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Wd.emit

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_run

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_handle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_handle

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_get

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_check

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_commit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_commit

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_finish

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_exec

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_upd

/-- info: 'SvelteStatic.Pkg00Front17WarnState.touch_after' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.touch_after

/-- info: 'SvelteStatic.Pkg00Front17WarnState.wd_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.wd_after

/-- info: 'SvelteStatic.Pkg00Front17WarnState.inert_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.inert_only

/-- info: 'SvelteStatic.Pkg00Front17WarnState.live_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.live_silent

/-- info: 'SvelteStatic.Pkg00Front17WarnState.threw_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.threw_silent

/-- info: 'SvelteStatic.Pkg00Front17WarnState.first_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.first_silent

/-- info: 'SvelteStatic.Pkg00Front17Warn.srcs_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.srcs_exact

/-- info: 'SvelteStatic.Pkg00Front17Warn.record_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.record_exact

/-- info: 'SvelteStatic.Pkg00Front17Warn.direct_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.direct_silent

/-- info: 'SvelteStatic.Pkg00Front17Warn.op_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.op_exact

/-- info: 'SvelteStatic.Pkg00Front17Warn.Ops.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.Ops.one

/-- info: 'SvelteStatic.Pkg00Front17Warn.Ops.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.Ops.append

/-- info: 'SvelteStatic.Pkg00Front17Warn.ops_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.ops_exact

/-- info: 'SvelteStatic.Pkg00Front17Warn.of_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.of_program

/-- info: 'SvelteStatic.Pkg00Front17Warn.no_other_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.no_other_warnings

/-- info: 'SvelteStatic.Pkg00Front17Warn.hydration_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Warn.hydration_ops

/-- info: 'SvelteStatic.Pkg00Front17Quiet.ignoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.ignoring

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_search

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_assign

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_snapshot

/-- info: 'SvelteStatic.Pkg00Front17Quiet.kw_child' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.kw_child

/-- info: 'SvelteStatic.Pkg00Front17Quiet.child_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.child_quiet

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_ignored

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_rest

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_throws

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_binding

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_check

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_live

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_first

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_threw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_threw

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_fall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_fall

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_handler

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_hydration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_hydration

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_failed

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_clobbered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_clobbered

/-- info: 'SvelteStatic.Pkg00Front17Quiet.quiet_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.quiet_ops

/-- info: 'SvelteStatic.Pkg00Front17.seen_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.seen_code

/-- info: 'SvelteStatic.Pkg00Front17.steps_clauses' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.steps_clauses

/-- info: 'SvelteStatic.Pkg00Front17.stepClauses_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.stepClauses_defined

/-- info: 'SvelteStatic.Pkg00Front17.FoundA.inspectExpression_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundA.inspectExpression_

/-- info: 'SvelteStatic.Pkg00Front17.FoundC.hydrateSvelte_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.FoundC.hydrateSvelte_

/-- info: 'SvelteStatic.Pkg00Front17.covered_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17.covered_steps

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_debugged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_debugged

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_inspected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_inspected

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_teardown

/-- info: 'SvelteStatic.Pkg00Front17Quiet.op_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17Quiet.op_head

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Ea.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Ea.trans

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Ea.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Ea.same

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Ea.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Ea.refl

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Ea.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Ea.emit

/-- info: 'SvelteStatic.Pkg00Front17WarnState.Ea.warn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.Ea.warn

/-- info: 'SvelteStatic.Pkg00Front17WarnState.ea_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.ea_run

/-- info: 'SvelteStatic.Pkg00Front17WarnState.ea_handle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.ea_handle

/-- info: 'SvelteStatic.Pkg00Front17WarnState.ea_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.ea_get

/-- info: 'SvelteStatic.Pkg00Front17WarnState.ea_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.ea_check

/-- info: 'SvelteStatic.Pkg00Front17WarnState.ea_commit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.ea_commit

/-- info: 'SvelteStatic.Pkg00Front17WarnState.ea_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.ea_finish

/-- info: 'SvelteStatic.Pkg00Front17WarnState.ea_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.ea_exec

/-- info: 'SvelteStatic.Pkg00Front17WarnState.ea_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.ea_upd

/-- info: 'SvelteStatic.Pkg00Front17WarnState.inert_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.inert_each

/-- info: 'SvelteStatic.Pkg00Front17WarnState.copy_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.copy_lost

/-- info: 'SvelteStatic.Pkg00Front17WarnState.snapshot_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.snapshot_err

/-- info: 'SvelteStatic.Pkg00Front17WarnState.copy_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.copy_exact

/-- info: 'SvelteStatic.Pkg00Front17WarnState.collect_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.collect_exact

/-- info: 'SvelteStatic.Pkg00Front17WarnState.tag_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.tag_exact

/-- info: 'SvelteStatic.Pkg00Front17WarnState.inspect_reads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.inspect_reads

/-- info: 'SvelteStatic.Pkg00Front17WarnState.inspect_idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.inspect_idx

/-- info: 'SvelteStatic.Pkg00Front17WarnState.inspect_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.inspect_props

/-- info: 'SvelteStatic.Pkg00Front17WarnState.inspect_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.inspect_clone

/-- info: 'SvelteStatic.Pkg00Front17WarnState.inspect_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.inspect_list

/-- info: 'SvelteStatic.Pkg00Front17WarnState.inspect_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front17WarnState.inspect_keeps
