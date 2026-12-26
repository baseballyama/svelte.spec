/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg09ControlFlow09*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules is listed here, in file order.
-/
import SvelteRender.Pkg09ControlFlow09Command
import SvelteRender.Pkg09ControlFlow09Examples

/-- info: 'SvelteRender.Pkg09ControlFlow09.Clean.of_none' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Clean.of_none

/-- info: 'SvelteRender.Pkg09ControlFlow09.T.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.T.refl

/-- info: 'SvelteRender.Pkg09ControlFlow09.DP.d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.DP.d

/-- info: 'SvelteRender.Pkg09ControlFlow09.T.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.T.trans

/-- info: 'SvelteRender.Pkg09ControlFlow09.current_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.current_iff

/-- info: 'SvelteRender.Pkg09ControlFlow09.live_iff' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.live_iff

/-- info: 'SvelteRender.Pkg09ControlFlow09.Quiet.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Quiet.refl

/-- info: 'SvelteRender.Pkg09ControlFlow09.reportAt_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reportAt_quiet

/-- info: 'SvelteRender.Pkg09ControlFlow09.report_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.report_quiet

/-- info: 'SvelteRender.Pkg09ControlFlow09.failWith_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.failWith_quiet

/-- info: 'SvelteRender.Pkg09ControlFlow09.rans_append' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.rans_append

/-- info: 'SvelteRender.Pkg09ControlFlow09.calls_append' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.calls_append

/-- info: 'SvelteRender.Pkg09ControlFlow09.handled_rans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.handled_rans

/-- info: 'SvelteRender.Pkg09ControlFlow09.Quiet.live' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Quiet.live

/-- info: 'SvelteRender.Pkg09ControlFlow09.Quiet.t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Quiet.t

/-- info: 'SvelteRender.Pkg09ControlFlow09.Quiet.w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Quiet.w

/-- info: 'SvelteRender.Pkg09ControlFlow09.build_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.build_ok

/-- info: 'SvelteRender.Pkg09ControlFlow09.build_isOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.build_isOk

/-- info: 'SvelteRender.Pkg09ControlFlow09.build_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.build_error

/-- info: 'SvelteRender.Pkg09ControlFlow09.select_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.select_ok

/-- info: 'SvelteRender.Pkg09ControlFlow09.select_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.select_cases

/-- info: 'SvelteRender.Pkg09ControlFlow09.enter_log' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.enter_log

/-- info: 'SvelteRender.Pkg09ControlFlow09.selected_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.selected_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.select_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.select_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.T.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.T.keep

/-- info: 'SvelteRender.Pkg09ControlFlow09.Quiet.rans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Quiet.rans

/-- info: 'SvelteRender.Pkg09ControlFlow09.select_rans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.select_rans

/-- info: 'SvelteRender.Pkg09ControlFlow09.doCheck_rans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.doCheck_rans

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_rans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_rans

/-- info: 'SvelteRender.Pkg09ControlFlow09.doCheck_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.doCheck_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.mark_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.mark_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.clear_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.clear_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.runActs_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runActs_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.jobs_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.jobs_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.register_eq' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.register_eq

/-- info: 'SvelteRender.Pkg09ControlFlow09.register_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.register_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.new_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.new_run

/-- info: 'SvelteRender.Pkg09ControlFlow09.ran_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.ran_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.called_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.called_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.runThenable_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runThenable_eq

/-- info: 'SvelteRender.Pkg09ControlFlow09.runThenable_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runThenable_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_eq

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.doCheck_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.doCheck_jobs

/-- info: 'SvelteRender.Pkg09ControlFlow09.select_pending_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.select_pending_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.reportAt_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reportAt_ne

/-- info: 'SvelteRender.Pkg09ControlFlow09.failWith_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.failWith_ne

/-- info: 'SvelteRender.Pkg09ControlFlow09.failWith_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.failWith_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.select_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.select_error

/-- info: 'SvelteRender.Pkg09ControlFlow09.doCheck_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.doCheck_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_eq

/-- info: 'SvelteRender.Pkg09ControlFlow09.checkJob_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.checkJob_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.checkJob_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.checkJob_jobs

/-- info: 'SvelteRender.Pkg09ControlFlow09.foldChecks_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.foldChecks_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.foldChecks_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.foldChecks_jobs

/-- info: 'SvelteRender.Pkg09ControlFlow09.foldChecks_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.foldChecks_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.foldChecks_rans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.foldChecks_rans

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_rans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_rans

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_jobs

/-- info: 'SvelteRender.Pkg09ControlFlow09.W.mono' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.W.mono

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.T.m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.T.m

/-- info: 'SvelteRender.Pkg09ControlFlow09.M.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.M.refl

/-- info: 'SvelteRender.Pkg09ControlFlow09.M.trans' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.M.trans

/-- info: 'SvelteRender.Pkg09ControlFlow09.destroy_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.destroy_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.open_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.open_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.create_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.create_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.not_live_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.not_live_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.create_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.create_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.refresh_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.refresh_cases

/-- info: 'SvelteRender.Pkg09ControlFlow09.refresh_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.refresh_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.refresh_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.refresh_d

/-- info: 'SvelteRender.Pkg09ControlFlow09.refresh_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.refresh_jobs

/-- info: 'SvelteRender.Pkg09ControlFlow09.refresh_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.refresh_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.refreshFailed_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.refreshFailed_t

/-- info: 'SvelteRender.Pkg09ControlFlow09.runEffects_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runEffects_eq

/-- info: 'SvelteRender.Pkg09ControlFlow09.flushing_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flushing_m

/-- info: 'SvelteRender.Pkg09ControlFlow09.flushing_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flushing_j

/-- info: 'SvelteRender.Pkg09ControlFlow09.runEffects_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runEffects_g

/-- info: 'SvelteRender.Pkg09ControlFlow09.D.or_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.D.or_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.G.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.G.trans

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_g

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_g

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_no_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_no_check

/-- info: 'SvelteRender.Pkg09ControlFlow09.finish_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.finish_m

/-- info: 'SvelteRender.Pkg09ControlFlow09.finish_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.finish_j

/-- info: 'SvelteRender.Pkg09ControlFlow09.finish_clean' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.finish_clean

/-- info: 'SvelteRender.Pkg09ControlFlow09.finish_exn' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.finish_exn

/-- info: 'SvelteRender.Pkg09ControlFlow09.finish_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.finish_good

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_settled

/-- info: 'SvelteRender.Pkg09ControlFlow09.settled_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settled_w

/-- info: 'SvelteRender.Pkg09ControlFlow09.settle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settle_eq

/-- info: 'SvelteRender.Pkg09ControlFlow09.exn_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.exn_m

/-- info: 'SvelteRender.Pkg09ControlFlow09.exn_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.exn_j

/-- info: 'SvelteRender.Pkg09ControlFlow09.settle_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settle_m

/-- info: 'SvelteRender.Pkg09ControlFlow09.settle_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settle_good

/-- info: 'SvelteRender.Pkg09ControlFlow09.write_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.write_m

/-- info: 'SvelteRender.Pkg09ControlFlow09.step_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.step_m

/-- info: 'SvelteRender.Pkg09ControlFlow09.step_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.step_good

/-- info: 'SvelteRender.Pkg09ControlFlow09.init_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.init_good

/-- info: 'SvelteRender.Pkg09ControlFlow09.start_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.start_good

/-- info: 'SvelteRender.Pkg09ControlFlow09.exec_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.exec_good

/-- info: 'SvelteRender.Pkg09ControlFlow09.exec_m' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.exec_m

/-- info: 'SvelteRender.Pkg09ControlFlow09.reachable_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reachable_good

/-- info: 'SvelteRender.Pkg09ControlFlow09.Reachable.exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Reachable.exec

/-- info: 'SvelteRender.Pkg09ControlFlow09.thenable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.thenable_iff

/-- info: 'SvelteRender.Pkg09ControlFlow09.then_called_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.then_called_once

/-- info: 'SvelteRender.Pkg09ControlFlow09.hasCallbacks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.hasCallbacks_iff

/-- info: 'SvelteRender.Pkg09ControlFlow09.settle_not_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settle_not_current

/-- info: 'SvelteRender.Pkg09ControlFlow09.step_settle_not_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.step_settle_not_current

/-- info: 'SvelteRender.Pkg09ControlFlow09.not_current_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.not_current_forever

/-- info: 'SvelteRender.Pkg09ControlFlow09.destroyed_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.destroyed_ignored

/-- info: 'SvelteRender.Pkg09ControlFlow09.earlier_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.earlier_ignored

/-- info: 'SvelteRender.Pkg09ControlFlow09.reaction_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reaction_ignored

/-- info: 'SvelteRender.Pkg09ControlFlow09.destroyed_by_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.destroyed_by_unmount

/-- info: 'SvelteRender.Pkg09ControlFlow09.doCheck_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.doCheck_id

/-- info: 'SvelteRender.Pkg09ControlFlow09.fold_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.fold_id

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_id

/-- info: 'SvelteRender.Pkg09ControlFlow09.quietJobs_quietJobs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.quietJobs_quietJobs

/-- info: 'SvelteRender.Pkg09ControlFlow09.runEffects_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runEffects_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_id

/-- info: 'SvelteRender.Pkg09ControlFlow09.dom_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.dom_live

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.finish_id' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.finish_id

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_select

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.settle_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settle_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.settled_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settled_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.fulfilled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.fulfilled

/-- info: 'SvelteRender.Pkg09ControlFlow09.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.rejected

/-- info: 'SvelteRender.Pkg09ControlFlow09.settled_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settled_throws

/-- info: 'SvelteRender.Pkg09ControlFlow09.reportAt_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reportAt_skip

/-- info: 'SvelteRender.Pkg09ControlFlow09.reportAt_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reportAt_handled

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_reject

/-- info: 'SvelteRender.Pkg09ControlFlow09.not_live_noTask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.not_live_noTask

/-- info: 'SvelteRender.Pkg09ControlFlow09.settle_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settle_quiet

/-- info: 'SvelteRender.Pkg09ControlFlow09.settle_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settle_rejects

/-- info: 'SvelteRender.Pkg09ControlFlow09.rejected_without_catch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.rejected_without_catch

/-- info: 'SvelteRender.Pkg09ControlFlow09.rejected_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.rejected_reported

/-- info: 'SvelteRender.Pkg09ControlFlow09.reportAt_uncaught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reportAt_uncaught

/-- info: 'SvelteRender.Pkg09ControlFlow09.rejected_uncaught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.rejected_uncaught

/-- info: 'SvelteRender.Pkg09ControlFlow09.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.pending

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.runActs_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runActs_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.refresh_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.refresh_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.runEffects_not_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runEffects_not_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_not_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_not_stale

/-- info: 'SvelteRender.Pkg09ControlFlow09.pending_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.pending_after_flush

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.start_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.start_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_reruns_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_reruns_good

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_reruns_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_reruns_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.absent_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.absent_doc

/-- info: 'SvelteRender.Pkg09ControlFlow09.missing_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.missing_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.missing_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.missing_pending

/-- info: 'SvelteRender.Pkg09ControlFlow09.missing_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.missing_then

/-- info: 'SvelteRender.Pkg09ControlFlow09.K.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.K.refl

/-- info: 'SvelteRender.Pkg09ControlFlow09.K.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.K.trans

/-- info: 'SvelteRender.Pkg09ControlFlow09.Y.k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Y.k

/-- info: 'SvelteRender.Pkg09ControlFlow09.same_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.same_log

/-- info: 'SvelteRender.Pkg09ControlFlow09.Quiet.k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Quiet.k

/-- info: 'SvelteRender.Pkg09ControlFlow09.select_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.select_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.doCheck_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.doCheck_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_marked

/-- info: 'SvelteRender.Pkg09ControlFlow09.settleCore_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settleCore_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.runActs_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runActs_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.jobs_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.jobs_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.register_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.register_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.runThenable_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runThenable_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.run_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.run_pairwise

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_y

/-- info: 'SvelteRender.Pkg09ControlFlow09.Y.congr' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Y.congr

/-- info: 'SvelteRender.Pkg09ControlFlow09.create_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.create_y

/-- info: 'SvelteRender.Pkg09ControlFlow09.refresh_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.refresh_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.runEffects_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runEffects_y

/-- info: 'SvelteRender.Pkg09ControlFlow09.foldChecks_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.foldChecks_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_k

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_y

/-- info: 'SvelteRender.Pkg09ControlFlow09.finish_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.finish_y

/-- info: 'SvelteRender.Pkg09ControlFlow09.settle_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.settle_y

/-- info: 'SvelteRender.Pkg09ControlFlow09.step_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.step_y

/-- info: 'SvelteRender.Pkg09ControlFlow09.reachable_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reachable_y

/-- info: 'SvelteRender.Pkg09ControlFlow09.runs_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runs_distinct

/-- info: 'SvelteRender.Pkg09ControlFlow09.sync_never_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.sync_never_pending

/-- info: 'SvelteRender.Pkg09ControlFlow09.destroyed_by_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.destroyed_by_if

/-- info: 'SvelteRender.Pkg09ControlFlow09.register_no_check' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.register_no_check

/-- info: 'SvelteRender.Pkg09ControlFlow09.runActs_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runActs_jobs

/-- info: 'SvelteRender.Pkg09ControlFlow09.filter_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.filter_check

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_hydrate

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_exn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_exn

/-- info: 'SvelteRender.Pkg09ControlFlow09.hydrate_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.hydrate_start

/-- info: 'SvelteRender.Pkg09ControlFlow09.start_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.start_off

/-- info: 'SvelteRender.Pkg09ControlFlow09.plug_append' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.plug_append

/-- info: 'SvelteRender.Pkg09ControlFlow09.mem_inside' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.mem_inside

/-- info: 'SvelteRender.Pkg09ControlFlow09.locateN_plug' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.locateN_plug

/-- info: 'SvelteRender.Pkg09ControlFlow09.locateL_plug' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.locateL_plug

/-- info: 'SvelteRender.Pkg09ControlFlow09.locate_plug' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.locate_plug

/-- info: 'SvelteRender.Pkg09ControlFlow09.constBinds_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.constBinds_skip

/-- info: 'SvelteRender.Pkg09ControlFlow09.snippetBinds_skip' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.snippetBinds_skip

/-- info: 'SvelteRender.Pkg09ControlFlow09.fragScope_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.fragScope_skip

/-- info: 'SvelteRender.Pkg09ControlFlow09.ok_bind' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.ok_bind

/-- info: 'SvelteRender.Pkg09ControlFlow09.rList_around' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.rList_around

/-- info: 'SvelteRender.Pkg09ControlFlow09.inner_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.inner_render

/-- info: 'SvelteRender.Pkg09ControlFlow09.wrap_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.wrap_render

/-- info: 'SvelteRender.Pkg09ControlFlow09.node_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.node_render

/-- info: 'SvelteRender.Pkg09ControlFlow09.dom_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.dom_render

/-- info: 'SvelteRender.Pkg09ControlFlow09.plain_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.plain_healthy

/-- info: 'SvelteRender.Pkg09ControlFlow09.plainL_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.plainL_healthy

/-- info: 'SvelteRender.Pkg09ControlFlow09.calm_of_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.calm_of_plain

/-- info: 'SvelteRender.Pkg09ControlFlow09.lower_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.lower_absent

/-- info: 'SvelteRender.Pkg09ControlFlow09.good_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.good_tail

/-- info: 'SvelteRender.Pkg09ControlFlow09.step_react' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.step_react

/-- info: 'SvelteRender.Pkg09ControlFlow09.reaction_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reaction_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.reaction_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.reaction_rejects

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_none

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_after_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_after_checks

/-- info: 'SvelteRender.Pkg09ControlFlow09.runChecks_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runChecks_sc

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_tasks_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_tasks_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.create_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.create_ok

/-- info: 'SvelteRender.Pkg09ControlFlow09.opening_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.opening_j

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_opens

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_creates_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_creates_shows

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_reject

/-- info: 'SvelteRender.Pkg09ControlFlow09.runBlock_reject_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.runBlock_reject_handled

/-- info: 'SvelteRender.Pkg09ControlFlow09.start_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.start_rejects

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_rejects

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_creates_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_creates_rejects

/-- info: 'SvelteRender.Pkg09ControlFlow09.start_rejects_uncaught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.start_rejects_uncaught

/-- info: 'SvelteRender.Pkg09ControlFlow09.flush_rejects_uncaught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.flush_rejects_uncaught

/-- info: 'SvelteRender.Pkg09ControlFlow09.Cmd.sysOf_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Cmd.sysOf_calm

/-- info: 'SvelteRender.Pkg09ControlFlow09.Examples.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Examples.reach

/-- info: 'SvelteRender.Pkg09ControlFlow09.Examples.calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Examples.calm

/-- info: 'SvelteRender.Pkg09ControlFlow09.Examples.cleanB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow09.Examples.cleanB_sound
