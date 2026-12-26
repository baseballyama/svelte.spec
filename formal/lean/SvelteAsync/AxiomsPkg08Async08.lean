/-
  Annex D.9 (SvelteAsync), work package 08-async-08 (async.script.suspend, async.script.context-restored,
  async.script.set-context, async.script.destroyed, async.script.exports, async.derived.in-step,
  async.derived.orphan, async.derived.server-module, async.ssr.script): axiom audit. Each `#guard_msgs` fails
  the build if a theorem of the files `Pkg08Async08*.lean` depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is listed
  here: 186 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg08Async08Exe
import SvelteAsync.Pkg08Async08Examples

/-- info: 'SvelteAsync.Pkg08Async08.run_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.run_reach

/-- info: 'SvelteAsync.Pkg08Async08.drain_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.drain_reach

/-- info: 'SvelteAsync.Pkg08Async08.lastOf_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.lastOf_snoc

/-- info: 'SvelteAsync.Pkg08Async08.lastOf_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.lastOf_some

/-- info: 'SvelteAsync.Pkg08Async08.lastOf_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.lastOf_isSome

/-- info: 'SvelteAsync.Pkg08Async08.sacts_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.sacts_append

/-- info: 'SvelteAsync.Pkg08Async08.Same.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Same.refl

/-- info: 'SvelteAsync.Pkg08Async08.Same.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Same.trans

/-- info: 'SvelteAsync.Pkg08Async08.same_act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.same_act

/-- info: 'SvelteAsync.Pkg08Async08.same_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.same_upd

/-- info: 'SvelteAsync.Pkg08Async08.same_enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.same_enter

/-- info: 'SvelteAsync.Pkg08Async08.same_thread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.same_thread

/-- info: 'SvelteAsync.Pkg08Async08.exec_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_same

/-- info: 'SvelteAsync.Pkg08Async08.exec_amb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_amb

/-- info: 'SvelteAsync.Pkg08Async08.exec_susp_amb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_susp_amb

/-- info: 'SvelteAsync.Pkg08Async08.exec_susp_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_susp_ne

/-- info: 'SvelteAsync.Pkg08Async08.exec_not_stop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_not_stop

/-- info: 'SvelteAsync.Pkg08Async08.sacts_act' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.sacts_act

/-- info: 'SvelteAsync.Pkg08Async08.enter_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.enter_log

/-- info: 'SvelteAsync.Pkg08Async08.enter_comps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.enter_comps

/-- info: 'SvelteAsync.Pkg08Async08.exec_sacts_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_sacts_other

/-- info: 'SvelteAsync.Pkg08Async08.Path.resume' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Path.resume

/-- info: 'SvelteAsync.Pkg08Async08.Path.ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Path.ne

/-- info: 'SvelteAsync.Pkg08Async08.Anc.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Anc.mono

/-- info: 'SvelteAsync.Pkg08Async08.Anc.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Anc.append

/-- info: 'SvelteAsync.Pkg08Async08.AllGood.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.AllGood.snoc

/-- info: 'SvelteAsync.Pkg08Async08.AmbOk.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.AmbOk.congr

/-- info: 'SvelteAsync.Pkg08Async08.AmbOk.enter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.AmbOk.enter

/-- info: 'SvelteAsync.Pkg08Async08.TagOk.enter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.TagOk.enter

/-- info: 'SvelteAsync.Pkg08Async08.TagOk.func' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.TagOk.func

/-- info: 'SvelteAsync.Pkg08Async08.J.threads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.threads

/-- info: 'SvelteAsync.Pkg08Async08.J.amb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.amb

/-- info: 'SvelteAsync.Pkg08Async08.J.enter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.enter

/-- info: 'SvelteAsync.Pkg08Async08.J.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.emit

/-- info: 'SvelteAsync.Pkg08Async08.J.act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.act

/-- info: 'SvelteAsync.Pkg08Async08.J.expose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.expose

/-- info: 'SvelteAsync.Pkg08Async08.J.setCtx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.setCtx

/-- info: 'SvelteAsync.Pkg08Async08.J.derNew' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.derNew

/-- info: 'SvelteAsync.Pkg08Async08.exec_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_J

/-- info: 'SvelteAsync.Pkg08Async08.getLast?_cons_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.getLast?_cons_ne

/-- info: 'SvelteAsync.Pkg08Async08.EndOk.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.EndOk.cons

/-- info: 'SvelteAsync.Pkg08Async08.exec_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_path

/-- info: 'SvelteAsync.Pkg08Async08.Fr.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Fr.refl

/-- info: 'SvelteAsync.Pkg08Async08.Fr.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Fr.trans

/-- info: 'SvelteAsync.Pkg08Async08.scripts_append_func' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.scripts_append_func

/-- info: 'SvelteAsync.Pkg08Async08.Same.fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Same.fr

/-- info: 'SvelteAsync.Pkg08Async08.exec_fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_fr

/-- info: 'SvelteAsync.Pkg08Async08.fr_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.fr_act

/-- info: 'SvelteAsync.Pkg08Async08.fr_emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.fr_emit

/-- info: 'SvelteAsync.Pkg08Async08.KX.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.KX.fr

/-- info: 'SvelteAsync.Pkg08Async08.KX.amb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.KX.amb

/-- info: 'SvelteAsync.Pkg08Async08.finish_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.finish_K

/-- info: 'SvelteAsync.Pkg08Async08.J.congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.J.congr

/-- info: 'SvelteAsync.Pkg08Async08.finish_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.finish_J

/-- info: 'SvelteAsync.Pkg08Async08.resumeF_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumeF_script

/-- info: 'SvelteAsync.Pkg08Async08.resumeF_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumeF_other

/-- info: 'SvelteAsync.Pkg08Async08.finish_fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.finish_fr

/-- info: 'SvelteAsync.Pkg08Async08.Inv.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Inv.fr

/-- info: 'SvelteAsync.Pkg08Async08.init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.init_inv

/-- info: 'SvelteAsync.Pkg08Async08.create_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.create_inv

/-- info: 'SvelteAsync.Pkg08Async08.deliver_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.deliver_J

/-- info: 'SvelteAsync.Pkg08Async08.emits_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.emits_J

/-- info: 'SvelteAsync.Pkg08Async08.getElem?_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.getElem?_split

/-- info: 'SvelteAsync.Pkg08Async08.resume_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resume_script

/-- info: 'SvelteAsync.Pkg08Async08.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.step_inv

/-- info: 'SvelteAsync.Pkg08Async08.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.reach_inv

/-- info: 'SvelteAsync.Pkg08Async08.sacts_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.sacts_split

/-- info: 'SvelteAsync.Pkg08Async08.Path.next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Path.next

/-- info: 'SvelteAsync.Pkg08Async08.script_follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.script_follows

/-- info: 'SvelteAsync.Pkg08Async08.resumes_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumes_after

/-- info: 'SvelteAsync.Pkg08Async08.await_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.await_value

/-- info: 'SvelteAsync.Pkg08Async08.settle_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.settle_once

/-- info: 'SvelteAsync.Pkg08Async08.content_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.content_after

/-- info: 'SvelteAsync.Pkg08Async08.text_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.text_value

/-- info: 'SvelteAsync.Pkg08Async08.derived_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.derived_value

/-- info: 'SvelteAsync.Pkg08Async08.suspended_goes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.suspended_goes_on

/-- info: 'SvelteAsync.Pkg08Async08.set_context_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.set_context_before

/-- info: 'SvelteAsync.Pkg08Async08.get_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.get_context

/-- info: 'SvelteAsync.Pkg08Async08.context_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.context_found

/-- info: 'SvelteAsync.Pkg08Async08.set_context_throws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.set_context_throws

/-- info: 'SvelteAsync.Pkg08Async08.set_context_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.set_context_reported

/-- info: 'SvelteAsync.Pkg08Async08.resumeF_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumeF_dead

/-- info: 'SvelteAsync.Pkg08Async08.resumeF_dead_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumeF_dead_stop

/-- info: 'SvelteAsync.Pkg08Async08.finish_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.finish_quiet

/-- info: 'SvelteAsync.Pkg08Async08.step_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.step_dead

/-- info: 'SvelteAsync.Pkg08Async08.destroyed_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.destroyed_silent

/-- info: 'SvelteAsync.Pkg08Async08.instance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.instance_eq

/-- info: 'SvelteAsync.Pkg08Async08.export_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.export_available

/-- info: 'SvelteAsync.Pkg08Async08.Path.early' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Path.early

/-- info: 'SvelteAsync.Pkg08Async08.export_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.export_early

/-- info: 'SvelteAsync.Pkg08Async08.create_in_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.create_in_step

/-- info: 'SvelteAsync.Pkg08Async08.created_by_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.created_by_step

/-- info: 'SvelteAsync.Pkg08Async08.step_not_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.step_not_refused

/-- info: 'SvelteAsync.Pkg08Async08.derived_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.derived_follows

/-- info: 'SvelteAsync.Pkg08Async08.orphan_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.orphan_iff

/-- info: 'SvelteAsync.Pkg08Async08.exec_no_der' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_no_der

/-- info: 'SvelteAsync.Pkg08Async08.exec_orphan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_orphan

/-- info: 'SvelteAsync.Pkg08Async08.orphan_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.orphan_handler

/-- info: 'SvelteAsync.Pkg08Async08.orphan_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.orphan_module

/-- info: 'SvelteAsync.Pkg08Async08.orphan_after_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.orphan_after_await

/-- info: 'SvelteAsync.Pkg08Async08.exec_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_early

/-- info: 'SvelteAsync.Pkg08Async08.exec_no_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_no_step

/-- info: 'SvelteAsync.Pkg08Async08.orphan_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.orphan_script

/-- info: 'SvelteAsync.Pkg08Async08.orphan_rejects' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.orphan_rejects

/-- info: 'SvelteAsync.Pkg08Async08.server_not_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.server_not_refused

/-- info: 'SvelteAsync.Pkg08Async08.taken_mkDer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.taken_mkDer

/-- info: 'SvelteAsync.Pkg08Async08.taken_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.taken_mono

/-- info: 'SvelteAsync.Pkg08Async08.upd_dead' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.upd_dead

/-- info: 'SvelteAsync.Pkg08Async08.exec_taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_taken

/-- info: 'SvelteAsync.Pkg08Async08.finish_taken' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.finish_taken

/-- info: 'SvelteAsync.Pkg08Async08.resumeF_taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumeF_taken

/-- info: 'SvelteAsync.Pkg08Async08.deliver_taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.deliver_taken

/-- info: 'SvelteAsync.Pkg08Async08.create_taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.create_taken

/-- info: 'SvelteAsync.Pkg08Async08.reach_taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.reach_taken

/-- info: 'SvelteAsync.Pkg08Async08.server_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.server_module

/-- info: 'SvelteAsync.Pkg08Async08.module_goes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.module_goes_on

/-- info: 'SvelteAsync.Pkg08Async08.TR.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.TR.mono

/-- info: 'SvelteAsync.Pkg08Async08.forall2_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.forall2_mono

/-- info: 'SvelteAsync.Pkg08Async08.forall2_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.forall2_append

/-- info: 'SvelteAsync.Pkg08Async08.derLe_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.derLe_refl

/-- info: 'SvelteAsync.Pkg08Async08.derLe_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.derLe_append

/-- info: 'SvelteAsync.Pkg08Async08.derLe_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.derLe_map

/-- info: 'SvelteAsync.Pkg08Async08.core_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.core_append

/-- info: 'SvelteAsync.Pkg08Async08.Sim0.act' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim0.act

/-- info: 'SvelteAsync.Pkg08Async08.core_act' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.core_act

/-- info: 'SvelteAsync.Pkg08Async08.Sim.act' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim.act

/-- info: 'SvelteAsync.Pkg08Async08.Sim0.upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim0.upd

/-- info: 'SvelteAsync.Pkg08Async08.Sim.upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim.upd

/-- info: 'SvelteAsync.Pkg08Async08.Sim0.value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim0.value

/-- info: 'SvelteAsync.Pkg08Async08.Sim0.ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim0.ctx

/-- info: 'SvelteAsync.Pkg08Async08.Sim.enter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim.enter

/-- info: 'SvelteAsync.Pkg08Async08.Sim0.newDer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim0.newDer

/-- info: 'SvelteAsync.Pkg08Async08.Sim0.thread' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim0.thread

/-- info: 'SvelteAsync.Pkg08Async08.Sim.thread' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Sim.thread

/-- info: 'SvelteAsync.Pkg08Async08.exec_sim_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_sim_same

/-- info: 'SvelteAsync.Pkg08Async08.creates_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.creates_sim

/-- info: 'SvelteAsync.Pkg08Async08.exec_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_sim

/-- info: 'SvelteAsync.Pkg08Async08.finish_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.finish_sim

/-- info: 'SvelteAsync.Pkg08Async08.finish_sim_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.finish_sim_other

/-- info: 'SvelteAsync.Pkg08Async08.tail_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.tail_sim

/-- info: 'SvelteAsync.Pkg08Async08.last_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.last_sim

/-- info: 'SvelteAsync.Pkg08Async08.resume_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resume_sim

/-- info: 'SvelteAsync.Pkg08Async08.create_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.create_sim

/-- info: 'SvelteAsync.Pkg08Async08.deliver_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.deliver_sim

/-- info: 'SvelteAsync.Pkg08Async08.forall2_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.forall2_get

/-- info: 'SvelteAsync.Pkg08Async08.forall2_erase' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.forall2_erase

/-- info: 'SvelteAsync.Pkg08Async08.busy_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.busy_sim

/-- info: 'SvelteAsync.Pkg08Async08.step_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.step_sim

/-- info: 'SvelteAsync.Pkg08Async08.created_as_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.created_as_declared

/-- info: 'SvelteAsync.Pkg08Async08.exec_srv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_srv

/-- info: 'SvelteAsync.Pkg08Async08.finish_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.finish_log

/-- info: 'SvelteAsync.Pkg08Async08.mem_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.mem_finish

/-- info: 'SvelteAsync.Pkg08Async08.resumeF_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumeF_log

/-- info: 'SvelteAsync.Pkg08Async08.resumeF_srv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumeF_srv

/-- info: 'SvelteAsync.Pkg08Async08.create_srv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.create_srv

/-- info: 'SvelteAsync.Pkg08Async08.step_srv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.step_srv

/-- info: 'SvelteAsync.Pkg08Async08.step_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.step_log

/-- info: 'SvelteAsync.Pkg08Async08.run_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.run_log

/-- info: 'SvelteAsync.Pkg08Async08.server_as_client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.server_as_client

/-- info: 'SvelteAsync.Pkg08Async08.script_not_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.script_not_refused

/-- info: 'SvelteAsync.Pkg08Async08.text_rendered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.text_rendered

/-- info: 'SvelteAsync.Pkg08Async08.reveal_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.reveal_waits

/-- info: 'SvelteAsync.Pkg08Async08.Examples.mk_creates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.mk_creates

/-- info: 'SvelteAsync.Pkg08Async08.Examples.mk_reaches' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.mk_reaches

/-- info: 'SvelteAsync.Pkg08Async08.Examples.exP_exQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.exP_exQ

/-- info: 'SvelteAsync.Pkg08Async08.Examples.at_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.at_reach

/-- info: 'SvelteAsync.Pkg08Async08.Examples.suspended_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.suspended_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.run_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.run_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.fin_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.fin_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.derived_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.derived_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.ambOk_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.ambOk_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.content_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.content_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.waits_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.waits_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.context_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.context_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.outside_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.outside_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.late_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.late_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.reported_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.reported_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.destroyed_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.destroyed_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.exports_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.exports_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.rerun_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.rerun_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.orphan_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.orphan_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.orphan_later_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.orphan_later_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.early_sat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.early_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.declared_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.declared_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.server_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.server_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.module_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.module_sat

/-- info: 'SvelteAsync.Pkg08Async08.Chain.split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Chain.split

/-- info: 'SvelteAsync.Pkg08Async08.exec_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_returns

/-- info: 'SvelteAsync.Pkg08Async08.exec_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_last

/-- info: 'SvelteAsync.Pkg08Async08.exec_throws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_throws

/-- info: 'SvelteAsync.Pkg08Async08.DoneAfter.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.DoneAfter.mono

/-- info: 'SvelteAsync.Pkg08Async08.DoneIn.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.DoneIn.mono

/-- info: 'SvelteAsync.Pkg08Async08.doneAfter_last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.doneAfter_last

/-- info: 'SvelteAsync.Pkg08Async08.exec_doneIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.exec_doneIn

/-- info: 'SvelteAsync.Pkg08Async08.result_gives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.result_gives

/-- info: 'SvelteAsync.Pkg08Async08.RestOk.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.RestOk.mono

/-- info: 'SvelteAsync.Pkg08Async08.called_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.called_value

/-- info: 'SvelteAsync.Pkg08Async08.resumeF_goes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.resumeF_goes_on

/-- info: 'SvelteAsync.Pkg08Async08.awaited_goes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.awaited_goes_on

/-- info: 'SvelteAsync.Pkg08Async08.Examples.awaited_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.awaited_sat

/-- info: 'SvelteAsync.Pkg08Async08.Examples.called_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async08.Examples.called_sat
