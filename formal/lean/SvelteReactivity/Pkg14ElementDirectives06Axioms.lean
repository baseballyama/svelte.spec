/-
  Annex D.1, package 14-element-directives-06 (sec-applyaction, sec-applyattachment, sec-deepreadstate): axiom
  audit of the theorems of `Pkg14ElementDirectives06*.lean`. Each `#guard_msgs` fails the build if a
  theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. The checks of `Pkg14ElementDirectives06Examples.lean` are
  imported so that they are built.
-/
import SvelteReactivity.Pkg14ElementDirectives06Examples

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_untracked

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_untracked_effect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_untracked_effect

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.exec_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.exec_untracked

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_not_reapplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_not_reapplied

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_update

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_update_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_update_history

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.update_of_payload' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.update_of_payload

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_update_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_update_throws

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.flush_fails' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.flush_fails

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.fail_handles' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.fail_handles

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.flush_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.flush_settled

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_update_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_update_only

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_update_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_update_deep

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.deep_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.deep_covers

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.alters_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.alters_changes

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.deep_ignores' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.deep_ignores

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.deep_ignored' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.deep_ignored

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.lift_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.lift_exec

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_update_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_update_tracked

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.rerunUpd_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.rerunUpd_reads

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.needs_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.needs_same

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_effect_active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_effect_active

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_effect_created' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_effect_created

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_effect_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_effect_destroyed

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_effect_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_effect_runs

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.exec_inactive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.exec_inactive

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.remove_dead' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.remove_dead

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_change

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_change_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_change_dep

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_deps

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_tracking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_tracking

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_tracking_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_tracking_dep

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_independent

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_effect_active' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_effect_active

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_effect_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_effect_destroyed

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_effect_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_effect_independent

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.kill_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.kill_attach

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.use_update_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.use_update_settled

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.flush_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.flush_next

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_change_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_change_settled

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.attach_tracking_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.attach_tracking_settled

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.effects_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.effects_settled

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.handlers_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.handlers_ok

/-- info: 'SvelteReactivity.Pkg14ElementDirectives06.initUpd_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg14ElementDirectives06.initUpd_reads
