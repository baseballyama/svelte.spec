/-
  Annex D.5 (SvelteStatic): axiom audit of the theorems to which the catalogue of runtime codes
  (`RowsRuntime.lean`) ties a code, in the form of sec-annex-d-lean-checking. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). The theorems belong to their libraries, whose own audits
  list them too.
-/

import SvelteStatic.RowsRuntime

/-- info: 'SvelteLegacy.LegacyFull.Ext.cyc_exceeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.Ext.cyc_exceeds

/-- info: 'SvelteAsync.Full.ext_get_abort_signal_after_await' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_get_abort_signal_after_await

/-- info: 'SvelteAsync.Full.ext_get_abort_signal_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteAsync.Full.ext_get_abort_signal_outside

/-- info: 'SvelteSSR.HSer.render_hydrate_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.render_hydrate_missing

/-- info: 'SvelteSSR.Api.hydrate_mismatch_no_recover' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.Api.hydrate_mismatch_no_recover

/-- info: 'SvelteElements.Full.raw_in_custom' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.raw_in_custom

/-- info: 'SvelteRender.Comp.bind_undefined' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.bind_undefined

/-- info: 'SvelteReactivity.StateExt.rest_set' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.rest_set

/-- info: 'SvelteElements.place_cannotCross_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.place_cannotCross_iff

/-- info: 'SvelteElements.Full.mismatch' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.mismatch

/-- info: 'SvelteReactivity.StateExt.pdefine_fixed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pdefine_fixed

/-- info: 'SvelteReactivity.StateExt.unsafe_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.unsafe_set

/-- info: 'SvelteRender.Comp.handle_reset_sync' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.handle_reset_sync

/-- info: 'SvelteReactivity.StateExt.Rows46Gap.console_assign_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Rows46Gap.console_assign_log

/-- info: 'SvelteSSR.Api.hydrate_mismatch_recover' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.Api.hydrate_mismatch_recover

/-- info: 'SvelteLegacy.LegacyFull.R1920B.runRun_warns_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.R1920B.runRun_warns_iff

/-- info: 'SvelteRender.Comp.unmount_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.unmount_twice

/-- info: 'SvelteReactivity.StateExt.own_binding_exec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_binding_exec

/-- info: 'SvelteReactivity.StateExt.own_mutation_warns' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_mutation_warns

/-- info: 'SvelteReactivity.StateExt.dev_eq_value' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.dev_eq_value

/-- info: 'SvelteRender.Comp.reset_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.reset_twice

/-- info: 'SvelteSSR.Api.render_sync_await_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Api.render_sync_await_invalid

/-- info: 'SvelteSSR.Hydratable.srv_clobbering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Hydratable.srv_clobbering

/-- info: 'SvelteSSR.Hydratable.render_hydratable_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Hydratable.render_hydratable_rejected

/-- info: 'SvelteSSR.Api.render_csp_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Api.render_csp_invalid

/-- info: 'SvelteSSR.Api.render_id_prefix_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Api.render_id_prefix_invalid

/-- info: 'SvelteSSR.Hydratable.srv_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Hydratable.srv_context

/-- info: 'SvelteSSR.Hydratable.serialize_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Hydratable.serialize_unresolved

/-- info: 'SvelteElements.Full.create_renderer_resolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.create_renderer_resolution

/-- info: 'SvelteRender.Comp.outside_throws' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.outside_throws

/-- info: 'SvelteRender.Comp.ctxGet_missing' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.ctxGet_missing

/-- info: 'SvelteReactivity.StateExt.snapshot_warn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.snapshot_warn

/-- info: 'SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_requires_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_requires_async
