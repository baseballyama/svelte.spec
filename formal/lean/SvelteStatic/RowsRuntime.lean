/-
  Annex D.5 (SvelteStatic), Annex C: the runtime errors and warnings of the catalogue of
  diagnostic codes (sec-diagnostics-catalogue-client-errors, sec-diagnostics-catalogue-client-warnings,
  sec-diagnostics-catalogue-server-errors, sec-diagnostics-catalogue-server-warnings,
  sec-diagnostics-catalogue-shared-errors, sec-diagnostics-catalogue-shared-warnings) tied to the
  models that raise them.

  `catalogue` lists every one of the 78 runtime codes with its kind, its mode and the requirements
  that define it, and says how far a model of Annex D raises it:

  * `thm thm model named strength connected`: the theorem `thm` states when the model `model`
    raises the code. `named` says how the statement names the code: `literal` (the code is a
    string literal of the statement), `rep k` (the statement uses the constant `k`, other than the
    model, that stands for the code: a constructor of an outcome or a field, whose docstring or
    whose type's docstring names the code), `repThmDoc k` (as `rep k`, but only the docstring of the
    theorem says that `k` stands for the code), or `modelDoc` (only the docstring of the model says
    which output is the code). `strength` says what the theorem is worth: `restates` (the proof
    unfolds the definition of the model, which contains the code: the theorem restates the
    definition), `instance` (it is about one fixed program of the model), `property` (a property
    of every input of the model, proved from other theorems or by induction). `connected` says that
    the model is executed by a command of `svelte-model` (sec-annex-d-core-executable), so that
    generated tests can exercise it; `RowsRuntimeLink.lean` checks every `true` at build time (a
    `false` is not checked, and a model may have become connected since).
  * `defOnly k connected`: an executable model raises the code (the definition `k` contains the code
    as a string literal, or its docstring names it), and no theorem states when.
  * `reserved` (sec-diagnostics-reserved), `implementationFailure`
    (sec-diagnostics-implementation-failures), `host` (sec-diagnostics-host): codes that no
    conformance test can observe, which no model raises.
  * `notModelled`: no model of Annex D raises the code; its requirement is only tested.

  Only a `property` tie to a `connected` model formalizes the requirement in the sense of
  sec-annex-d-coverage; the other ties record where the code appears in the models. The names are
  resolved when this file is elaborated (double backquotes), so a tie to a constant that does not
  exist fails the build, and `checkCatalogue` checks `named` and `defOnly` at build time
  (`#guard_msgs`). `strength` is assigned by reading the proofs and is not checked by machine. The
  code, kind, mode and "Defined by" of each entry are compared with the tables of Annex C by
  `tools/check-runtime-catalogue.js` (registered in `tools/check-lean-tests.js`).

  This module imports modules of SvelteReactivity, SvelteRender, SvelteSSR, SvelteAsync,
  SvelteLegacy and SvelteElements, none of which imports SvelteStatic. It is imported by
  `Main.lean` (the executable), not by the root of SvelteStatic, so that `lake build SvelteStatic`
  keeps depending on SvelteCore and SvelteSyntax only.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-rows-runtime).
-/
import Lean
import SvelteLegacy.ExtDepth
import SvelteLegacy.R1920BRun
import SvelteAsync.ExtSignal
import SvelteAsync.Pkg92AnnexCDiagnostics06Thm
import SvelteSSR.FullApi
import SvelteSSR.FullHydratable
import SvelteSSR.HydTable
import SvelteElements.Full.Snippets
import SvelteElements.Full.Server
import SvelteElements.Crossing
import SvelteRender.ComponentsMisc
import SvelteRender.ComponentsApi
import SvelteRender.BindEventsExtBindings
import SvelteRender.Oracle
import SvelteReactivity.StateIntRunes
import SvelteReactivity.StateExtMore
import SvelteReactivity.StateIntMut
import SvelteReactivity.Rows46GapDev
import SvelteReactivity.StateIntDev
import SvelteReactivity.StateIntClone
import SvelteReactivity.StateExtProxy

namespace SvelteStatic.RowsRuntime

open Lean

/-- The kind of a runtime code: a runtime error (thrown) or a runtime warning (reported with
    `console.warn`) (sec-diagnostics-catalogue-columns). -/
inductive RtKind where
  | error
  | warning
deriving Repr, BEq, DecidableEq

/-- How a theorem names a runtime code (sec-diagnostics-catalogue; see the file comment). -/
inductive Named where
  | literal
  | rep (k : Name)
  | repThmDoc (k : Name)
  | modelDoc
deriving Repr, BEq

/-- What a theorem about a runtime code is worth (sec-annex-d-coverage; see the file comment). -/
inductive Strength where
  | restates
  | instance
  | property
deriving Repr, BEq

/-- How a runtime code is tied to the models (sec-diagnostics-catalogue; see the file comment). -/
inductive Tie where
  | thm (thm : Name) (model : Name) (named : Named) (strength : Strength) (connected : Bool)
  | defOnly (k : Name) (connected : Bool)
  | reserved
  | implementationFailure
  | host
  | notModelled
deriving Repr, BEq

/-- An entry of the catalogue (sec-diagnostics-catalogue-columns): the code, its kind, its mode
    (`dev`, `prod`, `dev, prod` or `never`), the requirements or clauses that define it (the
    column "Defined by"), and its tie to the models. -/
structure Entry where
  code : String
  kind : RtKind
  mode : String
  definedBy : List String
  tie : Tie
deriving Repr

/-- The runtime codes of Annex C (sec-diagnostics-catalogue, in the order of its tables: client,
    server and shared errors and warnings), each tied to the model that raises it. -/
def catalogue : List Entry := [
  ⟨"async_derived_orphan", .error, "dev, prod", ["async.derived.orphan"], .notModelled⟩,
  ⟨"bind_invalid_checkbox_value", .error, "dev", ["bind.value.checkbox"], .notModelled⟩,
  ⟨"bind_invalid_export", .error, "never", ["sec-diagnostics-reserved"], .reserved⟩,
  ⟨"bind_not_bindable", .error, "never", ["sec-diagnostics-reserved"], .reserved⟩,
  ⟨"component_api_changed", .error, "dev", ["api.misuse.legacy-methods"], .notModelled⟩,
  ⟨"component_api_invalid_new", .error, "dev", ["api.misuse.new"], .notModelled⟩,
  ⟨"custom_renderer_unsupported_operation", .error, "dev, prod", ["sec-diagnostics-implementation-failures"], .implementationFailure⟩,
  ⟨"derived_references_self", .error, "dev", ["reactivity.derived.self-reference", "derived.self-reference"], .notModelled⟩,
  ⟨"each_key_duplicate", .error, "dev, prod", ["each.key.duplicate"], .defOnly ``SvelteRender.ctxOf true⟩,
  ⟨"each_key_volatile", .error, "dev", ["each.key.volatile"], .notModelled⟩,
  ⟨"effect_in_teardown", .error, "dev, prod", ["effect.in-teardown"], .notModelled⟩,
  ⟨"effect_in_unowned_derived", .error, "dev, prod", ["effect.unowned-derived"], .notModelled⟩,
  ⟨"effect_orphan", .error, "dev, prod", ["effect.orphan", "inspect.orphan", "async.script.function-context-lost"], .notModelled⟩,
  ⟨"effect_pending_outside_reaction", .error, "dev, prod", ["effect.pending.outside"], .notModelled⟩,
  ⟨"effect_update_depth_exceeded", .error, "dev, prod", ["effect.update-depth", "batch.depth-exceeded"], .thm ``SvelteLegacy.LegacyFull.Ext.cyc_exceeds ``SvelteLegacy.LegacyFull.Ext.flushD .literal .instance true⟩,
  ⟨"flush_sync_in_effect", .error, "never", ["sec-diagnostics-reserved"], .reserved⟩,
  ⟨"fork_discarded", .error, "dev, prod", ["async.fork.commit-discarded"], .notModelled⟩,
  ⟨"fork_timing", .error, "dev, prod", ["async.fork.timing"], .notModelled⟩,
  ⟨"get_abort_signal_after_await", .error, "dev, prod", ["async.abort.after-await"], .thm ``SvelteAsync.Full.ext_get_abort_signal_after_await ``SvelteAsync.Full.EProg.eval .literal .restates true⟩,
  ⟨"get_abort_signal_outside_reaction", .error, "dev, prod", ["async.abort.outside-reaction"], .thm ``SvelteAsync.Full.ext_get_abort_signal_outside ``SvelteAsync.Full.EProg.run .literal .property true⟩,
  ⟨"hydratable_missing_but_required", .error, "dev", ["api.hydratable.client.missing-dev"], .thm ``SvelteSSR.HSer.render_hydrate_missing ``SvelteSSR.Hydratable.hydratableCli (.repThmDoc ``SvelteSSR.Hydratable.COut.missingRequired) .property false⟩,
  ⟨"hydration_failed", .error, "dev, prod", ["api.hydrate.no-output-no-recover", "api.hydrate.mismatch-no-recover", "api.hydrate.user-exception-no-recover"], .thm ``SvelteSSR.Api.hydrate_mismatch_no_recover ``SvelteSSR.Api.hydrateApi .literal .restates false⟩,
  ⟨"invalid_snippet", .error, "dev", ["render.nullish"], .notModelled⟩,
  ⟨"invalid_snippet_in_custom_renderer", .error, "dev, prod", ["renderer.snippet.raw"], .thm ``SvelteElements.Full.raw_in_custom ``SvelteElements.Full.renderRaw .literal .restates false⟩,
  ⟨"lifecycle_legacy_only", .error, "dev, prod", ["lifecycle.legacy-only"], .notModelled⟩,
  ⟨"props_invalid_value", .error, "dev, prod", ["bindable.bind-undefined"], .thm ``SvelteRender.Comp.bind_undefined ``SvelteRender.Comp.BProp.create .literal .restates false⟩,
  ⟨"props_rest_readonly", .error, "dev", ["props.rest.readonly"], .thm ``SvelteReactivity.StateExt.rest_set ``SvelteReactivity.StateExt.restSet .literal .restates false⟩,
  ⟨"renderer_cannot_cross", .error, "dev, prod", ["renderer.cross.error"], .thm ``SvelteElements.place_cannotCross_iff ``SvelteElements.place (.rep ``SvelteElements.Placement.cannotCross) .restates false⟩,
  ⟨"rune_outside_svelte", .error, "dev", ["state.rune.outside-svelte"], .notModelled⟩,
  ⟨"snippet_renderer_mismatch", .error, "dev, prod", ["renderer.snippet.mismatch"], .thm ``SvelteElements.Full.mismatch ``SvelteElements.Full.renderTag .literal .restates false⟩,
  ⟨"state_descriptors_fixed", .error, "dev, prod", ["state.proxy.define-fixed"], .thm ``SvelteReactivity.StateExt.pdefine_fixed ``SvelteReactivity.StateExt.pdefine .literal .restates true⟩,
  ⟨"state_prototype_fixed", .error, "dev, prod", ["state.proxy.prototype-fixed"], .defOnly ``SvelteReactivity.StateExt.psetProto true⟩,
  ⟨"state_unsafe_mutation", .error, "dev, prod", ["state.unsafe-mutation.derived", "state.unsafe-mutation.proxy", "state.unsafe-mutation.template"], .thm ``SvelteReactivity.StateExt.unsafe_set ``SvelteReactivity.StateExt.proxySet .literal .restates true⟩,
  ⟨"svelte_boundary_reset_onerror", .error, "dev, prod", ["svelte-boundary.reset-onerror"], .thm ``SvelteRender.Comp.handle_reset_sync ``SvelteRender.Comp.bHandle (.repThmDoc ``SvelteRender.Comp.OnErr.resetSync) .restates false⟩,
  ⟨"assignment_value_stale", .warning, "dev", ["state.dev.assignment-value-stale"], .notModelled⟩,
  ⟨"await_reactivity_loss", .warning, "dev", ["async.warn.reactivity-loss"], .notModelled⟩,
  ⟨"await_waterfall", .warning, "dev", ["async.warn.waterfall"], .notModelled⟩,
  ⟨"binding_property_non_reactive", .warning, "dev", ["bind.dev.non-reactive"], .notModelled⟩,
  ⟨"console_log_state", .warning, "dev", ["state.dev.console-log"], .thm ``SvelteReactivity.StateExt.Rows46Gap.console_assign_log ``SvelteReactivity.StateExt.Rows46Gap.logVar .literal .property false⟩,
  ⟨"derived_inert", .warning, "dev, prod", ["derived.inert", "reactivity.derived.inert"], .notModelled⟩,
  ⟨"event_handler_invalid", .warning, "dev", ["event.handler.dev-warning"], .notModelled⟩,
  ⟨"hydratable_missing_but_expected", .warning, "prod", ["api.hydratable.client.missing-prod"], .thm ``SvelteSSR.HSer.render_hydrate_missing ``SvelteSSR.Hydratable.hydratableCli .literal .property false⟩,
  ⟨"hydration_attribute_changed", .warning, "dev", ["attr.runtime.hydration-src-warning", "hydrate.attribute.repair"], .notModelled⟩,
  ⟨"hydration_html_changed", .warning, "dev", ["html-tag.hydrate.warning"], .notModelled⟩,
  ⟨"hydration_mismatch", .warning, "dev, prod", ["hydrate.mismatch.warning"], .thm ``SvelteSSR.Api.hydrate_mismatch_recover ``SvelteSSR.Api.hydrateApi .literal .restates false⟩,
  ⟨"invalid_raw_snippet_render", .warning, "dev", ["snippet.raw.single-element"], .notModelled⟩,
  ⟨"legacy_recursive_reactive_block", .warning, "dev, prod", ["legacy.api.run-recursive"], .thm ``SvelteLegacy.LegacyFull.R1920B.runRun_warns_iff ``SvelteLegacy.LegacyFull.R1920B.runRun .modelDoc .property true⟩,
  ⟨"lifecycle_double_unmount", .warning, "dev", ["component.unmount.not-mounted"], .thm ``SvelteRender.Comp.unmount_twice ``SvelteRender.Comp.unmountReg (.rep ``SvelteRender.Comp.UnmountResult.mk) .restates false⟩,
  ⟨"ownership_invalid_binding", .warning, "dev", ["state.dev.ownership-binding", "props.ownership.binding"], .thm ``SvelteReactivity.StateExt.own_binding_exec ``SvelteReactivity.StateExt.ownBinding .literal .restates false⟩,
  ⟨"ownership_invalid_mutation", .warning, "dev", ["state.dev.ownership-mutation", "props.mutate.warning"], .thm ``SvelteReactivity.StateExt.own_mutation_warns ``SvelteReactivity.StateExt.ownMutation .literal .restates false⟩,
  ⟨"select_multiple_invalid_value", .warning, "dev, prod", ["html.select.multiple-invalid", "bind.select.multiple-invalid"], .defOnly ``SvelteRender.BindEventsExt.selectMultipleWarns true⟩,
  ⟨"state_proxy_equality_mismatch", .warning, "dev", ["state.dev.equality-operator", "state.dev.equality-array-methods"], .thm ``SvelteReactivity.StateExt.dev_eq_value ``SvelteReactivity.StateExt.devStrictEq .literal .restates false⟩,
  ⟨"svelte_boundary_reset_noop", .warning, "dev, prod", ["svelte-boundary.reset-noop"], .thm ``SvelteRender.Comp.reset_twice ``SvelteRender.Comp.bReset (.repThmDoc ``SvelteRender.Comp.BEv.warnNoop) .restates false⟩,
  ⟨"transition_slide_display", .warning, "dev", ["lib.transition.slide.warning"], .notModelled⟩,
  ⟨"async_local_storage_unavailable", .error, "dev, prod", ["sec-diagnostics-host"], .host⟩,
  ⟨"await_invalid", .error, "dev, prod", ["svelte-boundary.server.transform-promise", "async.ssr.sync-invalid"], .thm ``SvelteSSR.Api.render_sync_await_invalid ``SvelteSSR.Api.renderComponent .literal .restates false⟩,
  ⟨"dynamic_element_invalid_tag", .error, "dev, prod", ["svelte-element.server.invalid-tag"], .notModelled⟩,
  ⟨"html_deprecated", .error, "dev, prod", ["api.render.html-deprecated"], .notModelled⟩,
  ⟨"hydratable_clobbering", .error, "dev", ["api.hydratable.server.clobbering"], .thm ``SvelteSSR.Hydratable.srv_clobbering ``SvelteSSR.Hydratable.hydratableSrv (.rep ``SvelteSSR.Hydratable.SOut.ok) .restates false⟩,
  ⟨"hydratable_serialization_failed", .error, "dev, prod", ["api.hydratable.server.rejected", "api.hydratable.server.unserializable-promise"], .thm ``SvelteSSR.Hydratable.render_hydratable_rejected ``SvelteSSR.Api.renderComponent .literal .property false⟩,
  ⟨"invalid_csp", .error, "dev, prod", ["api.render.csp-invalid"], .thm ``SvelteSSR.Api.render_csp_invalid ``SvelteSSR.Api.renderApi .literal .restates false⟩,
  ⟨"invalid_id_prefix", .error, "dev, prod", ["api.render.id-prefix-invalid"], .thm ``SvelteSSR.Api.render_id_prefix_invalid ``SvelteSSR.Api.renderComponent .literal .restates false⟩,
  ⟨"lifecycle_function_unavailable", .error, "dev, prod", ["async.fork.server", "component.mount.server"], .notModelled⟩,
  ⟨"server_context_required", .error, "dev, prod", ["api.hydratable.server.context"], .thm ``SvelteSSR.Hydratable.srv_context ``SvelteSSR.Hydratable.hydratableSrv (.rep ``SvelteSSR.Hydratable.SOut.contextRequired) .restates false⟩,
  ⟨"unresolved_hydratable", .warning, "dev, prod", ["api.hydratable.server.unresolved"], .thm ``SvelteSSR.Hydratable.serialize_unresolved ``SvelteSSR.Hydratable.serializeHydratables .literal .restates false⟩,
  ⟨"custom_renderer_unavailable_on_server", .error, "dev, prod", ["renderer.server.module-stub"], .thm ``SvelteElements.Full.create_renderer_resolution ``SvelteElements.Full.createRenderer .literal .restates false⟩,
  ⟨"experimental_async_required", .error, "dev, prod", ["diag.experimental_async_required.fork", "diag.experimental_async_required.hydratable"], .thm ``SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_requires_async ``SvelteAsync.Pkg92AnnexCDiagnostics06.traceOf (.rep ``SvelteAsync.Pkg92AnnexCDiagnostics06.Err.asyncRequired) .property true⟩,
  ⟨"invalid_default_snippet", .error, "dev, prod", ["snippet.props.invalid-default", "legacy.let.children-invalid"], .notModelled⟩,
  ⟨"invalid_snippet_arguments", .error, "dev", ["snippet.value.direct-call"], .notModelled⟩,
  ⟨"invariant_violation", .error, "dev", ["sec-diagnostics-implementation-failures"], .implementationFailure⟩,
  ⟨"lifecycle_outside_component", .error, "dev, prod", ["context.outside", "lifecycle.outside", "legacy.dispatcher.outside"], .thm ``SvelteRender.Comp.outside_throws ``SvelteRender.Comp.withContext .literal .restates false⟩,
  ⟨"missing_context", .error, "dev, prod", ["context.create.missing"], .thm ``SvelteRender.Comp.ctxGet_missing ``SvelteRender.Comp.ctxGet .literal .restates false⟩,
  ⟨"set_context_after_init", .error, "dev, prod", ["async.script.set-context", "context.set.after-init"], .notModelled⟩,
  ⟨"snippet_without_render_tag", .error, "dev", ["snippet.value.stringify"], .notModelled⟩,
  ⟨"store_invalid_shape", .error, "dev", ["store.sub.invalid-shape"], .notModelled⟩,
  ⟨"svelte_element_invalid_this_value", .error, "dev", ["svelte-element.invalid-this-value"], .notModelled⟩,
  ⟨"dynamic_void_element_content", .warning, "dev", ["svelte-element.void-content-warning"], .notModelled⟩,
  ⟨"state_snapshot_uncloneable", .warning, "dev", ["state.snapshot.warning", "debug.log.uncloneable"], .thm ``SvelteReactivity.StateExt.snapshot_warn ``SvelteReactivity.StateExt.snapshot .literal .restates true⟩
]

/-! ## The check of the ties -/

/-- Whether an expression contains the string literal `s` (sec-diagnostic-codes). -/
def hasStr (s : String) (e : Expr) : Bool :=
  (e.find? fun
    | .lit (.strVal t) => t == s
    | _ => false).isSome

/-- Whether the docstring of `n` names the code `c` between backquotes (sec-diagnostic-codes). -/
def docNames (n : Name) (c : String) : CoreM Bool := do
  match ← findDocString? (← getEnv) n with
  | some d => return (d.splitOn ("`" ++ c ++ "`")).length > 1
  | none => return false

/-- Check one tie (see the file comment): `none` when it holds, otherwise the reason
    (sec-diagnostics-catalogue). -/
def checkTie (e : Entry) : CoreM (Option String) := do
  let env ← getEnv
  match e.tie with
  | .thm thm model named _ _ =>
    match env.find? thm with
    | some (.thmInfo t) =>
      let used := t.type.getUsedConstants
      if !(used.contains model) then return some s!"{thm} does not use {model}"
      match named with
      | .literal =>
        return if hasStr e.code t.type then none else some s!"{thm} does not state {e.code}"
      | .rep k =>
        if k == model then return some s!"{k} is the model, not a representation of {e.code}"
        if !(used.contains k) then return some s!"{thm} does not use {k}"
        let ok := (← docNames k e.code) || (← docNames k.getPrefix e.code)
        return if ok then none else some s!"no docstring of {k} names {e.code}"
      | .repThmDoc k =>
        if k == model then return some s!"{k} is the model, not a representation of {e.code}"
        if !(used.contains k) then return some s!"{thm} does not use {k}"
        return if (← docNames thm e.code) then none else some s!"no docstring of {thm} names {e.code}"
      | .modelDoc =>
        return if (← docNames model e.code) then none else some s!"no docstring of {model} names {e.code}"
    | _ => return some s!"{thm} is not a theorem"
  | .defOnly k _ =>
    match env.find? k with
    | some ci =>
      let inValue := match ci.value? with
        | some v => hasStr e.code v
        | none => false
      return if inValue || (← docNames k e.code) then none else some s!"{k} does not raise {e.code}"
    | none => return some s!"{k} is not a constant"
  | _ => return none

/-- The tag of a tie, for the summary (sec-diagnostics-catalogue). -/
def Tie.tag : Tie → String
  | .thm _ _ _ .restates _ => "restates"
  | .thm _ _ _ .instance _ => "instance"
  | .thm _ _ _ .property c => if c then "property+connected" else "property"
  | .defOnly _ _ => "defOnly"
  | .reserved => "reserved"
  | .implementationFailure => "implementationFailure"
  | .host => "host"
  | .notModelled => "notModelled"

/-- Check every tie of the catalogue and summarize the number of codes of each kind of tie
    (sec-diagnostics-catalogue). -/
def checkCatalogue : CoreM String := do
  let mut errs : Array String := #[]
  for e in catalogue do
    if let some m ← checkTie e then errs := errs.push s!"{e.code}: {m}"
  if !errs.isEmpty then throwError (String.intercalate "\n" errs.toList)
  let tags := ["property+connected", "property", "instance", "restates", "defOnly", "reserved",
    "implementationFailure", "host", "notModelled"]
  let counts := tags.map fun t => s!"{t} {(catalogue.filter (·.tie.tag == t)).length}"
  return s!"{catalogue.length} runtime codes: " ++ String.intercalate ", " counts

-- The codes of the catalogue are distinct.
#guard (catalogue.map (·.code)).eraseDups.length == catalogue.length

/-- info: "78 runtime codes: property+connected 3, property 4, instance 1, restates 26, defOnly 3, reserved 3, implementationFailure 2, host 1, notModelled 35" -/
#guard_msgs in #eval checkCatalogue

/-! ## The command -/

/-- The JSON of a tie: its kind and the names it refers to (sec-annex-d-core-executable). -/
def Tie.toJson : Tie → Json
  | .thm t m nm st c =>
    Json.mkObj [("kind", "thm"), ("theorem", toString t), ("model", toString m),
      ("named", match nm with
        | .literal => Json.str "literal"
        | .rep k => Json.mkObj [("rep", toString k)]
        | .repThmDoc k => Json.mkObj [("repThmDoc", toString k)]
        | .modelDoc => Json.str "modelDoc"),
      ("strength", match st with
        | .restates => "restates" | .instance => "instance" | .property => "property"),
      ("connected", c)]
  | .defOnly k c => Json.mkObj [("kind", "defOnly"), ("constant", toString k), ("connected", c)]
  | t => Json.mkObj [("kind", t.tag)]

/-- `svelte-model runtime-catalogue` (sec-annex-d-core-executable): the catalogue of the runtime
    codes of Annex C with their ties to the models (sec-diagnostics-catalogue); it reads no
    input. -/
def runtimeCatalogueCommand : SvelteCore.Command where
  name := "runtime-catalogue"
  summary := "the runtime errors and warnings of Annex C, each with the model and theorem that raise it and what the theorem is worth (Annex D.5); no input"
  run _ := return Json.arr (catalogue.toArray.map fun e => Json.mkObj
    [("code", e.code), ("kind", if e.kind == .error then "error" else "warning"), ("mode", e.mode),
     ("definedBy", Json.arr (e.definedBy.toArray.map Json.str)), ("tie", e.tie.toJson)])

end SvelteStatic.RowsRuntime
