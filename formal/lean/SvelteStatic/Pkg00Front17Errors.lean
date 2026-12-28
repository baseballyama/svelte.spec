/-
  Annex D.5 (SvelteStatic), work package 00-front-17, part 4: every runtime error that the document
  requires (conformance.runtime.error, conformance.runtime.error-code).

  `Raises` is the union of parts 1 to 3: an operation, in the model of the clause that owns it, in a
  state in which a requirement asks for a runtime error. `clauses` lists the requirements with the code
  that each names, and `mentions` those that name a code to say that it is not reported; the generator
  of the package compares the two lists with the text of the document, so that a new requirement cannot
  be forgotten. `error` and `error_code` are the two requirements. The last step is that of
  `Pkg00Front09Host.lean`: the code becomes a thrown object, and is read from the object alone.
-/
import SvelteStatic.Pkg00Front17Lib

namespace SvelteStatic.Pkg00Front17

open SvelteStatic.Pkg00Front08 SvelteStatic.Pkg00Front09 SvelteStatic.RowsRuntime

/-- The requirements that ask for a runtime error, and its code. The one that asks for "that error",
    whatever its code is, is api.hydrate.svelte-error. -/
def clauses : List (String × String) :=
  [("store.sub.invalid-shape", "store_invalid_shape"),
   ("state.rune.outside-svelte", "rune_outside_svelte"),
   ("state.decl.logical-assignment", "state_unsafe_mutation"),
   ("state.unsafe-mutation.derived", "state_unsafe_mutation"),
   ("state.unsafe-mutation.proxy", "state_unsafe_mutation"),
   ("state.unsafe-mutation.template", "state_unsafe_mutation"),
   ("state.unsafe-mutation.eager", "state_unsafe_mutation"),
   ("state.unsafe-mutation.mode", "state_unsafe_mutation"),
   ("state.proxy.define-fixed", "state_descriptors_fixed"),
   ("state.proxy.prototype-fixed", "state_prototype_fixed"),
   ("derived.self-reference", "derived_references_self"),
   ("derived.unsafe-mutation", "state_unsafe_mutation"),
   ("effect.orphan", "effect_orphan"),
   ("effect.unowned-derived", "effect_in_unowned_derived"),
   ("effect.in-teardown", "effect_in_teardown"),
   ("effect.update-depth", "effect_update_depth_exceeded"),
   ("effect.pending.outside", "effect_pending_outside_reaction"),
   ("props.rest.readonly", "props_rest_readonly"),
   ("bindable.bind-undefined", "props_invalid_value"),
   ("inspect.unsafe-mutation", "state_unsafe_mutation"),
   ("inspect.orphan", "effect_orphan"),
   ("reactivity.set.unsafe-mutation.derived", "state_unsafe_mutation"),
   ("reactivity.set.unsafe-mutation.block", "state_unsafe_mutation"),
   ("reactivity.set.unsafe-mutation.eager", "state_unsafe_mutation"),
   ("reactivity.set.effects-may-write", "state_unsafe_mutation"),
   ("reactivity.derived.self-reference", "derived_references_self"),
   ("batch.depth-exceeded", "effect_update_depth_exceeded"),
   ("batch.depth-exceeded-boundary", "effect_update_depth_exceeded"),
   ("reactivity.inv.termination", "effect_update_depth_exceeded"),
   ("async.derived.orphan", "async_derived_orphan"),
   ("async.script.set-context", "set_context_after_init"),
   ("async.script.function-context-lost", "effect_orphan"),
   ("async.abort.outside-reaction", "get_abort_signal_outside_reaction"),
   ("async.abort.after-await", "get_abort_signal_after_await"),
   ("async.fork.commit-discarded", "fork_discarded"),
   ("async.fork.timing", "fork_timing"),
   ("async.fork.server", "lifecycle_function_unavailable"),
   ("async.ssr.sync-invalid", "await_invalid"),
   ("each.key.duplicate", "each_key_duplicate"),
   ("each.key.volatile", "each_key_volatile"),
   ("snippet.value.direct-call", "invalid_snippet_arguments"),
   ("snippet.value.stringify", "snippet_without_render_tag"),
   ("snippet.props.invalid-default", "invalid_default_snippet"),
   ("render.nullish", "invalid_snippet"),
   ("bind.value.checkbox", "bind_invalid_checkbox_value"),
   ("context.outside", "lifecycle_outside_component"),
   ("context.set.after-init", "set_context_after_init"),
   ("context.create.missing", "missing_context"),
   ("lifecycle.outside", "lifecycle_outside_component"),
   ("lifecycle.legacy-only", "lifecycle_legacy_only"),
   ("component.mount.server", "lifecycle_function_unavailable"),
   ("svelte-element.invalid-this-value", "svelte_element_invalid_this_value"),
   ("svelte-element.server.invalid-tag", "dynamic_element_invalid_tag"),
   ("svelte-boundary.reset-onerror", "svelte_boundary_reset_onerror"),
   ("svelte-boundary.server.transform-promise", "await_invalid"),
   ("api.misuse.new", "component_api_invalid_new"),
   ("api.misuse.legacy-methods", "component_api_changed"),
   ("api.render.id-prefix-invalid", "invalid_id_prefix"),
   ("api.render.csp-invalid", "invalid_csp"),
   ("api.render.html-deprecated", "html_deprecated"),
   ("api.hydrate.no-output-no-recover", "hydration_failed"),
   ("api.hydrate.mismatch-no-recover", "hydration_failed"),
   ("api.hydrate.user-exception-no-recover", "hydration_failed"),
   ("api.hydratable.server.clobbering", "hydratable_clobbering"),
   ("api.hydratable.server.context", "server_context_required"),
   ("api.hydratable.server.rejected", "hydratable_serialization_failed"),
   ("api.hydratable.server.unserializable-promise", "hydratable_serialization_failed"),
   ("api.hydratable.client.missing-dev", "hydratable_missing_but_required"),
   ("lib.reactivity.map.getorinsertcomputed", "state_unsafe_mutation"),
   ("lib.reactivity.subscriber.update-unsafe", "state_unsafe_mutation"),
   ("lib.reactivity.unsafe-mutation", "state_unsafe_mutation"),
   ("lib.motion.unsafe-mutation", "state_unsafe_mutation"),
   ("lib.motion.unsafe-mutation.accessors", "state_unsafe_mutation"),
   ("renderer.cross.error", "renderer_cannot_cross"),
   ("renderer.snippet.mismatch", "snippet_renderer_mismatch"),
   ("renderer.snippet.raw", "invalid_snippet_in_custom_renderer"),
   ("renderer.server.module-stub", "custom_renderer_unavailable_on_server"),
   ("legacy.dispatcher.outside", "lifecycle_outside_component"),
   ("legacy.let.children-invalid", "invalid_default_snippet"),
   ("legacy.api.render.options", "invalid_csp"),
   ("legacy.api.create-bubbler", "lifecycle_outside_component"),
   ("diag.experimental_async_required.fork", "experimental_async_required"),
   ("diag.experimental_async_required.hydratable", "experimental_async_required")]

/-- The requirements that name the code of a runtime error only to say that an operation does not throw
    it, or what a flush that ended with it leaves. -/
def mentions : List (String × String) :=
  [("state.field.logical-assignment", "state_unsafe_mutation"),
   ("state.unsafe-mutation.effect-ok", "state_unsafe_mutation"),
   ("state.unsafe-mutation.untrack", "state_unsafe_mutation"),
   ("svelte-boundary.reset-after-onerror-throws", "svelte_boundary_reset_onerror"),
   ("lib.store.untracked-subscribe", "state_unsafe_mutation"),
   ("lib.reactivity.owned.derived", "state_unsafe_mutation"),
   ("legacy.reactive.writes", "state_unsafe_mutation"),
   ("reactivity.owned.proxy", "state_unsafe_mutation"),
   ("reactivity.set.unsafe-mutation.untracked", "state_unsafe_mutation"),
   ("reactivity.abort.listener-writes", "state_unsafe_mutation"),
   ("effect.root.in-derived", "effect_in_unowned_derived"),
   ("reactivity.error.effect-no-boundary-ends-flush", "effect_update_depth_exceeded")]

/-- The cases of a step of an algorithm that throws a runtime error which no requirement states: the clause of the algorithm
    and the code. -/
def stepClauses : List (String × String) :=
  [("sec-stateproxydefineownproperty", "state_descriptors_fixed"),
   ("sec-evaluateinspect", "effect_in_unowned_derived"),
   ("sec-evaluateinspect", "effect_in_teardown"),
   ("sec-checkmutation", "state_unsafe_mutation"),
   ("sec-teardownvalue", "derived_references_self")]

/-- The algorithms of the document that throw a runtime error: the clause, the code, and an element of `clauses` or
    `stepClauses` with that error. The generator of the package compares the clauses and the codes with the algorithms in the
    text of the document. -/
def algorithmSteps : List (String × String × String) :=
  [("sec-storeget", "store_invalid_shape", "store.sub.invalid-shape"),
   ("sec-stateproxydefineownproperty", "state_descriptors_fixed", "sec-stateproxydefineownproperty"),
   ("sec-stateproxysetprototypeof", "state_prototype_fixed", "state.proxy.prototype-fixed"),
   ("sec-validateeffectcreation", "effect_orphan", "effect.orphan"),
   ("sec-validateeffectcreation", "effect_in_unowned_derived", "effect.unowned-derived"),
   ("sec-validateeffectcreation", "effect_in_teardown", "effect.in-teardown"),
   ("sec-evaluateeffectpending", "effect_pending_outside_reaction", "effect.pending.outside"),
   ("sec-createrestprops", "props_rest_readonly", "props.rest.readonly"),
   ("sec-initializeprop", "props_invalid_value", "bindable.bind-undefined"),
   ("sec-evaluateinspect", "effect_orphan", "inspect.orphan"),
   ("sec-evaluateinspect", "effect_in_unowned_derived", "sec-evaluateinspect"),
   ("sec-evaluateinspect", "effect_in_teardown", "sec-evaluateinspect"),
   ("sec-checkmutation", "state_unsafe_mutation", "sec-checkmutation"),
   ("sec-executederived", "derived_references_self", "reactivity.derived.self-reference"),
   ("sec-teardownvalue", "derived_references_self", "sec-teardownvalue"),
   ("sec-processbatch", "effect_update_depth_exceeded", "batch.depth-exceeded"),
   ("sec-getabortsignal", "get_abort_signal_outside_reaction", "async.abort.outside-reaction"),
   ("sec-getabortsignal", "get_abort_signal_after_await", "async.abort.after-await"),
   ("sec-fork", "experimental_async_required", "diag.experimental_async_required.fork"),
   ("sec-fork", "fork_timing", "async.fork.timing"),
   ("sec-createeachblock", "each_key_volatile", "each.key.volatile"),
   ("sec-createeachblock", "each_key_duplicate", "each.key.duplicate"),
   ("sec-bindvalue", "bind_invalid_checkbox_value", "bind.value.checkbox"),
   ("sec-getcontextmap", "lifecycle_outside_component", "context.outside"),
   ("sec-setcontext", "set_context_after_init", "context.set.after-init"),
   ("sec-createcontext", "missing_context", "context.create.missing"),
   ("sec-onmount", "lifecycle_outside_component", "lifecycle.outside"),
   ("sec-ondestroy", "lifecycle_outside_component", "lifecycle.outside"),
   ("sec-createsvelteelement", "svelte_element_invalid_this_value", "svelte-element.invalid-this-value"),
   ("sec-render", "invalid_csp", "api.render.csp-invalid"),
   ("sec-rendercomponent", "invalid_id_prefix", "api.render.id-prefix-invalid"),
   ("sec-rendercomponent", "await_invalid", "async.ssr.sync-invalid"),
   ("sec-hydrate", "hydration_failed", "api.hydrate.mismatch-no-recover"),
   ("sec-hydratable-server", "server_context_required", "api.hydratable.server.context"),
   ("sec-serializehydratables", "hydratable_serialization_failed", "api.hydratable.server.rejected"),
   ("sec-serializehydratables", "hydratable_clobbering", "api.hydratable.server.clobbering"),
   ("sec-hydratable-client", "hydratable_missing_but_required", "api.hydratable.client.missing-dev"),
   ("sec-crossrenderers", "renderer_cannot_cross", "renderer.cross.error"),
   ("sec-createeventdispatcher", "lifecycle_outside_component", "legacy.dispatcher.outside"),
   ("sec-legacy-lifecycle-registration", "lifecycle_outside_component", "lifecycle.outside"),
   ("sec-legacy-lifecycle-registration", "lifecycle_legacy_only", "lifecycle.legacy-only")]

/-- Every runtime error that the document requires (parts 1 to 3). -/
inductive Raises (q c : String) (w : Way) (r : Option String) : Prop
  | state (h : RaisesA q c w r)
  | view (h : RaisesB q c w r)
  | lib (h : RaisesC q c w r)

/-- What the runtime reports: the error whose code the model computed. -/
def reportOf (r : Option String) : List Report := (r.map Report.error).toList

/-- **conformance.runtime.error**: where the document requires a runtime error, the operation throws, or
    reports, an error. -/
theorem error {q c : String} {w : Way} {r : Option String} (h : Raises q c w r) : ∃ x, r = some x := by
  cases h with
  | state h => exact ⟨c, h.code⟩
  | view h => exact ⟨c, h.code⟩
  | lib h => exact ⟨c, h.code⟩

/-- **conformance.runtime.error-code**, the report: the error that the model computed has the code that the
    requirement names. -/
theorem error_code {q c : String} {w : Way} {r : Option String} (h : Raises q c w r) : reportOf r = [.error c] := by
  have : r = some c := by
    cases h with
    | state h => exact h.code
    | view h => exact h.code
    | lib h => exact h.code
  rw [this]; rfl

/-- The code of every requirement of `clauses` is a runtime error of Annex C. -/
theorem clauses_defined : ∀ p ∈ clauses, isError p.2 = true := by decide +kernel

/-- Every step of an algorithm that throws a runtime error is a case of `clauses` or of `stepClauses`. -/
theorem steps_clauses : ∀ s ∈ algorithmSteps, (s.2.2, s.2.1) ∈ clauses ++ stepClauses := by decide +kernel

theorem stepClauses_defined : ∀ p ∈ stepClauses, isError p.2 = true := by decide +kernel

/-- No requirement is in both lists, and none twice. -/
theorem clauses_nodup : ((clauses ++ mentions).map (·.1)).Nodup := by decide +kernel

/-- Whether Annex C defines a code that no program observes, or for which the clause gives no
    condition: a reserved code, a failure of the implementation, and a failure of the host. -/
def unobservable : Tie → Bool
  | .reserved | .implementationFailure | .host => true
  | _ => false

/-- The catalogue of Annex C and the requirements agree: each requirement that defines an observable
    runtime error of the catalogue is in `clauses` with that code. -/
theorem catalogue_clauses : ∀ e ∈ catalogue, e.kind = .error → unobservable e.tie = false →
    e.definedBy ≠ [] ∧ ∀ q ∈ e.definedBy, (q, e.code) ∈ clauses := by decide +kernel

/-- **conformance.runtime.error-code**, the object: every such error is an object from which the program reads the specified
    code: whichever runtime throws it, in both modes, and with any message. The code is one of Annex C; for the elements of
    `clauses` and `stepClauses` it is (`clauses_defined`, `stepClauses_defined`), and for api.hydrate.svelte-error it is the
    code of the error that the hydration threw. -/
theorem thrown_code {q c : String} {w : Way} {r : Option String} (h : Raises q c w r) (hq : isError c = true)
    (side : Side) (dev : Bool) (msg : String → String) :
    ((reportOf r).map (·.perform side dev msg)).map (·.read) = [some (.error c)] := by
  rw [error_code h, List.map_singleton, List.map_singleton, read_perform side dev msg (show Allowed dev (.error c) from hq)]

/-- **A run**: any sequence of such operations. The program observes one error for each, in order, with the
    specified codes. -/
theorem run_codes (side : Side) (dev : Bool) (msg : String → String) :
    ∀ (l : List (String × String × Way × Option String)),
      (∀ x ∈ l, Raises x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ isError x.2.1 = true) →
      ((l.flatMap fun x => reportOf x.2.2.2).map (·.perform side dev msg)).map (·.read) = l.map fun x => some (.error x.2.1)
  | [], _ => rfl
  | x :: l, h => by
    have h1 := thrown_code (h x (by simp)).1 (h x (by simp)).2 side dev msg
    have h2 := run_codes side dev msg l fun y hy => h y (by simp [hy])
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h1, h2, List.cons_append, List.nil_append]

end SvelteStatic.Pkg00Front17
