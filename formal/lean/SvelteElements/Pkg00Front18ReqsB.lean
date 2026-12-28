/-
  Annex D.12 (SvelteElements), work package 00-front-18: the requirements that specify the behavior of the
  exports of `svelte` on the server, `svelte/server`, `svelte/legacy` and `svelte/renderer`
  (conformance.runtime.exports). Each definition is a requirement of a clause: its id, the
  conjunction of the theorems that prove it on the model of the function, and the proof. The statement is that
  of the theorems, so it changes and must be proved again when a model changes. `behaviour` in
  Pkg00Front18.lean gives them to the bindings of the runtimes.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-pkg-00-front-18).
-/
import SvelteElements.Pkg00Front18Req
import SvelteAsync.FullSSR
import SvelteAsync.Pkg08Async08Sim
import SvelteAsync.Pkg08Async08Thm
import SvelteElements.Pkg22CustomRenderers01ClientProofs
import SvelteElements.Pkg22CustomRenderers01ServerProofs
import SvelteElements.Pkg22CustomRenderers08Object
import SvelteElements.Pkg22CustomRenderers08Usable
import SvelteElements.R1920BOptsAction
import SvelteElements.R1920BOptsActionLive
import SvelteLegacy.ELIntServer
import SvelteLegacy.LegacyFullApi
import SvelteLegacy.Pkg91AnnexBLegacy10Forward
import SvelteLegacy.Pkg91AnnexBLegacy10Maps
import SvelteLegacy.Pkg91AnnexBLegacy10Reqs
import SvelteLegacy.Pkg91AnnexBLegacy13Reqs
import SvelteLegacy.Pkg91AnnexBLegacy14Api
import SvelteLegacy.Pkg91AnnexBLegacy14Reads
import SvelteLegacy.Pkg91AnnexBLegacy14Reqs
import SvelteLegacy.Pkg91AnnexBLegacy14Run
import SvelteLegacy.R1920BRun
import SvelteReactivity.StateIntEager
import SvelteRender.Pkg15Components06Context
import SvelteRender.Pkg15Components06Laws
import SvelteRender.Pkg15Components07Places
import SvelteRender.Pkg15Components07Reqs
import SvelteSSR.FullApi
import SvelteSSR.FullAsync
import SvelteSSR.FullHydratable
import SvelteSSR.HydSer
import SvelteSSR.HydSerProps
import SvelteSSR.HydTable
import SvelteSSR.Pkg00Front18Reqs
import SvelteSSR.Pkg07Reactivity10Inv
import SvelteSSR.Pkg07Reactivity10Reqs
import SvelteSSR.Pkg08Async09Calls
import SvelteSSR.Pkg08Async09Ends
import SvelteSSR.Pkg08Async09Sync
import SvelteSSR.Pkg08Async09World
import SvelteSSR.Pkg10TemplateTags10Hydrate
import SvelteSSR.Pkg15Components11Server
import SvelteSSR.Pkg16SpecialElements14Sem
import SvelteSSR.Pkg16SpecialElements14Server
import SvelteSSR.Pkg18SsrHydration01Digest
import SvelteSSR.Pkg18SsrHydration01Perform
import SvelteSSR.Pkg18SsrHydration01Prefix
import SvelteSSR.Pkg18SsrHydration01Proofs
import SvelteSSR.Pkg18SsrHydration01Result
import SvelteSSR.Pkg18SsrHydration02Fresh
import SvelteSSR.Pkg18SsrHydration02Results
import SvelteSSR.Pkg18SsrHydration03Moments
import SvelteSSR.Pkg18SsrHydration03Proofs
import SvelteSSR.Pkg18SsrHydration03Values
import SvelteSSR.Pkg91AnnexBLegacy15Render
import SvelteSSR.Pkg91AnnexBLegacy15Reqs
import SvelteSSR.Rows1822HydRun
import SvelteSSR.Rows1822RefClose
import SvelteSSR.Rows1822SpecInt
import SvelteSSR.ServerProofs
import SvelteSSR.SsrIntHead
import SvelteSSR.SsrIntRoot

namespace SvelteElements.Pkg00Front18.Reqs

/-- **api.render.props** (sec-render-options): The root instance MUST receive the `props` option as its props
    object. -/
def api_render_props : Req := .of "api.render.props"
    (And.intro @SvelteSSR.Pkg18SsrHydration01.render_props
    (And.intro @SvelteSSR.Pkg18SsrHydration01.rootScope_receives
    (And.intro @SvelteSSR.Pkg18SsrHydration01.rootScope_total
    (And.intro @SvelteSSR.Pkg18SsrHydration01.read_output
    (And.intro @SvelteSSR.Pkg18SsrHydration01.await_output
    (And.intro @SvelteSSR.Pkg18SsrHydration01.read_complete
    @SvelteSSR.Pkg18SsrHydration01.await_complete))))))

/-- **api.render.props-default** (sec-render-options): When the `props` option is not given, the root instance
    MUST receive an empty props object, so that every prop takes its fallback value. -/
def api_render_props_default : Req := .of "api.render.props-default"
    @SvelteSSR.Pkg18SsrHydration01.render_props_default

/-- **api.render.context** (sec-render-options): The entries of the `context` option MUST be visible to
    `getContext`, `hasContext` and `getAllContexts` in the root instance and its descendants
    (sec-context-server). -/
def api_render_context : Req := .of "api.render.context"
    (And.intro @SvelteSSR.Pkg18SsrHydration02.context_visible
    (And.intro @SvelteSSR.Pkg18SsrHydration02.context_entry
    (And.intro @SvelteSSR.Pkg18SsrHydration02.content_ctx
    @SvelteSSR.Pkg18SsrHydration02.ctx_results)))

/-- **api.render.context-copy** (sec-render-options): The `Map` given as the `context` option MUST NOT be modified
    by the render: `setContext` in the root instance adds an entry that is visible to its descendants but not
    to the given `Map`. -/
def api_render_context_copy : Req := .of "api.render.context-copy"
    (And.intro @SvelteSSR.Pkg18SsrHydration02.context_option_unchanged
    (And.intro @SvelteSSR.Pkg18SsrHydration02.context_added
    @SvelteSSR.Pkg18SsrHydration02.context_visible))

/-- **api.render.id-prefix** (sec-render-options): When the `idPrefix` option is a non-empty string, every value
    produced by `$props.id()` during the render MUST start with it, and distinct instances MUST still receive
    distinct values (props.id.server-unique). -/
def api_render_id_prefix : Req := .of "api.render.id-prefix"
    (And.intro @SvelteReactivity.StateExt.id_prefix
    @SvelteReactivity.StateExt.idreach_inv)

/-- **api.render.id-prefix-invalid** (sec-render-options): When the `idPrefix` option is a string that contains
    `--`, rendering MUST fail with a runtime error with code `invalid_id_prefix`: it is thrown by the call to
    `render` or by the synchronous read of the result, and when the result ... -/
def api_render_id_prefix_invalid : Req := .of "api.render.id-prefix-invalid"
    (And.intro @SvelteSSR.Pkg18SsrHydration01.render_id_prefix_invalid
    @SvelteSSR.Pkg18SsrHydration01.hasDashDash_iff)

/-- **api.render.csp-invalid** (sec-render-options): `render` MUST throw a runtime error with code `invalid_csp`
    when the `csp` option has both a truthy `hash` and a truthy `nonce`. The error is thrown by the call to
    `render` itself. -/
def api_render_csp_invalid : Req := .of "api.render.csp-invalid"
    @SvelteSSR.Pkg18SsrHydration01.render_csp_invalid

/-- **api.render.result** (sec-render-result): Reading the `head` and `body` properties of a render result MUST
    produce strings: the server output of the root instance (sec-ssr-output). Reading them several times MUST
    produce the same strings. -/
def api_render_result : Req := .of "api.render.result"
    (And.intro @SvelteSSR.Pkg18SsrHydration01.reads_one_result
    (And.intro @SvelteSSR.Pkg18SsrHydration01.reads_ok
    (And.intro @SvelteSSR.Pkg18SsrHydration01.read_output
    @SvelteSSR.Pkg18SsrHydration01.read_complete)))

/-- **api.render.html-alias** (sec-render-result): The `html` property of a render result read synchronously MUST
    be equal to its `body`. When the runtime is not in async mode (sec-async-enabling), the object produced by
    awaiting a render result also has an `html` property equal ... -/
def api_render_html_alias : Req := .of "api.render.html-alias"
    (And.intro @SvelteSSR.Pkg18SsrHydration01.html_alias
    @SvelteSSR.Pkg18SsrHydration01.reads_one_result)

/-- **api.render.thenable** (sec-render-result): A render result MUST be a thenable: awaiting it MUST produce an
    object whose `head` and `body` properties are the server output, and whose `hashes.script` property is a
    list. -/
def api_render_thenable : Req := .of "api.render.thenable"
    (And.intro @SvelteSSR.Pkg18SsrHydration01.then_settles
    (And.intro @SvelteSSR.Pkg18SsrHydration01.then_await
    (And.intro @SvelteSSR.Pkg18SsrHydration01.await_output
    @SvelteSSR.Pkg18SsrHydration01.await_complete)))

/-- **api.render.sync-mode-await** (sec-render-result): When a component starts no asynchronous work and reading
    its render result synchronously does not throw, awaiting the render result MUST produce the same `head`
    and `body` as reading them synchronously. (A synchronous read can ... -/
def api_render_sync_mode_await : Req := .of "api.render.sync-mode-await"
    (And.intro @SvelteSSR.Pkg18SsrHydration01.sync_mode_await
    (And.intro @SvelteSSR.Pkg18SsrHydration01.sync_mode_await_any
    (And.intro @SvelteSSR.Pkg18SsrHydration01.sync_mode_await_no_async
    @SvelteSSR.Pkg18SsrHydration01.not_suspends)))

/-- **api.render.html-deprecated** (sec-render-result): When the runtime is in async mode, reading the `html`
    property of the object produced by awaiting a render result MUST throw a runtime error with code
    `html_deprecated`. -/
def api_render_html_deprecated : Req := .of "api.render.html-deprecated"
    @SvelteSSR.Pkg18SsrHydration01.html_deprecated

/-- **api.render.hashes** (sec-render-result): The `hashes.script` property of a render result MUST be a list of
    strings: empty when the `csp` option does not have a truthy `hash`, or when no inline script is added to
    the `head` (sec-hydratable-csp). -/
def api_render_hashes : Req := .of "api.render.hashes"
    (And.intro @SvelteSSR.Api.render_hashes_empty
    @SvelteSSR.Hydratable.render_hydratable_none)

/-- **api.render.throw** (sec-render-result): When the rendering throws an exception that no error boundary
    handles, the exception MUST propagate to the caller: the synchronous read of `head`, `body` or `html`
    throws it, and the promise that awaits the render result (`await ... -/
def api_render_throw : Req := .of "api.render.throw"
    (And.intro @SvelteSSR.Pkg18SsrHydration02.content_throws
    (And.intro @SvelteSSR.Pkg18SsrHydration02.read_throws
    (And.intro @SvelteSSR.Pkg18SsrHydration02.await_rejects
    (And.intro @SvelteSSR.Pkg18SsrHydration02.content_ok
    @SvelteSSR.Pkg18SsrHydration02.flight_iff))))

/-- **api.render.independent** (sec-render-result): Each call to `render` MUST render new component instances:
    instance state created by one render is not visible to another render of the same component. -/
def api_render_independent : Req := .of "api.render.independent"
    (And.intro @SvelteSSR.Pkg18SsrHydration02.render_independent
    (And.intro @SvelteSSR.Pkg18SsrHydration02.second_render
    @SvelteSSR.Pkg18SsrHydration02.rComp_rel))

/-- **async.ssr.concurrent** (sec-async-server-runtime): During asynchronous server rendering, every async
    expression MUST be started when the rendering reaches it, without waiting for earlier async expressions to
    settle unless it depends on them (as on the client, ... -/
def async_ssr_concurrent : Req := .of "async.ssr.concurrent"
    @SvelteAsync.Full.full_ssr_concurrent

/-- **async.ssr.order** (sec-async-server-runtime): The output of each piece of content MUST be placed at its
    position in the document, regardless of the order in which the async work settles. -/
def async_ssr_order : Req := .of "async.ssr.order"
    (And.intro @SvelteAsync.Full.full_ssr_order
    (And.intro @SvelteAsync.Full.full_ssr_values
    @SvelteSSR.Async.asyncRender_resolved))

/-- **async.ssr.await-render** (sec-async-server-runtime): Awaiting `render()` MUST produce HTML in which every
    await expression outside boundaries with a `pending` snippet has been replaced by the rendering of its
    fulfilled value. -/
def async_ssr_await_render : Req := .of "async.ssr.await-render"
    (And.intro @SvelteAsync.Full.full_ssr_order
    (And.intro @SvelteAsync.Full.full_ssr_progress
    (And.intro @SvelteAsync.Full.full_ssr_values
    (And.intro @SvelteSSR.Async.awaited_eval
    @SvelteSSR.Async.asyncRender_resolved))))

/-- **async.ssr.script** (sec-async-server-runtime): During asynchronous server rendering, the instance script
    MUST be evaluated with its steps in order as on the client (sec-async-script): top-level awaits and async
    deriveds are awaited, context functions behave as specified by ... -/
def async_ssr_script : Req := .of "async.ssr.script"
    (And.intro @SvelteAsync.Pkg08Async08.server_as_client
    (And.intro @SvelteAsync.Pkg08Async08.script_not_refused
    (And.intro @SvelteAsync.Pkg08Async08.script_follows
    (And.intro @SvelteAsync.Pkg08Async08.resumes_after
    (And.intro @SvelteAsync.Pkg08Async08.called_value
    (And.intro @SvelteAsync.Pkg08Async08.get_context
    (And.intro @SvelteAsync.Pkg08Async08.set_context_throws
    (And.intro @SvelteAsync.Pkg08Async08.set_context_reported
    (And.intro @SvelteAsync.Pkg08Async08.text_value
    @SvelteAsync.Pkg08Async08.text_rendered)))))))))

/-- **async.ssr.pending** (sec-async-server-runtime): A `svelte:boundary` with a `pending` snippet MUST be
    rendered as its `pending` snippet, and the server MUST NOT wait for async work inside it. -/
def async_ssr_pending : Req := .of "async.ssr.pending"
    (And.intro @SvelteAsync.Full.full_ssr_concurrent
    (And.intro @SvelteAsync.Full.full_ssr_order
    @SvelteAsync.Full.full_ssr_progress))

/-- **async.ssr.sync-invalid** (sec-async-server-runtime): If the result of `render()` is read synchronously and
    the rendering reaches, outside the content of a boundary with a `pending` snippet (the `pending` snippet
    itself is not part of that content), an async expression in the ... -/
def async_ssr_sync_invalid : Req := .of "async.ssr.sync-invalid"
    (And.intro @SvelteSSR.Pkg08Async09.read_invalid
    @SvelteSSR.Pkg08Async09.invalid_iff)

/-- **async.ssr.sync-independent-step** (sec-async-server-runtime): A script step on which no template content
    depends MUST NOT make a synchronous read of the result of `render()` fail: the result contains the
    rendered template, and the step's suspension is not waited for. -/
def async_ssr_sync_independent_step : Req := .of "async.ssr.sync-independent-step"
    (And.intro @SvelteSSR.Pkg08Async09.read_independent
    (And.intro @SvelteSSR.Pkg08Async09.read_independent_ok
    (And.intro @SvelteSSR.Pkg08Async09.cut_sync
    (And.intro @SvelteSSR.Pkg08Async09.read_independent_reached
    @SvelteSSR.Pkg08Async09.cut_sync_reached))))

/-- **async.ssr.sync-pending** (sec-async-server-runtime): Reading the result of `render()` synchronously MUST
    succeed when all async work of the component is inside the content of boundaries with a `pending` snippet. -/
def async_ssr_sync_pending : Req := .of "async.ssr.sync-pending"
    (And.intro @SvelteSSR.Pkg08Async09.read_pending
    @SvelteSSR.Pkg08Async09.read_independent)

/-- **async.ssr.effect-pending** (sec-async-server-runtime): During server rendering `$effect.pending()` MUST
    evaluate to `0`. -/
def async_ssr_effect_pending : Req := .of "async.ssr.effect-pending"
    (And.intro @SvelteSSR.Pkg08Async09.effect_pending
    @SvelteSSR.Pkg08Async09.den_map)

/-- **async.ssr.error-failed** (sec-async-server-runtime): During asynchronous server rendering, when an async
    expression inside a `svelte:boundary` that has a `failed` snippet rejects and the `transformError` option
    of `render()` is given, the boundary MUST be rendered as its `failed` ... -/
def async_ssr_error_failed : Req := .of "async.ssr.error-failed"
    (And.intro @SvelteSSR.Pkg08Async09.await_failed
    (And.intro @SvelteSSR.Pkg08Async09.boundary_failed
    (And.intro @SvelteSSR.Pkg08Async09.await_waits
    (And.intro @SvelteSSR.Pkg08Async09.stops_iff
    (And.intro @SvelteSSR.Pkg08Async09.await_failed_some
    @SvelteSSR.Pkg08Async09.boundary_failed_some)))))

/-- **async.ssr.error-rejects** (sec-async-server-runtime): During asynchronous server rendering, a rejection that
    no boundary turns into a `failed` snippet (in particular, any rejection when `transformError` is not
    given) MUST reject the promise of `render()` with the rejection reason; ... -/
def async_ssr_error_rejects : Req := .of "async.ssr.error-rejects"
    (And.intro @SvelteSSR.Pkg08Async09.await_rejects
    (And.intro @SvelteSSR.Pkg08Async09.escapes_fails
    (And.intro @SvelteSSR.Pkg08Async09.ends_error
    (And.intro @SvelteSSR.Pkg08Async09.stops_iff
    @SvelteSSR.Pkg08Async09.await_waits))))

/-- **ssr.render.ondestroy-before-abort** (sec-rendercomponent): When the render succeeds, the `onDestroy`
    callbacks MUST run before the abort signal of the render (sec-async-abort-signal-server) is aborted: a
    signal obtained during the render is not yet aborted when they run. -/
def ssr_render_ondestroy_before_abort : Req := .of "ssr.render.ondestroy-before-abort"
    (And.intro @SvelteSSR.Pkg18SsrHydration02.render_callbacks
    (And.intro @SvelteSSR.Pkg18SsrHydration02.runCbs_spec
    (And.intro @SvelteSSR.Pkg18SsrHydration02.content_cbs
    (And.intro @SvelteSSR.Pkg18SsrHydration02.runCbs_runs
    @SvelteSSR.Pkg18SsrHydration02.render_runs_callbacks))))

/-- **ssr.render.ondestroy-throw** (sec-rendercomponent): When the content of the render has been produced without
    an exception and an `onDestroy` callback throws, every other callback MUST still run, and the render MUST
    fail with the first exception thrown by a callback: the ... -/
def ssr_render_ondestroy_throw : Req := .of "ssr.render.ondestroy-throw"
    (And.intro @SvelteSSR.Pkg18SsrHydration02.render_callbacks
    (And.intro @SvelteSSR.Pkg18SsrHydration02.result_callback_throws
    (And.intro @SvelteSSR.Pkg18SsrHydration02.runCbs_spec
    (And.intro @SvelteSSR.Pkg18SsrHydration02.content_cbs
    (And.intro @SvelteSSR.Pkg18SsrHydration02.runCbs_runs
    @SvelteSSR.Pkg18SsrHydration02.render_runs_callbacks)))))

/-- **ssr.render.ondestroy-throw-failed** (sec-rendercomponent): When the render fails, every `onDestroy` callback
    registered before the failure MUST still run, and the render MUST fail with its own exception, not with an
    exception thrown by a callback. -/
def ssr_render_ondestroy_throw_failed : Req := .of "ssr.render.ondestroy-throw-failed"
    (And.intro @SvelteSSR.Pkg18SsrHydration02.render_failed_callbacks
    (And.intro @SvelteSSR.Pkg18SsrHydration02.content_cbs
    (And.intro @SvelteSSR.Pkg18SsrHydration02.read_throws
    (And.intro @SvelteSSR.Pkg18SsrHydration02.await_rejects
    (And.intro @SvelteSSR.Pkg18SsrHydration02.runCbs_runs
    @SvelteSSR.Pkg18SsrHydration02.render_runs_callbacks)))))

/-- **svelte-boundary.server.content** (sec-svelte-boundary-server): Server rendering of a boundary without a
    `pending` property MUST output the HTML of its content. -/
def svelte_boundary_server_content : Req := .of "svelte-boundary.server.content"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.content_output
    (And.intro @SvelteSSR.Pkg16SpecialElements14.content_in_place
    @SvelteSSR.Pkg16SpecialElements14.render_sem))

/-- **svelte-boundary.server.no-failed** (sec-svelte-boundary-server): If an exception is thrown while the content
    of a boundary whose `failed` property is falsy is server-rendered, the exception MUST propagate to the
    nearest enclosing boundary with a truthy `failed` property, or out of `render` if ... -/
def svelte_boundary_server_no_failed : Req := .of "svelte-boundary.server.no-failed"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.no_failed
    (And.intro @SvelteSSR.Pkg16SpecialElements14.no_failed_render
    (And.intro @SvelteSSR.Pkg16SpecialElements14.In.throws
    @SvelteSSR.Pkg16SpecialElements14.nested)))

/-- **svelte-boundary.server.nested** (sec-svelte-boundary-server): If `render` is called with a `transformError`
    function and an exception is thrown in the content of an inner boundary without a `failed` property that
    is inside an outer boundary with a `failed` snippet, the outer boundary's ... -/
def svelte_boundary_server_nested : Req := .of "svelte-boundary.server.nested"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.nested
    (And.intro @SvelteSSR.Pkg16SpecialElements14.boundary_caught
    @SvelteSSR.Pkg16SpecialElements14.In.throws))

/-- **svelte-boundary.server.default-rethrow** (sec-svelte-boundary-server): If `render` is called without a
    `transformError` option, an exception thrown in the content of a boundary with a `failed` snippet MUST
    propagate out of `render`. -/
def svelte_boundary_server_default_rethrow : Req := .of "svelte-boundary.server.default-rethrow"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.default_rethrow
    @SvelteSSR.Pkg16SpecialElements14.passes_default)

/-- **svelte-boundary.server.failed** (sec-svelte-boundary-server): If `render` is called with a `transformError`
    function and an exception is thrown in the content of a boundary with a `failed` snippet or a truthy
    `failed` attribute, the output of the content MUST be discarded and the `failed` ... -/
def svelte_boundary_server_failed : Req := .of "svelte-boundary.server.failed"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.failed_shown
    (And.intro @SvelteSSR.Pkg16SpecialElements14.source_attr
    (And.intro @SvelteSSR.Pkg16SpecialElements14.content_discarded
    @SvelteSSR.Pkg16SpecialElements14.onerror_unused)))

/-- **svelte-boundary.server.failed-head** (sec-svelte-boundary-server): When the `failed` snippet replaces the
    content of a boundary on the server, no head content produced by the content (including `title` elements
    and the `svelte:head` content of components rendered in it) MUST be part of the head ... -/
def svelte_boundary_server_failed_head : Req := .of "svelte-boundary.server.failed-head"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.failed_head
    @SvelteSSR.Pkg16SpecialElements14.content_discarded)

/-- **svelte-boundary.server.failed-throws** (sec-svelte-boundary-server): An exception thrown while a boundary
    renders its `failed` snippet on the server MUST be handled by the next enclosing boundary with a truthy
    `failed` property (or propagate out of `render` if there is none), not by the boundary ... -/
def svelte_boundary_server_failed_throws : Req := .of "svelte-boundary.server.failed-throws"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.failed_throws
    (And.intro @SvelteSSR.Pkg16SpecialElements14.failed_throws_outer
    @SvelteSSR.Pkg16SpecialElements14.failed_throws_render))

/-- **svelte-boundary.server.transform-throws** (sec-svelte-boundary-server): An exception thrown by
    `transformError` during server rendering, and the rejection reason of a thenable returned by it that
    asynchronous rendering waits for, MUST be handled by the next enclosing boundary with a truthy `failed`
    ... -/
def svelte_boundary_server_transform_throws : Req := .of "svelte-boundary.server.transform-throws"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.transform_throws
    (And.intro @SvelteSSR.Pkg16SpecialElements14.transform_throws_silent
    (And.intro @SvelteSSR.Pkg16SpecialElements14.transform_throws_outer
    @SvelteSSR.Pkg16SpecialElements14.transform_throws_render)))

/-- **svelte-boundary.server.transform-promise** (sec-svelte-boundary-server): If `transformError` returns a
    Promise during server rendering, asynchronous rendering MUST wait for it and pass its fulfillment value to
    the `failed` snippet; synchronous rendering MUST throw a runtime error with code ... -/
def svelte_boundary_server_transform_promise : Req := .of "svelte-boundary.server.transform-promise"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.transform_promise
    (And.intro @SvelteSSR.Pkg16SpecialElements14.boundary_caught
    @SvelteSSR.Pkg16SpecialElements14.transform_throws))

/-- **svelte-boundary.server.pending** (sec-svelte-boundary-server): Server rendering of a boundary that has a
    `pending` snippet MUST output the `pending` snippet instead of the content, also outside async mode; the
    content is not evaluated (async.ssr.pending). -/
def svelte_boundary_server_pending : Req := .of "svelte-boundary.server.pending"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.pending_output
    @SvelteSSR.Pkg16SpecialElements14.pending_content)

/-- **svelte-boundary.server.pending-nullish** (sec-svelte-boundary-server): A `pending` attribute whose value is
    undefined or null gives the boundary no `pending` property: server rendering MUST output the content. -/
def svelte_boundary_server_pending_nullish : Req := .of "svelte-boundary.server.pending-nullish"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.pending_nullish
    @SvelteSSR.Pkg16SpecialElements14.content_output)

/-- **svelte-boundary.server.failed-serialization** (sec-svelte-boundary-hydration): The serialization of the
    value returned by `transformError` MUST NOT change how the rest of the server output is parsed: a value
    that contains comment delimiters (such as `-->`, `--!>` or `<!--`) or markup MUST NOT end a comment ... -/
def svelte_boundary_server_failed_serialization : Req := .of "svelte-boundary.server.failed-serialization"
    (And.intro @SvelteSSR.SpecInt.ssr_parse_hydrate_failed
    (And.intro @SvelteSSR.SpecInt.failedMarker_clean
    @SvelteSSR.SpecIntRef.ref_parse_hydrate_failed_close))

/-- **svelte-head.server** (sec-svelte-head-server): Server rendering MUST output the HTML of the content of
    `svelte:head` in the `head` property of the result of `render` (sec-ssr), and nothing in the body at the
    position of the element. -/
def svelte_head_server : Req := .of "svelte-head.server"
    (And.intro @SvelteSSR.ssr_render
    (And.intro @SvelteSSR.sList_heads
    @SvelteSSR.sList_others))

/-- **renderer.server.renders-nothing** (sec-custom-renderer-server-rendering): When a custom renderer component
    is rendered by `render` (sec-api-render), it MUST contribute nothing to the body or the head (other than
    the markers that the parent emits for any component, which are comments). The DOM content ... -/
def renderer_server_renders_nothing : Req := .of "renderer.server.renders-nothing"
    (And.intro @SvelteElements.Pkg22CustomRenderers01.Srv.customNames_iff
    (And.intro @SvelteElements.Pkg22CustomRenderers01.Srv.custom_node
    (And.intro @SvelteElements.Pkg22CustomRenderers01.Srv.render_prune
    (And.intro @SvelteElements.Pkg22CustomRenderers01.Srv.render_prune_ssr
    @SvelteElements.Pkg22CustomRenderers01.Srv.compile_irrelevant))))

/-- **renderer.server.no-script** (sec-custom-renderer-server-rendering): The instance script of a custom renderer
    component MUST NOT run during server rendering, and none of its descendants are rendered. -/
def renderer_server_no_script : Req := .of "renderer.server.no-script"
    (And.intro @SvelteElements.Pkg22CustomRenderers01.Srv.customNames_iff
    (And.intro @SvelteElements.Pkg22CustomRenderers01.Srv.events_not_custom
    (And.intro @SvelteElements.Pkg22CustomRenderers01.Srv.compile_irrelevant
    @SvelteElements.Pkg22CustomRenderers01.Srv.render_prune)))

/-- **legacy.api.as-class-component** (sec-asclasscomponent): `asClassComponent(component)` MUST return a
    constructor that, called with `new` and Svelte 4 constructor options, behaves as `createClassComponent`
    with those options and `component`. -/
def legacy_api_as_class_component : Req := .of "legacy.api.as-class-component"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.as_class_eq
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.new_options
    @SvelteLegacy.Pkg91AnnexBLegacy14.spread_lookup))

/-- **legacy.api.create-class-component** (sec-createclasscomponent): `createClassComponent({ component, target,
    props })` MUST mount the component synchronously and return an instance whose `$set` updates the props
    (applied at the next flush) and whose `$destroy` unmounts it. -/
def legacy_api_create_class_component : Req := .of "legacy.api.create-class-component"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.create_dom
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.create_effects_ran
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.createInst_isOk
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.place_ok
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.set_class
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.destroy_spec
    @SvelteLegacy.Pkg91AnnexBLegacy14.destroy_created))))))

/-- **legacy.api.create-class-component-sync** (sec-createclasscomponent): `createClassComponent` with the option
    `sync: false` MUST NOT flush before returning: the effects of the mounted component (for example its
    `onMount` callbacks) run at the next flush. (The reference implementation fails this ... -/
def legacy_api_create_class_component_sync : Req := .of "legacy.api.create-class-component-sync"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.create_no_sync
    @SvelteLegacy.Pkg91AnnexBLegacy14.create_dom)

/-- **legacy.api.v4.set** (sec-createclasscomponent): `$set(props)` of an instance created by `new` or
    `createClassComponent` MUST assign the given props to the props object of the instance (step 5.b); the DOM
    reflects the changed ones after the next flush. A value that is equal ... -/
def legacy_api_v4_set : Req := .of "legacy.api.v4.set"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.set_class
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.set_given
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.set_same
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.reachable
    @SvelteLegacy.Pkg91AnnexBLegacy14.linked_step))))

/-- **legacy.api.v4.on** (sec-createclasscomponent): `$on(type, fn)` MUST add a listener for the component events
    of type `type` of the instance, called with the instance as this value, and MUST return a function that
    removes the listener. (The reference implementation throws when ... -/
def legacy_api_v4_on : Req := .of "legacy.api.v4.on"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.on_called
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.on_remover
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.off_not_called
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.root_dispatch
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.later_good
    @SvelteLegacy.Pkg91AnnexBLegacy10.dead_rule)))))

/-- **legacy.api.v4.destroy** (sec-createclasscomponent): `$destroy()` MUST unmount the instance and remove its
    DOM nodes. -/
def legacy_api_v4_destroy : Req := .of "legacy.api.v4.destroy"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.destroy_spec
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.place_spec
    @SvelteLegacy.Pkg91AnnexBLegacy14.destroy_created))

/-- **legacy.api.run** (sec-legacy-run): On the client, `run(fn)` MUST create an effect of kind `pre` that calls
    `fn` (as `$effect.pre`, sec-effects): `fn` runs before the DOM of the component is created or updated, and
    again whenever a signal it read changes. On the ... -/
def legacy_api_run : Req := .of "legacy.api.run"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_mount
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_again
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_not_again
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_current
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_server
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.Reads.reads_again
    @SvelteLegacy.Pkg91AnnexBLegacy14.Reads.reads_current))))))

/-- **legacy.api.run-recursive** (sec-legacy-run): When a run of the effect created by `run` writes a signal that
    marks the effect itself dirty again, the runtime MUST emit the runtime warning
    `legacy_recursive_reactive_block` and MUST NOT run the effect again because of that ... -/
def legacy_api_run_recursive : Req := .of "legacy.api.run-recursive"
    (And.intro @SvelteLegacy.LegacyFull.R1920B.runRun_warns_iff
    @SvelteLegacy.LegacyFull.R1920B.run_recursive_clean)

/-- **legacy.api.handlers** (sec-legacy-handlers): `handlers(...fns)` MUST return a function that, called with
    this value *t* and an event, calls each of `fns` that is not null or undefined, in order, with *t* and the
    event; if a function calls `stopImmediatePropagation()` on the ... -/
def legacy_api_handlers : Req := .of "legacy.api.handlers"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.handlers_spec
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.loop_spec
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.Fns.dir
    @SvelteLegacy.Pkg91AnnexBLegacy10.microtasks)))

/-- **legacy.api.create-bubbler** (sec-legacy-createbubbler): `createBubbler()` MUST throw a runtime error with
    code `lifecycle_outside_component` when there is no current component context; otherwise it returns a
    function `bubble(type)` that returns an event handler which, when called with ... -/
def legacy_api_create_bubbler : Req := .of "legacy.api.create-bubbler"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.create_spec
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.create_in_function
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.create_outside
    @SvelteLegacy.Pkg91AnnexBLegacy10.bubble_spec)))

/-- **legacy.api.modifiers** (sec-legacy-modifier-functions): Each of `preventDefault(fn)`, `stopPropagation(fn)`,
    `stopImmediatePropagation(fn)`, `self(fn)`, `trusted(fn)` and `once(fn)` MUST return a handler that
    behaves like `fn` wrapped by the step of OnDirectiveHandler for the modifier ... -/
def legacy_api_modifiers : Req := .of "legacy.api.modifiers"
    (And.intro @SvelteLegacy.LegacyFull.single_modifier
    @SvelteLegacy.LegacyFull.directive_as_chain)

/-- **legacy.api.passive** (sec-legacy-modifier-functions): `passive` and `nonpassive`, used as actions with the
    parameter `[type, getHandler]`, MUST add to the node a listener for `type` that calls the function
    returned by `getHandler()`, with the `passive` option true (for `passive`) or ... -/
def legacy_api_passive : Req := .of "legacy.api.passive"
    (And.intro @SvelteElements.CE.R1920BOpts.action_listener_present
    (And.intro @SvelteElements.CE.R1920BOpts.action_listener_called
    (And.intro @SvelteElements.CE.R1920BOpts.destroyed_not_called
    (And.intro @SvelteElements.CE.R1920BOpts.passive_action_cannot_cancel
    @SvelteElements.CE.R1920BOpts.nonpassive_action_cancels))))

/-- **renderer.module.create-renderer** (sec-svelte-renderer-module): `createRenderer(renderer)` MUST return its
    argument, unchanged. It exists to give the renderer object a type. -/
def renderer_module_create_renderer : Req := .of "renderer.module.create-renderer"
    (And.intro @SvelteElements.Pkg22CustomRenderers01.createRenderer_client
    @SvelteElements.Pkg22CustomRenderers01.exportValue_created)

/-- **renderer.interface.operations** (sec-renderer-objects): The implementation MUST NOT read any property of a
    renderer object other than the methods listed above. A renderer that has neither `embed` nor `host` MUST
    be usable for content that does not cross renderers. -/
def renderer_interface_operations : Req := .of "renderer.interface.operations"
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Object.reads_listed
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Object.unlisted_irrelevant
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Object.object_run
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Object.content_no_connect
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Object.boundary_no_connect
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Object.usable_shows
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Object.usable
    @SvelteElements.Pkg22CustomRenderers08.Object.domT_eq)))))))

/-- **component.mount.server** (sec-mount): During server rendering, `mount`, `hydrate` and `unmount` imported
    from `svelte` MUST throw a runtime error with code `lifecycle_function_unavailable` when called. -/
def component_mount_server : Req := .of "component.mount.server"
    (And.intro @SvelteSSR.Pkg15Components11.server_api
    (And.intro @SvelteSSR.Pkg15Components11.server_error
    (And.intro @SvelteSSR.Pkg15Components11.render_fails
    @SvelteSSR.Pkg15Components11.server_api_never_returns)))

/-- **reactivity.server.flushsync** (sec-reactivity-server): `flushSync()` without an argument MUST do nothing and
    return undefined. -/
def reactivity_server_flushsync : Req := .of "reactivity.server.flushsync"
    (And.intro @SvelteSSR.Pkg07Reactivity10.flushSync_nothing
    (And.intro @SvelteSSR.Pkg07Reactivity10.flushSync_undefined
    (And.intro @SvelteSSR.Pkg07Reactivity10.run_plain
    @SvelteSSR.Pkg07Reactivity10.call_recorded)))

/-- **reactivity.server.tick** (sec-reactivity-server): `tick()` MUST return a promise that resolves to undefined. -/
def reactivity_server_tick : Req := .of "reactivity.server.tick"
    (And.intro @SvelteSSR.Pkg07Reactivity10.tick_settled_promise
    (And.intro @SvelteSSR.Pkg07Reactivity10.tick_settled_then
    @SvelteSSR.Pkg07Reactivity10.call_recorded))

/-- **reactivity.server.settled** (sec-reactivity-server): `settled()` MUST return a promise that resolves to
    undefined. -/
def reactivity_server_settled : Req := .of "reactivity.server.settled"
    (And.intro @SvelteSSR.Pkg07Reactivity10.tick_settled_promise
    (And.intro @SvelteSSR.Pkg07Reactivity10.tick_settled_then
    @SvelteSSR.Pkg07Reactivity10.call_recorded))

/-- **reactivity.server.untrack** (sec-reactivity-server): `untrack(fn)` MUST call fn and return its result. -/
def reactivity_server_untrack : Req := .of "reactivity.server.untrack"
    (And.intro @SvelteSSR.Pkg07Reactivity10.untrack_calls
    @SvelteSSR.Pkg07Reactivity10.run_plain)

/-- **lifecycle.onmount.server** (sec-lifecycle-requirements): During server rendering, `onMount` MUST do nothing:
    its callback is never called. -/
def lifecycle_onmount_server : Req := .of "lifecycle.onmount.server"
    (And.intro @SvelteSSR.Pkg15Components11.onMount_never_called
    (And.intro @SvelteSSR.Pkg15Components11.onMount_does_nothing
    @SvelteSSR.Pkg15Components11.render_strip))

/-- **lifecycle.ondestroy.server** (sec-lifecycle-requirements): During server rendering, `onDestroy` callbacks
    MUST run after the whole component tree has been rendered: the callbacks of descendants before those of
    their ancestors, siblings in document order, and within an instance in ... -/
def lifecycle_ondestroy_server : Req := .of "lifecycle.ondestroy.server"
    (And.intro @SvelteLegacy.LegacyFull.ELIntServer.visit_post
    (And.intro @SvelteLegacy.LegacyFull.ELIntServer.server_order
    @SvelteLegacy.LegacyFull.ELIntServer.server_render))

/-- **context.get** (sec-context-requirements, during server rendering): `getContext(key)` MUST return the value
    set under *key* by the nearest component (the current instance itself or an ancestor) that set it, at any
    depth. -/
def server_context_get : Req := .of "context.get"
    (And.intro @SvelteSSR.Pkg00Front18.server_reads
    (And.intro @SvelteSSR.Pkg00Front18.server_parent
    @SvelteSSR.Pkg00Front18.read_anywhere))

/-- **context.get.missing** (sec-context-requirements, during server rendering): `getContext(key)` MUST return
    undefined when no such component set *key*. -/
def server_context_get_missing : Req := .of "context.get.missing"
    (And.intro @SvelteSSR.Pkg00Front18.server_reads
    @SvelteSSR.Pkg00Front18.read_anywhere)

/-- **context.get.nearest** (sec-context-requirements, during server rendering): When several ancestors set the
    same key, the value set by the closest one MUST be returned. -/
def server_context_get_nearest : Req := .of "context.get.nearest"
    (And.intro @SvelteSSR.Pkg00Front18.server_reads
    @SvelteSSR.Pkg00Front18.server_parent)

/-- **context.set** (sec-context-requirements, during server rendering): `setContext(key, value)` called during
    the initialization of a component instance MUST make *value* available under *key* to `getContext` calls
    of that instance and of all instances created below it. -/
def server_context_set : Req := .of "context.set"
    (And.intro @SvelteSSR.Pkg00Front18.server_set
    (And.intro @SvelteSSR.Pkg00Front18.server_reads
    @SvelteSSR.Pkg00Front18.server_parent))

/-- **context.set.own-component** (sec-context-requirements, during server rendering): A `setContext` call in a
    component MUST be visible to the `getContext` calls of the same component that run after it, and not to
    those that ran before it (which see the ancestors' value). -/
def server_context_set_own_component : Req := .of "context.set.own-component"
    (And.intro @SvelteSSR.Pkg00Front18.server_set
    @SvelteSSR.Pkg00Front18.server_reads)

/-- **context.set.no-effect-on-ancestors** (sec-context-requirements, during server rendering): Context set by a
    component MUST NOT be visible to its parent, its ancestors or its siblings and their descendants. -/
def server_context_set_no_effect_on_ancestors : Req := .of "context.set.no-effect-on-ancestors"
    (And.intro @SvelteSSR.Pkg00Front18.server_set
    (And.intro @SvelteSSR.Pkg00Front18.server_parent
    @SvelteSSR.Pkg00Front18.server_leaves))

/-- **context.key** (sec-context-requirements, during server rendering): Keys MAY be any ECMAScript value and MUST
    be compared with SameValueZero, as by a Map: objects by identity, `1` and `"1"` are different keys, `NaN`
    is equal to `NaN`. -/
def server_context_key : Req := .of "context.key"
    (And.intro @SvelteRender.Pkg15Components06.svz_iff
    (And.intro @SvelteRender.Pkg15Components06.svz_num
    (And.intro @SvelteRender.Pkg15Components06.svz_types
    (And.intro @SvelteSSR.Pkg00Front18.server_key
    @SvelteSSR.Pkg00Front18.server_reads))))

/-- **context.parent.render-tree** (sec-context-requirements, during server rendering): The ancestors of an
    instance for the purpose of context MUST be the instances that were being initialized (or whose reactions
    were running) when it was created: a component rendered by a snippet passed to another component sees ... -/
def server_context_parent_render_tree : Req := .of "context.parent.render-tree"
    (And.intro @SvelteSSR.Pkg00Front18.server_parent
    @SvelteSSR.Pkg00Front18.rendered_parent)

/-- **context.snippet-content** (sec-context-requirements, during server rendering): A `getContext` call in an
    expression of a snippet, including the content of a component element passed as its `children` snippet,
    MUST read the context of the component that renders the snippet, not the context of the component ... -/
def server_context_snippet_content : Req := .of "context.snippet-content"
    (And.intro @SvelteRender.Pkg15Components07.snippet_content
    (And.intro @SvelteRender.Pkg15Components07.render_snippet
    (And.intro @SvelteRender.Pkg15Components07.snippet_read
    (And.intro @SvelteRender.Pkg15Components07.derived_context
    @SvelteRender.Pkg15Components07.reaction_reads))))

/-- **context.in-reaction** (sec-context-requirements, during server rendering): The context functions that read
    context MUST also work when called by a derived or an effect of a component, including when it runs again
    after the initialization: they use the component context of that derived or effect. -/
def server_context_in_reaction : Req := .of "context.in-reaction"
    (And.intro @SvelteRender.Pkg15Components07.reaction_context
    (And.intro @SvelteRender.Pkg15Components07.in_reaction
    (And.intro @SvelteRender.Pkg15Components07.in_reaction_map
    (And.intro @SvelteRender.Pkg15Components07.derived_context
    @SvelteRender.Pkg15Components07.reaction_reads))))

/-- **context.outside** (sec-context-requirements, during server rendering): `setContext`, `getContext`,
    `hasContext` and `getAllContexts` MUST throw a runtime error with code `lifecycle_outside_component` when
    there is no current component context (for example in an event handler, a timer callback or ... -/
def server_context_outside : Req := .of "context.outside"
    (And.intro @SvelteSSR.Pkg00Front18.server_outside
    (And.intro @SvelteSSR.Pkg00Front18.server_top
    @SvelteSSR.Pkg00Front18.outside_anywhere))

/-- **context.set.returns** (sec-context-requirements, during server rendering): `setContext` MUST return its
    second argument. -/
def server_context_set_returns : Req := .of "context.set.returns"
    @SvelteSSR.Pkg00Front18.server_set

/-- **context.has** (sec-context-requirements, during server rendering): `hasContext(key)` MUST return true if and
    only if the current instance or an ancestor set *key*, even if the value set was undefined. -/
def server_context_has : Req := .of "context.has"
    (And.intro @SvelteSSR.Pkg00Front18.server_reads
    @SvelteSSR.Pkg00Front18.read_anywhere)

/-- **context.all** (sec-context-requirements, during server rendering): `getAllContexts()` MUST return a Map
    whose entries are all the entries visible to the current instance: those inherited from ancestors, in the
    order in which they were first set, followed by the keys first set by the instance ... -/
def server_context_all : Req := .of "context.all"
    (And.intro @SvelteSSR.Pkg00Front18.server_all
    @SvelteSSR.Pkg00Front18.read_anywhere)

/-- **context.create** (sec-context-requirements, during server rendering): `createContext()` MUST return an Array
    of three functions `[get, set, has]` that use a key that is distinct from the key of every other call of
    `createContext` and from every value that user code can obtain without reading it ... -/
def server_context_create : Req := .of "context.create"
    (And.intro @SvelteSSR.Pkg00Front18.server_create
    (And.intro @SvelteSSR.Pkg00Front18.server_elements
    (And.intro @SvelteSSR.Pkg00Front18.server_create_distinct
    @SvelteSSR.Pkg00Front18.server_key_secret)))

/-- **context.create.key** (sec-context-requirements, during server rendering): Two calls of `createContext` MUST
    use different keys: setting the context of one does not set the context of the other. -/
def server_context_create_key : Req := .of "context.create.key"
    (And.intro @SvelteSSR.Pkg00Front18.server_create
    (And.intro @SvelteSSR.Pkg00Front18.server_create_distinct
    (And.intro @SvelteSSR.Pkg00Front18.server_create_get
    @SvelteSSR.Pkg00Front18.server_create_set)))

/-- **context.create.set** (sec-context-requirements, during server rendering): `set(value)` MUST behave as
    `setContext(key, value)` and return *value*. -/
def server_context_create_set : Req := .of "context.create.set"
    (And.intro @SvelteSSR.Pkg00Front18.server_create_set
    @SvelteSSR.Pkg00Front18.server_elements)

/-- **context.create.get** (sec-context-requirements, during server rendering): `get()` MUST return the value of
    the nearest component that set the key, as `getContext(key)` does. -/
def server_context_create_get : Req := .of "context.create.get"
    (And.intro @SvelteSSR.Pkg00Front18.server_create_get
    @SvelteSSR.Pkg00Front18.server_elements)

/-- **context.create.has** (sec-context-requirements, during server rendering): `has()` MUST behave as
    `hasContext(key)`. -/
def server_context_create_has : Req := .of "context.create.has"
    (And.intro @SvelteSSR.Pkg00Front18.server_create_has
    @SvelteSSR.Pkg00Front18.server_elements)

/-- **context.create.missing** (sec-context-requirements, during server rendering): `get()` MUST throw a runtime
    error with code `missing_context` when no component (the current one or an ancestor) has set the key. -/
def server_context_create_missing : Req := .of "context.create.missing"
    (And.intro @SvelteSSR.Pkg00Front18.server_create_get
    @SvelteSSR.Pkg00Front18.server_elements)

/-- **snippet.raw.server** (sec-createrawsnippet-server): On the server, rendering a raw snippet MUST call the
    function passed to `createRawSnippet` with one getter per argument (returning the argument's value) and
    output the String returned by `render`, trimmed. `setup` is not called ... -/
def snippet_raw_server : Req := .of "snippet.raw.server"
    (And.intro @SvelteSSR.Pkg10TemplateTags10.server_raw
    (And.intro @SvelteSSR.Pkg10TemplateTags10.server_tag
    (And.intro @SvelteSSR.Pkg10TemplateTags10.server_events
    @SvelteSSR.Pkg10TemplateTags10.server_client)))

/-- **reactivity.server.abort-signal** (sec-reactivity-server): `getAbortSignal()` MUST NOT throw. Inside a server
    rendering it returns the signal of the rendering (sec-ssr-hydration); outside one it returns a new signal
    that is not aborted. -/
def reactivity_server_abort_signal : Req := .of "reactivity.server.abort-signal"
    (And.intro @SvelteSSR.Pkg07Reactivity10.abort_signal_returns
    (And.intro @SvelteSSR.Pkg07Reactivity10.abort_signal_inside
    (And.intro @SvelteSSR.Pkg07Reactivity10.abort_signal_outside
    (And.intro @SvelteSSR.Pkg07Reactivity10.abort_signal_same
    (And.intro @SvelteSSR.Pkg07Reactivity10.abort_signal_then
    (And.intro @SvelteSSR.Pkg07Reactivity10.eval_good
    @SvelteSSR.Pkg07Reactivity10.call_recorded))))))

/-- **async.ssr.abort-signal** (sec-async-abort-signal-server): During server rendering, `getAbortSignal()` MUST
    NOT throw when called outside a reaction. Called while a component is being rendered, it returns a signal
    shared by the whole render that is not aborted before the content of the ... -/
def async_ssr_abort_signal : Req := .of "async.ssr.abort-signal"
    (And.intro @SvelteSSR.Pkg08Async09.abort_signal
    (And.intro @SvelteSSR.Pkg08Async09.signal_value
    @SvelteSSR.Pkg08Async09.log_grows))

/-- **async.ssr.abort-signal-outside-render** (sec-async-abort-signal-server): On the server, `getAbortSignal()`
    called outside any render MUST return an `AbortSignal` that is not aborted. -/
def async_ssr_abort_signal_outside_render : Req := .of "async.ssr.abort-signal-outside-render"
    (And.intro @SvelteSSR.Pkg08Async09.abort_signal_outside
    @SvelteSSR.Pkg08Async09.abort_signal)

/-- **legacy.dispatcher.server** (sec-createeventdispatcher): During server rendering, `createEventDispatcher`
    MUST return a function that does nothing, also when there is no current component context. -/
def legacy_dispatcher_server : Req := .of "legacy.dispatcher.server"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.server_render
    @SvelteLegacy.Pkg91AnnexBLegacy10.server_dispatcher)

/-- **legacy.lifecycle.server** (sec-legacy-lifecycle-server): During server rendering, `beforeUpdate` and
    `afterUpdate` MUST do nothing: their callbacks are never called. -/
def legacy_lifecycle_server : Req := .of "legacy.lifecycle.server"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.server_none
    @SvelteLegacy.Pkg91AnnexBLegacy13.server_regs)

/-- **async.fork.server** (sec-async-fork-server): During server rendering, `fork()` MUST throw a runtime error
    with code `lifecycle_function_unavailable`. -/
def async_fork_server : Req := .of "async.fork.server"
    (And.intro @SvelteSSR.Pkg08Async09.calls_throws
    (And.intro @SvelteSSR.Pkg08Async09.fork_script
    (And.intro @SvelteSSR.Pkg08Async09.fork_template
    (And.intro @SvelteSSR.Pkg08Async09.fork_read
    (And.intro @SvelteSSR.Pkg08Async09.fork_awaited
    @SvelteSSR.Pkg08Async09.fork_read_script)))))

/-- **api.hydratable.server.value** (sec-serializehydratables): During an asynchronous render, a call of
    `hydratable` with a key that has no entry in the hydratable table MUST call *fn* once and return its
    result. A call that throws adds no entry, so the next call with the same key calls its ... -/
def api_hydratable_server_value : Req := .of "api.hydratable.server.value"
    (And.intro @SvelteSSR.Pkg18SsrHydration03.first_call
    (And.intro @SvelteSSR.Pkg18SsrHydration03.throwing_call
    (And.intro @SvelteSSR.Pkg18SsrHydration03.call_logged
    (And.intro @SvelteSSR.Pkg18SsrHydration03.first_call_table
    (And.intro @SvelteSSR.Pkg18SsrHydration03.entry_iff
    @SvelteSSR.Pkg18SsrHydration03.throwing_call_keeps)))))

/-- **api.hydratable.server.same-key** (sec-serializehydratables): A call of `hydratable` with a key that has an
    entry in the hydratable table of the render MUST return the value of that entry, which is the value of the
    first call that added one, except as api.hydratable.server.same-key-throws ... -/
def api_hydratable_server_same_key : Req := .of "api.hydratable.server.same-key"
    (And.intro @SvelteSSR.HSer.srvRun_entry
    @SvelteSSR.HSer.srvRunR_some)

/-- **api.hydratable.server.same-key-throws** (sec-serializehydratables): In development mode, a call of
    `hydratable` with a key that has an entry MUST throw when *fn* throws, or when the value that *fn* returns
    is not serializable, ignoring the fulfillment values of the promises that it contains (step ... -/
def api_hydratable_server_same_key_throws : Req := .of "api.hydratable.server.same-key-throws"
    @SvelteSSR.Hydratable.srv_same_key_throws

/-- **api.hydratable.server.clobbering** (sec-serializehydratables): In development mode, when a later call with
    the same key produces a value that does not serialize identically to that of the entry, including when
    they differ only in the fulfillment value of a promise, the render MUST fail with ... -/
def api_hydratable_server_clobbering : Req := .of "api.hydratable.server.clobbering"
    (And.intro @SvelteSSR.Pkg18SsrHydration03.clobbering
    (And.intro @SvelteSSR.Pkg18SsrHydration03.clobbering_fails
    (And.intro @SvelteSSR.Pkg18SsrHydration03.tser_differ_iff
    (And.intro @SvelteSSR.Pkg18SsrHydration03.clobbering_code
    @SvelteSSR.Pkg18SsrHydration03.content_error))))

/-- **api.hydratable.server.clobbering-equal** (sec-serializehydratables): Later calls with the same key whose
    values serialize identically MUST NOT make the render fail, even when their promises settle at different
    times. -/
def api_hydratable_server_clobbering_equal : Req := .of "api.hydratable.server.clobbering-equal"
    (And.intro @SvelteSSR.HSer.render_fails_iff
    (And.intro @SvelteSSR.HSer.ser_eq_iff
    @SvelteSSR.HSer.ser_same_time))

/-- **api.hydratable.server.context** (sec-serializehydratables): Calling `hydratable` when the call has no
    current render, including during a synchronous render that was not started by code of an asynchronous
    render, outside any render, and from a function created during a render but called ... -/
def api_hydratable_server_context : Req := .of "api.hydratable.server.context"
    (And.intro @SvelteSSR.Pkg18SsrHydration03.context_required
    (And.intro @SvelteSSR.Pkg18SsrHydration03.context_throws
    @SvelteSSR.Pkg18SsrHydration03.owner_none))

/-- **api.hydratable.server.async-context** (sec-serializehydratables): Calling `hydratable` after an `await` in
    an instance script, or in a component rendered after asynchronous work, MUST add the entry to the
    hydratable table of the render that is being performed. -/
def api_hydratable_server_async_context : Req := .of "api.hydratable.server.async-context"
    (And.intro @SvelteSSR.Pkg18SsrHydration03.async_context
    (And.intro @SvelteSSR.Pkg18SsrHydration03.await_suspends
    (And.intro @SvelteSSR.Pkg18SsrHydration03.task_waits
    (And.intro @SvelteSSR.Pkg18SsrHydration03.task_call
    (And.intro @SvelteSSR.Pkg18SsrHydration03.awaited_unfinished
    @SvelteSSR.Pkg18SsrHydration03.owner_some)))))

/-- **api.hydratable.server.isolation** (sec-serializehydratables): Concurrent asynchronous renders MUST have
    independent hydratable tables: a call of `hydratable` in one render never returns, compares with or
    transfers a value of another render. -/
def api_hydratable_server_isolation : Req := .of "api.hydratable.server.isolation"
    (And.intro @SvelteSSR.Pkg18SsrHydration03.isolation
    (And.intro @SvelteSSR.Pkg18SsrHydration03.isolation_values
    @SvelteSSR.Pkg18SsrHydration03.isolation_two))

/-- **api.hydratable.server.script** (sec-serializehydratables): When the hydratable table of a render is not
    empty, the `head` of the server output MUST start, after inter-element white space, with one `script`
    element that transfers the entries to the client as specified by ... -/
def api_hydratable_server_script : Req := .of "api.hydratable.server.script"
    (And.intro @SvelteSSR.Hydratable.render_hydratable_script
    (And.intro @SvelteSSR.Hydratable.render_hydratable_none
    (And.intro @SvelteSSR.Hydratable.script_parse
    (And.intro @SvelteSSR.HSer.transfer_hser
    @SvelteSSR.core_render_hydratables))))

/-- **api.hydratable.server.promise** (sec-serializehydratables): The render MUST wait for every promise contained
    in a hydratable value, and the transferred value MUST contain, at the place of each promise, a promise
    fulfilled with the reconstruction of its fulfillment value. -/
def api_hydratable_server_promise : Req := .of "api.hydratable.server.promise"
    (And.intro @SvelteSSR.HSer.transfer_render_ok
    (And.intro @SvelteSSR.HSer.deser_ser
    @SvelteSSR.HSer.rejFree_settled))

/-- **api.hydratable.server.rejected** (sec-serializehydratables): When a promise contained in a hydratable value
    is rejected, the render MUST fail with a runtime error with code `hydratable_serialization_failed`, unless
    a failure that comes first in the order of sec-serializehydratables (an ... -/
def api_hydratable_server_rejected : Req := .of "api.hydratable.server.rejected"
    (And.intro @SvelteSSR.Hydratable.render_hydratable_rejected
    @SvelteSSR.Hydratable.serialize_failed)

/-- **api.hydratable.server.unserializable** (sec-serializehydratables): When the value returned by *fn* is not
    serializable, ignoring the fulfillment values of the promises that it contains, the call of `hydratable`
    MUST throw; the exception propagates to the caller like any other exception of the ... -/
def api_hydratable_server_unserializable : Req := .of "api.hydratable.server.unserializable"
    (And.intro @SvelteSSR.HSer.ser_none_iff
    (And.intro @SvelteSSR.Hydratable.srv_unserializable
    @SvelteSSR.HSer.srvRun_missing))

/-- **api.hydratable.server.unserializable-promise** (sec-serializehydratables): When the fulfillment value of a
    promise contained in a hydratable value is not serializable, `hydratable` MUST NOT throw because of it,
    and the render MUST fail with a runtime error with code `hydratable_serialization_failed`. -/
def api_hydratable_server_unserializable_promise : Req := .of "api.hydratable.server.unserializable-promise"
    (And.intro @SvelteSSR.HSer.ser_none_iff
    (And.intro @SvelteSSR.Hydratable.srv_first
    @SvelteSSR.Hydratable.render_hydratable_rejected))

/-- **api.hydratable.server.unresolved** (sec-serializehydratables): When a promise contained in a hydratable
    value has not settled once the content of the render has been produced (because no part of the rendered
    content awaited it), the implementation MUST emit a runtime warning with code ... -/
def api_hydratable_server_unresolved : Req := .of "api.hydratable.server.unresolved"
    (And.intro @SvelteSSR.Pkg18SsrHydration03.unresolved_warnings
    (And.intro @SvelteSSR.Pkg18SsrHydration03.unresolved_iff
    (And.intro @SvelteSSR.Pkg18SsrHydration03.unsettled_iff
    (And.intro @SvelteSSR.Pkg18SsrHydration03.unresolved_waits
    (And.intro @SvelteSSR.Pkg18SsrHydration03.unresolved_out
    (And.intro @SvelteSSR.Pkg18SsrHydration03.content_produced
    (And.intro @SvelteSSR.Pkg18SsrHydration03.content_table
    (And.intro @SvelteSSR.Pkg18SsrHydration03.content_kept
    (And.intro @SvelteSSR.Pkg18SsrHydration03.content_moment
    (And.intro @SvelteSSR.Pkg18SsrHydration03.content_fixed
    @SvelteSSR.Pkg18SsrHydration03.content_error))))))))))

/-- **api.hydratable.server.escape** (sec-serializehydratables): The text of the `script` element MUST NOT contain
    the sequence `</script`, compared ASCII case-insensitively (as the HTML tokenizer compares it when it ends
    script data), or the sequence `<!--`, produced by a serialized key or ... -/
def api_hydratable_server_escape : Req := .of "api.hydratable.server.escape"
    (And.intro @SvelteSSR.Hydratable.script_no_lt
    (And.intro @SvelteSSR.Hydratable.script_no_end
    (And.intro @SvelteSSR.Hydratable.script_parse
    @SvelteSSR.HSer.hser_lawful)))

/-- **api.hydratable.csp.nonce** (sec-hydratable-csp): When the `csp` option has a non-empty `nonce` String, the
    `script` element MUST have a `nonce` attribute whose value is that String. -/
def api_hydratable_csp_nonce : Req := .of "api.hydratable.csp.nonce"
    @SvelteSSR.Pkg18SsrHydration01.csp_nonce

/-- **api.hydratable.csp.nonce-empty** (sec-hydratable-csp): A `nonce` that is the empty String MUST behave as an
    absent `nonce`: the `script` element has no `nonce` attribute, and the `csp` option may also have a truthy
    `hash` (api.render.csp-invalid). -/
def api_hydratable_csp_nonce_empty : Req := .of "api.hydratable.csp.nonce-empty"
    @SvelteSSR.Pkg18SsrHydration01.csp_nonce_empty

/-- **api.hydratable.csp.hash** (sec-hydratable-csp): When the `csp` option has a truthy `hash`, the
    `hashes.script` list of the awaited render result MUST contain, for the `script` element, the String
    `sha256-` followed by the base64 encoding of the SHA-256 digest of the UTF-8 ... -/
def api_hydratable_csp_hash : Req := .of "api.hydratable.csp.hash"
    (And.intro @SvelteSSR.Pkg18SsrHydration01.csp_hash
    @SvelteSSR.Pkg18SsrHydration01.unbase64_base64)

/-- **api.hydratable.csp.none** (sec-hydratable-csp): Without the `csp` option, the `script` element MUST NOT have
    a `nonce` attribute and `hashes.script` MUST be empty. -/
def api_hydratable_csp_none : Req := .of "api.hydratable.csp.none"
    @SvelteSSR.Pkg18SsrHydration01.csp_none

/-- **legacy.api.render** (sec-asclasscomponent): In the server build of `svelte/legacy`, the constructor returned
    by `asClassComponent` MUST also have a static method `render(props, options)` that renders the component
    on the server (sec-render) with the props `props` and, when ... -/
def legacy_api_render : Req := .of "legacy.api.render"
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.static_obj
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.static_reads
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.static_context
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.static_props
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.reads_one_render
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_css
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_then
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_fails
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_quiet
    @SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_same)))))))))

/-- **legacy.api.render.options** (sec-asclasscomponent): The static method `render` of legacy.api.render MUST
    pass the `csp` and `transformError` properties of `options` to `render` as its options of the same names
    (sec-render-options): `transformError` transforms the errors caught by ... -/
def legacy_api_render_options : Req := .of "legacy.api.render.options"
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_csp_invalid
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_transform
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.boundary_no_transform
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_hashes
    @SvelteSSR.Pkg91AnnexBLegacy15.static_reads))))

/-- **legacy.api.render.async** (sec-asclasscomponent): When the implementation is in async mode
    (sec-compile-options), the `then(onfulfilled, onrejected)` method of the object returned by the static
    method `render` MUST wait for the asynchronous rendering to complete ... -/
def legacy_api_render_async : Req := .of "legacy.api.render.async"
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.then_async
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_async
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.complete_final
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.waitsFor_awaits
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.as_class_hashes
    @SvelteSSR.Pkg91AnnexBLegacy15.static_obj)))))

/-- **legacy.api.server-stubs** (sec-legacy-modifier-functions): In the server build of `svelte/legacy`, each of
    `handlers`, `createBubbler`, `preventDefault`, `stopPropagation`, `stopImmediatePropagation`, `self`,
    `trusted`, `once`, `passive` and `nonpassive` MUST be a function that, whatever ... -/
def legacy_api_server_stubs : Req := .of "legacy.api.server-stubs"
    (And.intro @SvelteSSR.Pkg91AnnexBLegacy15.stubs_do_nothing
    @SvelteSSR.Pkg91AnnexBLegacy15.stubs_replaced)

/-- **renderer.server.module-stub** (sec-custom-renderer-module-resolution): `createRenderer` of `svelte/renderer`
    MUST throw an error with code `custom_renderer_unavailable_on_server` when called. -/
def renderer_server_module_stub : Req := .of "renderer.server.module-stub"
    @SvelteElements.Pkg22CustomRenderers01.createRenderer_server

end SvelteElements.Pkg00Front18.Reqs
