/-
  Annex D.12 (SvelteElements), work package 00-front-18: the requirements that specify the behavior of the
  exports of `svelte` on the client
  (conformance.runtime.exports). Each definition is a requirement of a clause: its id, the
  conjunction of the theorems that prove it on the model of the function, and the proof. The statement is that
  of the theorems, so it changes and must be proved again when a model changes. `behaviour` in
  Pkg00Front18.lean gives them to the bindings of the runtimes.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-pkg-00-front-18).
-/
import SvelteElements.Pkg00Front18Req
import SvelteAsync.ExtAbort
import SvelteAsync.ExtEager
import SvelteAsync.ExtError
import SvelteAsync.ExtSignal
import SvelteAsync.ExtSpec
import SvelteAsync.Fork
import SvelteAsync.FullInvariants
import SvelteAsync.FullTheorems
import SvelteAsync.IntSettled
import SvelteAsync.Invariants
import SvelteAsync.Lemmas
import SvelteAsync.Pkg08Async04Eval
import SvelteAsync.Pkg08Async04Thm
import SvelteAsync.Pkg08Async05Abort
import SvelteAsync.Pkg08Async05Fork
import SvelteAsync.Pkg08Async05Main
import SvelteAsync.Pkg08Async05Signals
import SvelteAsync.Pkg08Async06Cause
import SvelteAsync.Pkg08Async06Effects
import SvelteAsync.Pkg08Async06Fork
import SvelteAsync.Pkg08Async07More
import SvelteAsync.Pkg08Async07Thm
import SvelteAsync.Pkg08Async08Thm
import SvelteAsync.Pkg08Async11Abort
import SvelteAsync.Pkg10TemplateTags12Reqs
import SvelteAsync.Pkg92AnnexCDiagnostics06Thm
import SvelteAsync.Row08Destroy
import SvelteAsync.Row08Merge
import SvelteAsync.Theorems
import SvelteElements.Pkg06Props11Reqs
import SvelteElements.Pkg18SsrHydration06Doc
import SvelteElements.Pkg18SsrHydration06DocEvents
import SvelteElements.Pkg19CustomElements05Events
import SvelteElements.Pkg22CustomRenderers06Facts
import SvelteElements.Pkg22CustomRenderers06Reqs
import SvelteElements.Pkg22CustomRenderers07Reqs
import SvelteElements.Pkg22CustomRenderers07Update
import SvelteElements.Pkg22CustomRenderers08Hydrate
import SvelteElements.Pkg22CustomRenderers09Ctx
import SvelteElements.Pkg22CustomRenderers09Pure
import SvelteElements.Pkg22CustomRenderers09Reqs
import SvelteElements.Pkg22CustomRenderers10Elems
import SvelteElements.Pkg22CustomRenderers10Reqs
import SvelteElements.RendererBlocksRun
import SvelteElements.RendererExtProofs
import SvelteElements.RendererExtStore
import SvelteElements.RendererMount
import SvelteLegacy.Events
import SvelteLegacy.LegacyFullLifecycle
import SvelteLegacy.LegacyFullTree
import SvelteLegacy.Pkg91AnnexBLegacy07Handlers
import SvelteLegacy.Pkg91AnnexBLegacy10Calls
import SvelteLegacy.Pkg91AnnexBLegacy10Forward
import SvelteLegacy.Pkg91AnnexBLegacy10Reqs
import SvelteLegacy.Pkg91AnnexBLegacy13Immutable
import SvelteLegacy.Pkg91AnnexBLegacy13Reqs
import SvelteLegacy.Pkg91AnnexBLegacy13Runs
import SvelteLegacy.Pkg91AnnexBLegacy14Reqs
import SvelteLegacy.Pkg91AnnexBLegacy16Inv
import SvelteLegacy.Pkg91AnnexBLegacy16Lang
import SvelteLegacy.Pkg91AnnexBLegacy16Props
import SvelteLegacy.Pkg91AnnexBLegacy16Reqs
import SvelteReactivity.MachineDerivedProofs
import SvelteReactivity.MachineEffectProofs
import SvelteReactivity.Pkg04State06Effects
import SvelteReactivity.Pkg04State06Unsafe
import SvelteReactivity.Pkg05DerivedEffects07Rerun
import SvelteReactivity.Pkg06Props05Bound
import SvelteReactivity.Pkg07Reactivity01Batch
import SvelteReactivity.Pkg07Reactivity01Batching
import SvelteReactivity.Pkg07Reactivity01Nested
import SvelteReactivity.Pkg07Reactivity01Once
import SvelteReactivity.Pkg07Reactivity01Reqs
import SvelteReactivity.Pkg07Reactivity01Returns
import SvelteReactivity.Pkg07Reactivity01Values
import SvelteReactivity.Pkg07Reactivity04Branches
import SvelteReactivity.Pkg07Reactivity04Depth
import SvelteReactivity.Pkg07Reactivity04Errors
import SvelteReactivity.Pkg07Reactivity04Examples
import SvelteReactivity.Pkg07Reactivity04Keep
import SvelteReactivity.Pkg07Reactivity04Term
import SvelteReactivity.Pkg07Reactivity05Flush
import SvelteReactivity.Pkg07Reactivity05History
import SvelteReactivity.Pkg07Reactivity05Keep
import SvelteReactivity.Pkg07Reactivity06Ext
import SvelteReactivity.Pkg07Reactivity06Links
import SvelteReactivity.Pkg07Reactivity06Mark
import SvelteReactivity.Pkg07Reactivity06Path
import SvelteReactivity.Pkg07Reactivity06Reqs
import SvelteReactivity.Pkg07Reactivity08Reqs
import SvelteReactivity.Pkg07Reactivity09Check
import SvelteReactivity.Pkg07Reactivity12Reqs
import SvelteReactivity.Pkg07Reactivity14
import SvelteReactivity.Pkg15Components04Element
import SvelteReactivity.Pkg15Components04Kept
import SvelteReactivity.Pkg15Components04Live
import SvelteReactivity.Rows0507OnceExt
import SvelteReactivity.Rows0507OnceFlush
import SvelteReactivity.RunProofs
import SvelteReactivity.StateIntMut
import SvelteReactivity.Theorems
import SvelteReactivity.ValuesDerived
import SvelteRender.ComponentsApi
import SvelteRender.ComponentsLaws
import SvelteRender.ComponentsMaps
import SvelteRender.ComponentsScript
import SvelteRender.IntegLife
import SvelteRender.IntegTree
import SvelteRender.LinkMachineMain
import SvelteRender.Pkg05DerivedEffects08Context
import SvelteRender.Pkg05DerivedEffects08Order
import SvelteRender.Pkg05DerivedEffects08Reqs
import SvelteRender.Pkg05DerivedEffects08Rounds
import SvelteRender.Pkg11Bindings08Destroy
import SvelteRender.Pkg11Bindings08Reqs
import SvelteRender.Pkg11Bindings08Run
import SvelteRender.Pkg12Events01Reqs
import SvelteRender.Pkg12Events01Stop
import SvelteRender.Pkg12Events05Reqs
import SvelteRender.Pkg13Transitions08At
import SvelteRender.Pkg13Transitions08Reqs
import SvelteRender.Pkg13Transitions08Settle
import SvelteRender.Pkg13Transitions08Units
import SvelteRender.Pkg13Transitions09More
import SvelteRender.Pkg13Transitions09Reqs
import SvelteRender.Pkg15Components06Context
import SvelteRender.Pkg15Components06Create
import SvelteRender.Pkg15Components06Laws
import SvelteRender.Pkg15Components06Mount
import SvelteRender.Pkg15Components07Later
import SvelteRender.Pkg15Components07Places
import SvelteRender.Pkg15Components07Reqs
import SvelteRender.Pkg15Components08Reqs
import SvelteRender.Pkg15Components09Content
import SvelteRender.Pkg15Components09Reqs
import SvelteRender.Pkg15Components09Residue
import SvelteRender.Pkg15Components09Steps
import SvelteRender.Pkg15Components10Dynamic
import SvelteRender.Pkg15Components10Intro
import SvelteRender.Pkg15Components10Root
import SvelteRender.Pkg15Components10Where
import SvelteRender.Pkg16SpecialElements11Reqs
import SvelteRender.Reactive
import SvelteRender.Rows1016Context
import SvelteRender.Rows1016Main
import SvelteRender.Rows1016Step
import SvelteSSR.Pkg00Front24Throw
import SvelteSSR.FullApi
import SvelteSSR.HydSerProps
import SvelteSSR.HydTable
import SvelteSSR.HydTableSer
import SvelteSSR.Pkg08Async10Thm
import SvelteSSR.Pkg10TemplateTags10Hydrate
import SvelteSSR.Pkg10TemplateTags10Reqs
import SvelteSSR.Pkg10TemplateTags10Shows
import SvelteSSR.Pkg15Components11Frame
import SvelteSSR.Pkg15Components11Reqs
import SvelteSSR.Pkg16SpecialElements14Hydrate
import SvelteSSR.Pkg18SsrHydration03Client
import SvelteSSR.Pkg18SsrHydration04Claim
import SvelteSSR.Pkg18SsrHydration04Hydrate
import SvelteSSR.Pkg18SsrHydration04Mount
import SvelteSSR.Pkg18SsrHydration04Server
import SvelteSSR.Pkg18SsrHydration04Tear
import SvelteSSR.Pkg00Front31Run
import SvelteSSR.Pkg18SsrHydration04Step
import SvelteSSR.Pkg18SsrHydration05Proofs
import SvelteSSR.Pkg18SsrHydration05Reqs
import SvelteSSR.Pkg18SsrHydration06Audit
import SvelteSSR.Pkg18SsrHydration06Proofs
import SvelteSSR.Rows1822HydRun
import SvelteSSR.Rows1822SpecInt
import SvelteSSR.Rows1822Store
import SvelteSSR.SsrExtMarkers
import SvelteSSR.SsrExtMarkersAll
import SvelteSSR.SsrExtUpdateRun
import SvelteSSR.Theorems

namespace SvelteElements.Pkg00Front18.Reqs

/-- **component.mount.target** (sec-mount): `mount` without an `anchor` MUST append the content of the instance at
    the end of `target`, after the existing child nodes, which are kept. -/
def component_mount_target : Req := .of "component.mount.target"
    (And.intro @SvelteRender.Pkg15Components09.mount_target
    (And.intro @SvelteRender.Pkg15Components09.mount_content
    (And.intro @SvelteRender.Pkg15Components09.shown_doc
    @SvelteRender.Pkg15Components09.mount_possible)))

/-- **component.mount.anchor** (sec-mount): `mount` with an `anchor` MUST insert the content immediately before
    the anchor node. -/
def component_mount_anchor : Req := .of "component.mount.anchor"
    (And.intro @SvelteRender.Pkg15Components09.mount_anchor
    (And.intro @SvelteRender.Pkg15Components09.mount_content
    @SvelteRender.Pkg15Components09.mount_possible))

/-- **component.mount.props** (sec-mount): `mount` MUST pass `props` as the props object of the root instance, or
    an empty props object if `props` is not given. When `props` is a state proxy (sec-state-proxies), changes
    to its properties MUST update the instance. -/
def component_mount_props : Req := .of "component.mount.props"
    (And.intro @SvelteReactivity.Pkg15Components04.mount_given
    (And.intro @SvelteReactivity.Pkg15Components04.mount_empty
    (And.intro @SvelteReactivity.Pkg15Components04.mount_live
    (And.intro @SvelteReactivity.Pkg15Components04.pset_reads
    (And.intro @SvelteReactivity.Pkg15Components04.pdelete_reads
    (And.intro @SvelteReactivity.Pkg15Components04.update_reaches
    (And.intro @SvelteReactivity.Pkg15Components04.flush_kept
    (And.intro @SvelteReactivity.Pkg15Components04.mount_keys_live
    (And.intro @SvelteReactivity.Pkg15Components04.padd_key_version
    @SvelteReactivity.Pkg15Components04.pdelete_version)))))))))

/-- **component.mount.context** (sec-mount): The context entries of the `context` option MUST be visible to the
    root instance and its descendants (context.mount-option). -/
def component_mount_context : Req := .of "component.mount.context"
    (And.intro @SvelteRender.Comp.mount_read
    (And.intro @SvelteRender.Comp.mount_option_isolation
    @SvelteRender.Comp.cget_applySets_unset))

/-- **component.mount.context-parent** (sec-mount): When `mount` is called without a `context` option while a
    component context is current (during the initialization of a component, or in an effect, `onMount`
    callback, action or attachment of a component), the context entries ... -/
def component_mount_context_parent : Req := .of "component.mount.context-parent"
    (And.intro @SvelteRender.Pkg15Components07.mount_context_parent
    (And.intro @SvelteRender.Pkg15Components07.mount_inherits
    (And.intro @SvelteRender.Pkg15Components07.mount_root
    (And.intro @SvelteRender.Pkg15Components07.chain_child
    (And.intro @SvelteRender.Pkg15Components07.chain_later
    (And.intro @SvelteRender.Pkg15Components07.reaction_context
    (And.intro @SvelteRender.Pkg15Components07.current
    @SvelteRender.Pkg15Components07.handler_act)))))))

/-- **component.mount.intro** (sec-mount): By default, intro transitions of the initial render MUST play when the
    instance is mounted; with `intro: false` they MUST NOT play. -/
def component_mount_intro : Req := .of "component.mount.intro"
    (And.intro @SvelteRender.Pkg15Components10.mount_intro
    (And.intro @SvelteRender.Pkg15Components10.mount_no_intro
    (And.intro @SvelteRender.Pkg15Components10.intros_page
    @SvelteRender.Pkg15Components10.mem_introsOf)))

/-- **component.mount.returns** (sec-mount): `mount` (and `hydrate`) MUST return the instance exports object of
    the root instance (sec-component-instance-exports). -/
def component_mount_returns : Req := .of "component.mount.returns"
    (And.intro @SvelteRender.Pkg15Components09.mount_returns
    (And.intro @SvelteRender.Pkg15Components09.hydrate_returns
    (And.intro @SvelteRender.Pkg15Components09.returned_stays
    @SvelteRender.Pkg15Components09.call_acts)))

/-- **component.mount.effects-deferred** (sec-mount): `mount` MUST create the DOM of the instance synchronously
    but MUST NOT run its user effects, `onMount` callbacks, actions or attachments synchronously; they run at
    the next flush. -/
def component_mount_effects_deferred : Req := .of "component.mount.effects-deferred"
    (And.intro @SvelteRender.Pkg15Components08.mount_defers
    (And.intro @SvelteRender.Pkg15Components08.mount_flush_runs
    @SvelteRender.Pkg15Components08.only_flush_runs))

/-- **api.mount.other-document** (sec-imperative-api-host-document): The target of `mount` MAY be a node of an
    HTML document other than the global `document`, such as the document of an `iframe` or one created by
    `document.implementation.createHTMLDocument()`. The nodes of the instance MUST then ... -/
def api_mount_other_document : Req := .of "api.mount.other-document"
    (And.intro @SvelteElements.Pkg18SsrHydration06Doc.mount_other_document
    (And.intro @SvelteElements.Pkg18SsrHydration06Doc.dispatch_path
    (And.intro @SvelteElements.Pkg18SsrHydration06Doc.exec_docInv
    (And.intro @SvelteElements.Pkg18SsrHydration06Doc.exec_forget
    @SvelteElements.Pkg18SsrHydration06Doc.handlers_run))))

/-- **api.mount.throw** (sec-imperative-api-mount): If the instantiation of the root instance throws an exception
    (and no error boundary handles it), `mount` MUST throw that exception, and the target MUST then contain no
    element and no non-empty text produced by the component: its ... -/
def api_mount_throw : Req := .of "api.mount.throw"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.mount_throw
    (And.intro @SvelteSSR.Pkg18SsrHydration04.inst_out
    (And.intro @SvelteSSR.Pkg18SsrHydration04.instL_out
    @SvelteSSR.Pkg18SsrHydration04.mount_log)))

/-- **api.mount.throw-cleanup** (sec-imperative-api-mount): In the situation of api.mount.throw, the event
    listeners that the root instance or its descendants added to the window, the document or the `body`
    element (with `svelte:window`, `svelte:document` and `svelte:body`, ... -/
def api_mount_throw_cleanup : Req := .of "api.mount.throw-cleanup"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.mount_throw_cleanup
    (And.intro @SvelteSSR.Pkg18SsrHydration04.mount_throw
    @SvelteSSR.Pkg18SsrHydration04.destroy_step))

/-- **api.mount.context-copy** (sec-imperative-api-mount): The `Map` given as the `context` option MUST NOT be
    modified by the component: `setContext` called by the root instance adds an entry that is visible to the
    root instance and its descendants but not to the `Map` given by the ... -/
def api_mount_context_copy : Req := .of "api.mount.context-copy"
    (And.intro @SvelteRender.Upd.machine_store
    @SvelteRender.Comp.mount_read)

/-- **api.mount.multiple** (sec-imperative-api-mount): Several root instances MAY be mounted in the same target.
    Each one MUST be independent: unmounting one of them MUST remove only its own nodes. -/
def api_mount_multiple : Req := .of "api.mount.multiple"
    (And.intro @SvelteSSR.Api.mount_unmount
    (And.intro @SvelteSSR.Api.unmount_independent
    (And.intro @SvelteRender.Comp.unmount_keeps_other
    @SvelteElements.Ext.hydrate_cross_unmount)))

/-- **context.mount-isolation** (sec-context-requirements): Context set by a wrapper function around a mounted
    component (component.function.wrapper) MUST be visible to the instances of that mounted tree, and not to
    other mounted trees, except those that are mounted without the `context` ... -/
def context_mount_isolation : Req := .of "context.mount-isolation"
    (And.intro @SvelteRender.Pkg15Components06.mount_isolation
    (And.intro @SvelteRender.Pkg15Components06.mounts_apart
    (And.intro @SvelteRender.Pkg15Components06.node_leaves
    (And.intro @SvelteRender.Pkg15Components06.mount_keeps
    (And.intro @SvelteRender.Pkg15Components06.earlier_trees
    (And.intro @SvelteRender.Pkg15Components06.wrapper_visible
    @SvelteRender.Pkg15Components06.mount_chain))))))

/-- **transition.intro.mount-option** (sec-transition-intro-option): `mount(component, options)` (sec-mount) MUST
    set IntrosEnabled to the value of `options.intro` while it instantiates the component synchronously;
    IntrosEnabled is true again when `mount` returns. When `options.intro` is ... -/
def transition_intro_mount_option : Req := .of "transition.intro.mount-option"
    (And.intro @SvelteRender.Pkg13Transitions08.mount_option
    (And.intro @SvelteRender.Pkg13Transitions08.start_intros
    @SvelteRender.Pkg13Transitions08.Reach.full))

/-- **async.initial.root-waits** (sec-async-initial): On the client, if content outside any boundary with a
    `pending` snippet has pending async work when `mount` creates it, nothing of the component's root fragment
    MUST be inserted into the target until all that work has settled; ... -/
def async_initial_root_waits : Req := .of "async.initial.root-waits"
    (And.intro @SvelteAsync.root_waits
    (And.intro @SvelteAsync.Full.full_root_waits
    (And.intro @SvelteAsync.Full.full_no_torn_reads
    (And.intro @SvelteAsync.Full.full_unit_shows
    @SvelteAsync.Full.full_dom_coherent))))

/-- **props.bound.own-setter** (sec-props-conventions): An own accessor property with a setter on the props object
    (for example one passed to `mount`) makes its key bound: assigning a bindable prop calls the setter. An
    accessor with a setter inherited from the prototype of the props ... -/
def props_bound_own_setter : Req := .of "props.bound.own-setter"
    (And.intro @SvelteReactivity.Pkg06Props05.jsObj_props
    (And.intro @SvelteReactivity.Pkg06Props05.jsObj_begins
    (And.intro @SvelteReactivity.Pkg06Props05.own_setter
    (And.intro @SvelteReactivity.Pkg06Props05.inherited_setter
    @SvelteReactivity.Pkg06Props05.chain_inherited))))

/-- **props.bound.state-proxy** (sec-props-conventions): When the props object is a state proxy (for example
    `mount(C, { props: $state({ value: 1 }) })`), assigning a bindable prop whose key the proxy has sets that
    property of the proxy. Assigning a bindable prop whose key the proxy ... -/
def props_bound_state_proxy : Req := .of "props.bound.state-proxy"
    (And.intro @SvelteReactivity.Pkg06Props05.proxy_write
    (And.intro @SvelteReactivity.Pkg06Props05.proxy_absent
    @SvelteReactivity.Pkg06Props05.set_run))

/-- **reactivity.error.creation** (sec-reactivity-error-requirements): An exception thrown while a non-user effect
    is created and run for the first time (for example a template effect while a component is mounted), with
    no error boundary between the effect and the creating code, MUST propagate to ... -/
def reactivity_error_creation : Req := .of "reactivity.error.creation"
    @SvelteReactivity.XM.spawn_throw_destroyed

/-- **svelte-boundary.no-handler** (sec-svelte-boundary-client-requirements): A boundary that has neither
    `onerror` nor `failed` MUST NOT handle exceptions: they propagate to the next enclosing boundary or, if
    there is none, to the caller of `mount` (or of `flushSync()`, sec-reactivity-errors). -/
def svelte_boundary_no_handler : Req := .of "svelte-boundary.no-handler"
    (And.intro @SvelteRender.Pkg16SpecialElements11.no_handler_next
    (And.intro @SvelteRender.Pkg16SpecialElements11.no_handler_mount
    (And.intro @SvelteRender.Pkg16SpecialElements11.no_handler_flush
    (And.intro @SvelteRender.Pkg16SpecialElements11.able_create
    (And.intro @SvelteRender.Pkg16SpecialElements11.able_update
    (And.intro @SvelteRender.Pkg16SpecialElements11.mount_handled
    @SvelteRender.Pkg16SpecialElements11.step_handled))))))

/-- **renderer.mount.target** (sec-custom-renderer-mount): Without an `anchor`, the content of the instance MUST
    be inserted at the end of `target`, after the nodes it already has, using the renderer. -/
def renderer_mount_target : Req := .of "renderer.mount.target"
    (And.intro @SvelteElements.Ext.Blk.run_client_store
    (And.intro @SvelteElements.Ext.mount_store_render
    @SvelteElements.Ext.x_exec_corr))

/-- **renderer.mount.anchor** (sec-custom-renderer-mount): With an `anchor`, the content MUST be inserted before
    the anchor. -/
def renderer_mount_anchor : Req := .of "renderer.mount.anchor"
    (And.intro @SvelteElements.Pkg22CustomRenderers07.mount_anchor
    (And.intro @SvelteElements.Pkg22CustomRenderers07.life_step
    (And.intro @SvelteElements.Pkg22CustomRenderers07.mk_step
    @SvelteElements.Pkg22CustomRenderers07.life_of)))

/-- **renderer.mount.unmount** (sec-custom-renderer-mount): `unmount` (sec-unmount) MUST remove from the target,
    with the renderer, every node that the instance inserted, and no other node. -/
def renderer_mount_unmount : Req := .of "renderer.mount.unmount"
    (And.intro @SvelteElements.Ext.Blk.run_store
    (And.intro @SvelteElements.Ext.Blk.run_client_store
    (And.intro @SvelteElements.Ext.walk_spec
    @SvelteElements.Ext.x_exec_corr)))

/-- **renderer.mount.props-exports** (sec-custom-renderer-mount): Props, the instance exports object and
    reactivity MUST work as they do for a DOM mount. -/
def renderer_mount_props_exports : Req := .of "renderer.mount.props-exports"
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_as_dom
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_reactive
    (And.intro @SvelteElements.Pkg22CustomRenderers09.set_reactive
    (And.intro @SvelteElements.Pkg22CustomRenderers09.ops_alike
    @SvelteElements.Pkg22CustomRenderers09.mount_alike))))

/-- **renderer.mount.context** (sec-custom-renderer-mount): The entries of the `context` option of `mount`
    (sec-mount) MUST be visible to `getContext` in the instance and its descendants, as for a DOM mount, also
    when the instance is rendered across a crossing ... -/
def renderer_mount_context : Req := .of "renderer.mount.context"
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_context
    (And.intro @SvelteElements.Pkg22CustomRenderers09.context_read
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mk_ctx
    (And.intro @SvelteElements.Pkg22CustomRenderers09.upd_ctx
    @SvelteElements.Pkg22CustomRenderers09.mount_context_given))))

/-- **renderer.mount.identity** (sec-custom-renderer-mount): The renderer is compared by identity. When it is not
    the renderer of the component (for example a wrapper or proxy of the renderer object, another custom
    renderer, or a custom renderer used to mount a DOM component), the ... -/
def renderer_mount_identity : Req := .of "renderer.mount.identity"
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_identity
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_cannot_cross
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_connection_throws
    @SvelteElements.Pkg22CustomRenderers09.mk_comp)))

/-- **renderer.mount.class-component** (sec-custom-renderer-class-components): Creating an instance of a custom
    renderer component with a DOM target with `createClassComponent` of `svelte/legacy` MUST render it across
    a crossing whose host is the DOM, as `mount` without the `renderer` option does ... -/
def renderer_mount_class_component : Req := .of "renderer.mount.class-component"
    (And.intro @SvelteElements.Pkg22CustomRenderers09.class_component
    (And.intro @SvelteElements.Pkg22CustomRenderers09.class_component_once
    @SvelteElements.Pkg22CustomRenderers09.mount_current))

/-- **renderer.cross.connection-error** (sec-renderer-crossings-requirements): When `embed` or `host` throws, the
    exception MUST propagate as an error thrown while rendering the content: it is thrown by `mount` or
    handled by the nearest `<svelte:boundary>` around the position of the content, and no node is ... -/
def renderer_cross_connection_error : Req := .of "renderer.cross.connection-error"
    (And.intro @SvelteElements.Pkg22CustomRenderers06.connection_error
    (And.intro @SvelteElements.Pkg22CustomRenderers06.sem_thrown
    (And.intro @SvelteElements.Pkg22CustomRenderers06.boundary_cases
    (And.intro @SvelteElements.Pkg22CustomRenderers06.mount_ok
    @SvelteElements.Pkg22CustomRenderers06.show_ok))))

/-- **renderer.cross.mount-dom-target** (sec-renderer-crossings-requirements): Mounting a custom renderer
    component with `mount` and a DOM target, without the `renderer` option, MUST render it across a crossing
    whose host is the DOM, whichever renderer is current when `mount` is called. -/
def renderer_cross_mount_dom_target : Req := .of "renderer.cross.mount-dom-target"
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_dom_target
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_current
    @SvelteElements.Pkg22CustomRenderers09.mount_cannot_cross))

/-- **renderer.cross.mount-dom-component** (sec-renderer-crossings-requirements): Mounting a DOM component with
    `mount` and a `renderer`, into a target of that renderer, MUST render it across a crossing whose host is
    that renderer. -/
def renderer_cross_mount_dom_component : Req := .of "renderer.cross.mount-dom-component"
    (And.intro @SvelteElements.Pkg22CustomRenderers09.mount_dom_component
    @SvelteElements.Pkg22CustomRenderers09.mount_dom_component_host)

/-- **api.misuse.legacy-methods** (sec-imperative-api-misuse): In development mode, the instance exports object
    (sec-component-instance-exports) of every instance of a component compiled without
    `compatibility.componentApi: 4`, whether it is returned by `mount` or `hydrate` or obtained with ... -/
def api_misuse_legacy_methods : Req := .of "api.misuse.legacy-methods"
    (And.intro @SvelteSSR.Pkg18SsrHydration06.legacy_methods
    (And.intro @SvelteSSR.Pkg18SsrHydration06.legacy_methods_refs
    @SvelteSSR.Pkg18SsrHydration06.legacy_methods_iff))

/-- **legacy.on.mount-events** (sec-dispatchcomponentevent): The `events` option of `mount` and `hydrate` (a
    Record from event types to functions) MUST provide component event listeners of the root instance. -/
def legacy_on_mount_events : Req := .of "legacy.on.mount-events"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.root_listeners
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.mount_events
    @SvelteLegacy.Pkg91AnnexBLegacy10.root_dispatch))

/-- **legacy.api.v4.mount** (sec-legacy-component-api-option): The object returned by `mount` and `hydrate` for
    the component MUST have the methods `$set` and `$on` in addition to its exports. `$set(props)` MUST
    perform, for each enumerable property key *k* of `props` (own or inherited, as ... -/
def legacy_api_v4_mount : Req := .of "legacy.api.v4.mount"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.set_mounted
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.forIn_mem
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.forIn_nodup
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy14.mounted_has
    @SvelteLegacy.Pkg91AnnexBLegacy14.setKeys_has))))

/-- **legacy.api.v4.mount-on** (sec-legacy-component-api-option): `$on(type, fn)` of the object returned by
    `mount` and `hydrate` MUST add `fn` as a component event listener of the instance for `type`
    (sec-component-events), called with the event. Its return value is implementation-defined ... -/
def legacy_api_v4_mount_on : Req := .of "legacy.api.v4.mount-on"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.mount_on_called
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.root_dispatch
    @SvelteLegacy.Pkg91AnnexBLegacy10.later_fixed))

/-- **component.function.wrapper** (sec-component-function): A function *F* that calls a component *C* with the
    arguments that *F* receives, in the same order, and returns the result of that call, MUST be usable
    wherever a component is expected (as the component of a component element, and ... -/
def component_function_wrapper : Req := .of "component.function.wrapper"
    (And.intro @SvelteSSR.Pkg15Components11.wrapper_behaves
    (And.intro @SvelteSSR.Pkg15Components11.depends_on_visible
    (And.intro @SvelteSSR.Pkg15Components11.wrapper_as_ancestor
    (And.intro @SvelteSSR.Pkg15Components11.wrapper_context
    @SvelteSSR.Pkg15Components11.wrapper_context_life))))

/-- **context.mount-option** (sec-context-requirements): The `context` option of `mount` (and of `hydrate` and
    `render`) MUST provide the entries visible to the root instance as if they had been set by an ancestor,
    and they MUST be the only inherited entries: when the function is ... -/
def context_mount_option : Req := .of "context.mount-option"
    (And.intro @SvelteSSR.Pkg15Components11.option_only
    (And.intro @SvelteSSR.Pkg15Components11.option_as_ancestor
    @SvelteSSR.Pkg15Components11.given_map_unchanged))

/-- **transition.intro.after-mount** (sec-transition-intro-option): The intro option MUST only affect elements
    created while the component is instantiated by `mount` or `hydrate`. Content created later, by updates,
    plays its intros as specified above. -/
def transition_intro_after_mount : Req := .of "transition.intro.after-mount"
    (And.intro @SvelteRender.Pkg13Transitions08.after_mount
    (And.intro @SvelteRender.Pkg13Transitions08.intro_plays
    @SvelteRender.Pkg13Transitions08.unit_added))

/-- **transition.intro.async** (sec-transition-intro-option): With the `experimental.async` compile option
    (sec-async), the elements of the initial render of a component that `mount` instantiates, and the elements
    that `hydrate` adopts from the server-rendered HTML, MUST be subject to the ... -/
def transition_intro_async : Req := .of "transition.intro.async"
    (And.intro @SvelteRender.Pkg13Transitions08.async_initial
    (And.intro @SvelteRender.Pkg13Transitions08.intro_async
    (And.intro @SvelteRender.Pkg13Transitions08.async_settled
    (And.intro @SvelteRender.Pkg13Transitions08.wait_mark
    (And.intro @SvelteRender.Pkg13Transitions08.wait_settled
    @SvelteRender.Pkg13Transitions08.Reach.full)))))

/-- **host.not-custom-element** (sec-host-rune-runtime): When a component compiled as a custom element is
    instantiated as a regular component (with `mount`, `hydrate`, or as a child component), `$host()` returns
    undefined. During server rendering, `$host()` returns undefined. -/
def host_not_custom_element : Req := .of "host.not-custom-element"
    (And.intro @SvelteElements.Pkg06Props11.regular_host
    (And.intro @SvelteElements.Pkg06Props11.script_regular
    (And.intro @SvelteElements.Pkg06Props11.child_host
    (And.intro @SvelteElements.Pkg06Props11.hides_host
    (And.intro @SvelteElements.Pkg06Props11.app_record
    (And.intro @SvelteElements.Pkg06Props11.log_spec
    @SvelteElements.Pkg06Props11.log_complete))))))

/-- **async.script.exports** (sec-runscriptsteps): An export of the instance script (`export function`, `export
    const`, ...) declared in a step MUST be available on the component instance (the value returned by `mount`
    or `hydrate`, or bound with `bind:this`) once that step has ... -/
def async_script_exports : Req := .of "async.script.exports"
    (And.intro @SvelteAsync.Pkg08Async08.instance_eq
    (And.intro @SvelteAsync.Pkg08Async08.export_available
    @SvelteAsync.Pkg08Async08.export_early))

/-- **effect.timing.mount** (sec-effects-requirements): The effect function of a top-level `$effect` of a
    component MUST NOT run during the initialization of the component nor during `mount` or `hydrate`; it runs
    during the next flush, after the DOM of the component has been inserted ... -/
def effect_timing_mount : Req := .of "effect.timing.mount"
    (And.intro @SvelteRender.Pkg05DerivedEffects08.mount_quiet
    (And.intro @SvelteRender.Pkg05DerivedEffects08.mount_runs
    (And.intro @SvelteRender.Pkg05DerivedEffects08.created_runs
    (And.intro @SvelteRender.Pkg05DerivedEffects08.instN_quiet
    @SvelteRender.Pkg05DerivedEffects08.created_nested))))

/-- **event.special.failed-mount-teardown** (sec-event-special-elements): When instantiation throws during `mount`
    or `hydrate`, the managed listeners added by the event attributes of `svelte:window`, `svelte:document`
    and `svelte:body` of the instances created so far MUST be removed. When hydration ... -/
def event_special_failed_mount_teardown : Req := .of "event.special.failed-mount-teardown"
    (And.intro @SvelteRender.Pkg12Events05.failed_mount
    (And.intro @SvelteRender.Pkg12Events05.not_mounted
    (And.intro @SvelteRender.Pkg12Events05.mounted_once
    (And.intro @SvelteRender.Pkg12Events05.built_exact
    @SvelteRender.Pkg12Events05.abandon_ms))))

/-- **event.delegate.root-listener-order** (sec-event-delegation-requirements): At the mount target itself,
    bubble-phase listeners that user code adds with `addEventListener` after `mount` or `hydrate` has returned
    and after the event type was registered with SetDelegatedHandler (sec-setdelegatedhandler) ... -/
def event_delegate_root_listener_order : Req := .of "event.delegate.root-listener-order"
    (And.intro @SvelteRender.Pkg12Events01.user_after
    (And.intro @SvelteRender.Pkg12Events01.user_before
    (And.intro @SvelteRender.Pkg12Events01.root_listener_after
    @SvelteRender.Pkg12Events01.root_listener_before)))

/-- **component.unmount** (sec-unmount): `unmount` without `outro: true` MUST destroy the instance synchronously:
    its DOM nodes are removed from the target, the nodes of the target before the first and after the last
    node of the instance are kept, and the teardowns and ... -/
def component_unmount : Req := .of "component.unmount"
    (And.intro @SvelteRender.Pkg15Components09.unmount_destroys
    (And.intro @SvelteRender.Pkg15Components09.unmount_onDestroy
    (And.intro @SvelteRender.Pkg15Components09.unmount_tears
    @SvelteRender.Pkg15Components09.hit_iff)))

/-- **component.unmount.no-residue** (sec-unmount): Once the content of a root instance has been removed by
    `unmount`, the target MUST contain exactly the nodes it would contain had `mount` never been called
    (except that nodes of others between the nodes of the instance may have ... -/
def component_unmount_no_residue : Req := .of "component.unmount.no-residue"
    (And.intro @SvelteRender.Pkg15Components09.no_residue
    (And.intro @SvelteRender.Pkg15Components09.unmount_no_residue
    @SvelteRender.Pkg15Components09.gone_clean))

/-- **component.unmount.promise** (sec-unmount): `unmount` MUST return a promise; without `outro: true` it is
    already resolved when returned. -/
def component_unmount_promise : Req := .of "component.unmount.promise"
    (And.intro @SvelteRender.Pkg15Components09.unmount_promise
    (And.intro @SvelteRender.Pkg15Components09.unmount_pending
    @SvelteRender.Pkg15Components09.unmount_returns))

/-- **component.unmount.outro** (sec-unmount): `unmount` with `outro: true` MUST play the outros of the global
    transitions of the content and of the local transitions of the elements directly in the mounted root, as
    described above, before removing the content; local ... -/
def component_unmount_outro : Req := .of "component.unmount.outro"
    (And.intro @SvelteRender.Pkg15Components10.unmount_outro
    (And.intro @SvelteRender.Pkg15Components10.outros_page
    @SvelteRender.Pkg15Components10.mem_outrosOf))

/-- **component.unmount.outro-none** (sec-unmount): `unmount` with `outro: true` of content that has no such
    transitions MUST remove the content synchronously and MUST return a promise that is already resolved. -/
def component_unmount_outro_none : Req := .of "component.unmount.outro-none"
    @SvelteRender.Pkg15Components10.unmount_none

/-- **component.unmount.not-mounted** (sec-unmount): `unmount` of a value that is not the exports of a currently
    mounted root instance (for example a second `unmount` of the same instance) MUST do nothing except, in
    development mode, emit a runtime warning with code ... -/
def component_unmount_not_mounted : Req := .of "component.unmount.not-mounted"
    (And.intro @SvelteRender.Pkg15Components09.unmount_not_mounted
    (And.intro @SvelteRender.Pkg15Components09.unmount_no_warning
    @SvelteRender.Pkg15Components09.hit_iff))

/-- **api.unmount.hydrated** (sec-imperative-api-mount): `unmount` MUST accept the exports object returned by
    `hydrate`, and destroy the hydrated instance as it destroys a mounted one: its nodes (the adopted
    server-rendered nodes) are removed from the target. -/
def api_unmount_hydrated : Req := .of "api.unmount.hydrated"
    (And.intro @SvelteElements.Ext.hydrate_cross_unmount
    (And.intro @SvelteElements.Ext.hydrate_root_unmount
    @SvelteSSR.Api.unmount_hydrated))

/-- **effect.teardown.destroy** (sec-effects-requirements): If the last run of an effect returned a function, that
    function MUST be called when the effect is destroyed: when its parent effect re-runs or is destroyed, when
    the component that contains it is destroyed (for example by an ... -/
def effect_teardown_destroy : Req := .of "effect.teardown.destroy"
    (And.intro @SvelteReactivity.XM.destroy_teardown_last
    (And.intro @SvelteReactivity.XM.destroyKids_kills
    (And.intro @SvelteReactivity.lifecycle
    (And.intro @SvelteReactivity.destroyed_no_teardown
    (And.intro @SvelteRender.Link.machine_unmount
    @SvelteRender.Link.machine_branch)))))

/-- **reactivity.error.teardown-no-boundary** (sec-reactivity-error-requirements): If no error boundary handles an
    exception thrown by a teardown function, the exception MUST propagate out of the operation that destroyed
    or re-ran the effect (for example the function returned by `$effect.root`, `unmount`, or ... -/
def reactivity_error_teardown_no_boundary : Req := .of "reactivity.error.teardown-no-boundary"
    (And.intro @SvelteReactivity.Pkg07Reactivity04.teardown_no_boundary
    (And.intro @SvelteReactivity.Pkg07Reactivity04.teardown_unhandled
    (And.intro @SvelteReactivity.Pkg07Reactivity04.late_teardown_unhandled
    @SvelteReactivity.Pkg07Reactivity04.unhandled_iff)))

/-- **api.hydrate.adopt** (sec-hydrate-requirements): When the target contains, as children, the `body` of a
    server output of the component rendered with props equal to the hydration props, `hydrate` MUST adopt the
    existing nodes: the elements of the server output remain in the ... -/
def api_hydrate_adopt : Req := .of "api.hydrate.adopt"
    (And.intro @SvelteSSR.SpecM.ssr_hydrate
    (And.intro @SvelteSSR.SpecM.ssr_hydrate_all
    (And.intro @SvelteSSR.SpecInt.ref_ssr_hydrate_all
    (And.intro @SvelteSSR.SpecM.hydrate_ssr
    (And.intro @SvelteSSR.R1822St.hydrate_store
    @SvelteSSR.R1822St.hydrate_run_store)))))

/-- **api.hydrate.interactive** (sec-hydrate-requirements): After `hydrate`, the instance MUST behave as an
    instance created by `mount`: its event handlers are attached to the adopted elements, and changes of its
    state update the adopted DOM. -/
def api_hydrate_interactive : Req := .of "api.hydrate.interactive"
    (And.intro @SvelteSSR.R1822St.hydrate_store
    (And.intro @SvelteSSR.R1822St.hydrate_run_store
    (And.intro @SvelteSSR.hydrate_update
    @SvelteSSR.hydrate_then_updates)))

/-- **api.hydrate.returns** (sec-hydrate-requirements): `hydrate` MUST return the instance exports object of the
    root instance (sec-component-instance-exports). -/
def api_hydrate_returns : Req := .of "api.hydrate.returns"
    (And.intro @SvelteSSR.Pkg18SsrHydration06.returns_live
    (And.intro @SvelteSSR.Pkg18SsrHydration06.ret_read
    (And.intro @SvelteSSR.Pkg18SsrHydration06.ret_set
    @SvelteSSR.Pkg18SsrHydration06.ret_init)))

/-- **api.hydrate.options** (sec-hydrate-requirements): The `props`, `context` and `transformError` options of
    `hydrate` MUST have the meaning they have for `mount`: in particular, an error caught by an error boundary
    during hydration is passed to `transformError`, and its result ... -/
def api_hydrate_options : Req := .of "api.hydrate.options"
    (And.intro @SvelteSSR.Pkg18SsrHydration06.hydrate_as_mount
    (And.intro @SvelteSSR.Pkg18SsrHydration06.hydrate_error_as_mount
    (And.intro @SvelteSSR.Pkg18SsrHydration06.recover_as_mount
    (And.intro @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_error
    (And.intro @SvelteSSR.Pkg18SsrHydration06.settle_events
    (And.intro @SvelteSSR.Pkg18SsrHydration06.ret_prop
    (And.intro @SvelteSSR.Pkg18SsrHydration06.ret_ctx
    (And.intro @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary
    @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_steps))))))))

/-- **api.hydrate.recover-intro** (sec-hydrate-requirements): When hydration fails and `hydrate` mounts the
    component instead (steps 8 and 9), the mount MUST use the `intro` option of `hydrate`, whose default is
    false: intro transitions play only if `intro: true` was passed to `hydrate`. -/
def api_hydrate_recover_intro : Req := .of "api.hydrate.recover-intro"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovered
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovers
    @SvelteSSR.Pkg18SsrHydration04.qL_intros))

/-- **api.hydrate.surrounding** (sec-hydrate-requirements): Child nodes of the target that precede or follow the
    server output of the component MUST be kept, in place, by a successful hydration. -/
def api_hydrate_surrounding : Req := .of "api.hydrate.surrounding"
    (And.intro @SvelteSSR.SpecM.hydrate_ssr_kids
    (And.intro @SvelteSSR.SpecM.hydrate_ssr
    @SvelteSSR.R1822St.hydrate_store))

/-- **api.hydrate.no-output** (sec-hydrate-requirements): When the target does not contain a server output of a
    component as children (for example when it is empty, or contains only HTML that was not produced by server
    rendering, or contains the server output only inside another ... -/
def api_hydrate_no_output : Req := .of "api.hydrate.no-output"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.Failed.no_marker
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovered
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovered_throws
    @SvelteSSR.Pkg18SsrHydration04.recovers)))

/-- **api.hydrate.no-output-no-recover** (sec-hydrate-requirements): In the situation of api.hydrate.no-output,
    `hydrate` with `recover: false` MUST throw a runtime error with code `hydration_failed`. -/
def api_hydrate_no_output_no_recover : Req := .of "api.hydrate.no-output-no-recover"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.Failed.no_marker
    @SvelteSSR.Pkg18SsrHydration04.not_recovered)

/-- **api.hydrate.mismatch-recover** (sec-hydrate-requirements): When hydration fails because of a hydration
    mismatch (sec-hydration-mismatch), `hydrate` with `recover` not false MUST remove every child node of the
    target, including nodes that precede or follow the server output, and mount the ... -/
def api_hydrate_mismatch_recover : Req := .of "api.hydrate.mismatch-recover"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.trailing_total
    (And.intro @SvelteSSR.Pkg18SsrHydration04.Failed.srv_trailing
    (And.intro @SvelteSSR.Pkg18SsrHydration04.wrong_node
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovered
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovered_unmount
    @SvelteSSR.Pkg18SsrHydration04.ssr_trailing)))))

/-- **api.hydrate.recover-cleanup** (sec-hydrate-requirements): When `hydrate` recovers from a failed hydration by
    mounting the component (steps 8 and 9), the event listeners that the failed attempt added to the window,
    the document or the `body` element (with `svelte:window`, ... -/
def api_hydrate_recover_cleanup : Req := .of "api.hydrate.recover-cleanup"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovered
    (And.intro @SvelteSSR.Pkg18SsrHydration04.hydrate_failed
    (And.intro @SvelteSSR.Pkg18SsrHydration04.dispatch_eq
    (And.intro @SvelteSSR.Pkg18SsrHydration04.attempt_destroyed
    (And.intro @SvelteSSR.Pkg18SsrHydration04.gone_step
    (And.intro @SvelteSSR.Pkg00Front31.run_hydrate
    @SvelteSSR.Pkg00Front31.run_refused))))))

/-- **api.hydrate.mismatch-no-recover** (sec-hydrate-requirements): When hydration fails because of a hydration
    mismatch, `hydrate` with `recover: false` MUST throw a runtime error with code `hydration_failed`. -/
def api_hydrate_mismatch_no_recover : Req := .of "api.hydrate.mismatch-no-recover"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.trailing_total
    (And.intro @SvelteSSR.Pkg18SsrHydration04.Failed.srv_trailing
    (And.intro @SvelteSSR.Pkg18SsrHydration04.wrong_node
    (And.intro @SvelteSSR.Pkg18SsrHydration04.not_recovered
    @SvelteSSR.Pkg18SsrHydration04.ssr_trailing))))

/-- **api.hydrate.mismatch-async** (sec-hydrate-requirements): When a hydration mismatch is detected in content
    that is hydrated after an async expression or a top-level await has settled, when `hydrate` may already
    have returned, the runtime MUST emit `hydration_mismatch` and MUST replace ... -/
def api_hydrate_mismatch_async : Req := .of "api.hydrate.mismatch-async"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.settle_mismatch
    (And.intro @SvelteSSR.Pkg18SsrHydration04.good_task
    (And.intro @SvelteSSR.Pkg18SsrHydration04.claimTask_trailing
    (And.intro @SvelteSSR.Pkg18SsrHydration04.claimTask_wrong
    (And.intro @SvelteSSR.Pkg18SsrHydration04.create_ok
    (And.intro @SvelteSSR.Pkg18SsrHydration04.hydrate_good
    (And.intro @SvelteSSR.Pkg18SsrHydration04.settle_good
    @SvelteSSR.Pkg18SsrHydration04.settleAll_good)))))))

/-- **api.hydrate.user-exception** (sec-hydrate-requirements): When a user exception is thrown during hydration
    and is not handled by an error boundary, `hydrate` with `recover` not false MUST remove every child node
    of the target and mount the component as `mount` does; if mounting throws, ... -/
def api_hydrate_user_exception : Req := .of "api.hydrate.user-exception"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.Failed.srv_user
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovered
    (And.intro @SvelteSSR.Pkg18SsrHydration04.recovered_throws
    @SvelteSSR.Pkg18SsrHydration04.hydrateRoot_srv)))

/-- **api.hydrate.user-exception-no-recover** (sec-hydrate-requirements): When a user exception is thrown during
    hydration and is not handled by an error boundary, `hydrate` with `recover: false` MUST throw a runtime
    error with code `hydration_failed`. -/
def api_hydrate_user_exception_no_recover : Req := .of "api.hydrate.user-exception-no-recover"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.Failed.srv_user
    @SvelteSSR.Pkg18SsrHydration04.not_recovered)

/-- **api.hydrate.svelte-error** (sec-hydrate-requirements): When a Svelte runtime error is thrown during
    hydration and is not handled by an error boundary, `hydrate` MUST throw that error, whatever the value of
    `recover`, and MUST NOT mount the component again. -/
def api_hydrate_svelte_error : Req := .of "api.hydrate.svelte-error"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.svelte_error
    @SvelteSSR.Pkg18SsrHydration04.svelte_error_srv)

/-- **transition.intro.hydrate-option** (sec-transition-intro-option): `hydrate(component, options)` MUST behave
    in the same way, except that `options.intro` defaults to `false`: by default no intro plays for content
    created by hydration. -/
def transition_intro_hydrate_option : Req := .of "transition.intro.hydrate-option"
    (And.intro @SvelteRender.Pkg13Transitions08.hydrate_option
    (And.intro @SvelteRender.Pkg13Transitions08.start_intros
    @SvelteRender.Pkg13Transitions08.Reach.full))

/-- **hydrate.effects** (sec-hydration-repairs): After a successful hydration, effects, `onMount` callbacks,
    actions and attachments of the instance MUST run as after `mount`: not synchronously during `hydrate`, but
    at the next flush, and actions and attachments receive the ... -/
def hydrate_effects : Req := .of "hydrate.effects"
    (And.intro @SvelteSSR.Pkg18SsrHydration05.effects
    @SvelteSSR.Pkg18SsrHydration05.inst_cbs)

/-- **hydrate.mismatch.warning** (sec-hydration-mismatch): When hydration fails because of a hydration mismatch,
    the implementation MUST emit a runtime warning with code `hydration_mismatch`, in development mode and in
    production mode, before `hydrate` recovers or throws ... -/
def hydrate_mismatch_warning : Req := .of "hydrate.mismatch.warning"
    (And.intro @SvelteSSR.Pkg18SsrHydration04.mismatch_warning
    (And.intro @SvelteSSR.Pkg18SsrHydration04.no_mismatch_warning
    (And.intro @SvelteSSR.Pkg18SsrHydration04.inst_warn
    @SvelteSSR.Pkg18SsrHydration04.instL_warn)))

/-- **svelte-boundary.hydrate.failed-onerror** (sec-svelte-boundary-hydration): In that case, the `onerror`
    function of the boundary, if any, MUST be called once with value and the same reset function, unless the
    boundary is destroyed before that call, for example by `unmount` or because an enclosing ... -/
def svelte_boundary_hydrate_failed_onerror : Req := .of "svelte-boundary.hydrate.failed-onerror"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.failed_onerror
    (And.intro @SvelteSSR.Pkg16SpecialElements14.failed_onerror_or_destroyed
    (And.intro @SvelteSSR.Pkg16SpecialElements14.failed_onerror_once
    (And.intro @SvelteSSR.Pkg16SpecialElements14.claim_failed
    (And.intro @SvelteSSR.Pkg16SpecialElements14.at_asks
    (And.intro @SvelteSSR.Pkg16SpecialElements14.round_calls
    @SvelteSSR.Pkg16SpecialElements14.claim_tidy))))))

/-- **svelte-boundary.hydrate.mismatch** (sec-svelte-boundary-hydration): A hydration failure raised because of a
    hydration mismatch (sec-hydration-mismatch) while the content of a boundary is hydrated MUST NOT be
    handled by the boundary or by any enclosing boundary, even one that is able to handle ... -/
def svelte_boundary_hydrate_mismatch : Req := .of "svelte-boundary.hydrate.mismatch"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.mismatch
    (And.intro @SvelteSSR.Pkg16SpecialElements14.at_mis
    (And.intro @SvelteSSR.Pkg16SpecialElements14.mk_new
    (And.intro @SvelteSSR.Pkg16SpecialElements14.mk_quiet
    (And.intro @SvelteSSR.Pkg16SpecialElements14.user_exception
    (And.intro @SvelteSSR.Pkg16SpecialElements14.at_thr
    @SvelteSSR.Pkg16SpecialElements14.exception_handled))))))

/-- **renderer.server.hydrate** (sec-custom-renderer-hydration): When `hydrate` (sec-api-hydrate) hydrates DOM
    content that contains custom renderer components, the DOM content MUST be hydrated as usual, and each
    custom renderer component MUST be created, across a crossing ... -/
def renderer_server_hydrate : Req := .of "renderer.server.hydrate"
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Hydrate.hydrate_custom
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Hydrate.hydrate_opens
    (And.intro @SvelteElements.Pkg22CustomRenderers08.Hydrate.hyd_ok
    @SvelteElements.Pkg22CustomRenderers08.Hydrate.strip_plain)))

/-- **async.hydrate.resolved** (sec-async-hydration): Hydrating HTML produced by awaiting `render()` MUST reuse
    the server-rendered DOM for content that depends on async expressions: the existing elements are kept, and
    no hydration mismatch occurs, once the client-side async work ... -/
def async_hydrate_resolved : Req := .of "async.hydrate.resolved"
    (And.intro @SvelteSSR.Pkg08Async10.hydrate_resolved
    (And.intro @SvelteSSR.Pkg08Async10.hydrate_now
    (And.intro @SvelteSSR.Pkg08Async10.page_html
    (And.intro @SvelteSSR.Pkg08Async10.settles_le
    @SvelteSSR.Pkg08Async10.can_finish))))

/-- **async.hydrate.pending** (sec-async-hydration): When the server rendered the `pending` snippet of a boundary,
    hydration MUST hydrate that snippet, then create the boundary's content on the client and replace the
    `pending` snippet with it once its async work has settled. -/
def async_hydrate_pending : Req := .of "async.hydrate.pending"
    (And.intro @SvelteSSR.Pkg08Async10.hydrate_snippet
    (And.intro @SvelteSSR.Pkg08Async10.hydrate_pending
    @SvelteSSR.Pkg08Async10.can_finish))

/-- **batch.flushsync.applies** (sec-flush): `flushSync()` MUST synchronously flush every pending batch: when it
    returns, the DOM is updated and every effect affected by the pending writes has run. The exception is a
    call by a `user` effect while its batch commits ... -/
def batch_flushsync_applies : Req := .of "batch.flushsync.applies"
    (And.intro @SvelteReactivity.flush_consistent
    (And.intro @SvelteReactivity.no_lost_updates
    (And.intro @SvelteReactivity.XM.flush_returns_clean
    @SvelteRender.dom_after_flush)))

/-- **batch.flushsync.idle** (sec-flush): `flushSync()` with nothing pending MUST do nothing and return undefined. -/
def batch_flushsync_idle : Req := .of "batch.flushsync.idle"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushSync_idle
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushSync_nothing_scheduled
    @SvelteReactivity.Pkg07Reactivity01.flushNow_returns))

/-- **batch.flushsync.callback** (sec-flush): `flushSync(fn)` MUST first flush pending changes, then call fn, then
    flush the changes made by fn, and return the result of fn. -/
def batch_flushsync_callback : Req := .of "batch.flushsync.callback"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushSync_callback
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushSync_returns
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushNow_returns
    @SvelteReactivity.Pkg07Reactivity01.flushSync_first_throws)))

/-- **batch.flushsync.falsy-callback** (sec-flush): `flushSync(v)` where v is falsy (for example `null`, `0`, `''`
    or `false`) MUST behave as `flushSync()`: v is not called, and the result is undefined. -/
def batch_flushsync_falsy_callback : Req := .of "batch.flushsync.falsy-callback"
    @SvelteReactivity.Pkg07Reactivity01.flushSync_falsy

/-- **batch.flushsync.callback-throws** (sec-flush): If fn throws, `flushSync(fn)` MUST propagate the exception
    without flushing the changes that fn made. Those changes remain pending and MUST be flushed by a microtask
    flush, as if they had been made outside `flushSync`. -/
def batch_flushsync_callback_throws : Req := .of "batch.flushsync.callback-throws"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushSync_callback_throws
    @SvelteReactivity.Pkg07Reactivity01.batch_flushed)

/-- **batch.flushsync.nested** (sec-flush): `flushSync()` MAY be called while an effect runs (during a flush). It
    flushes the changes made so far, including those made by the running effect, and returns, with the
    exception that batch.flushsync.applies states for a call by ... -/
def batch_flushsync_nested : Req := .of "batch.flushsync.nested"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.nested_flush
    (And.intro @SvelteReactivity.Pkg07Reactivity01.nested_flush_applies
    (And.intro @SvelteReactivity.Pkg07Reactivity01.nested_flush_left
    @SvelteReactivity.Pkg07Reactivity01.calls_inv)))

/-- **batch.inv.flush-completeness** (sec-reactivity-invariant-batching): When `flushSync()` returns normally,
    every change pending at the call, every change made by its callback, and every change made by the effects
    that the flush ran has been applied: the DOM is updated and ... -/
def batch_inv_flush_completeness : Req := .of "batch.inv.flush-completeness"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushNow_applies
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushSync_callback
    (And.intro @SvelteReactivity.Pkg07Reactivity01.dirty_pending
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_after_flush
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_settles
    (And.intro @SvelteReactivity.Pkg07Reactivity01.settled_after_flush
    (And.intro @SvelteReactivity.Pkg07Reactivity01.settled_resolves
    (And.intro @SvelteReactivity.Pkg07Reactivity01.nested_flush
    (And.intro @SvelteRender.dom_after_flush
    (And.intro @SvelteReactivity.Pkg07Reactivity01.clean_values
    @SvelteReactivity.Pkg07Reactivity01.flushNow_values))))))))))

/-- **reactivity.inv.no-lost-updates** (sec-reactivity-invariant-no-lost-updates): When a flush completes, every
    live effect has last run with the current values of the signals that its last run read outside `untrack`:
    for each such signal, the value read equals the current value of the signal, where the ... -/
def reactivity_inv_no_lost_updates : Req := .of "reactivity.inv.no-lost-updates"
    (And.intro @SvelteReactivity.no_lost_updates
    (And.intro @SvelteReactivity.no_lost_updates_batch
    (And.intro @SvelteReactivity.XM.flush_returns_clean
    @SvelteReactivity.XM.no_lost_updates)))

/-- **reactivity.inv.termination** (sec-reactivity-invariant-termination): Every FlushBatch (sec-flushbatch) in
    which every function that it calls (effect functions, teardowns, deriveds) returns or throws MUST
    terminate. It completes with nothing pending, or, if effects keep invalidating each other or ... -/
def reactivity_inv_termination : Req := .of "reactivity.inv.termination"
    (And.intro @SvelteReactivity.Pkg07Reactivity04.flush_total
    (And.intro @SvelteReactivity.Pkg07Reactivity04.flush_outcome
    (And.intro @SvelteReactivity.Pkg07Reactivity04.flush_rounds
    (And.intro @SvelteReactivity.Pkg07Reactivity04.micro_ends
    (And.intro @SvelteReactivity.Pkg07Reactivity04.sync_ends
    (And.intro @SvelteReactivity.Pkg07Reactivity04.never_settles
    (And.intro @SvelteReactivity.Pkg07Reactivity04.limit_free
    (And.intro @SvelteReactivity.Pkg07Reactivity04.endless
    (And.intro @SvelteReactivity.Pkg07Reactivity04.Examples.renders_itself
    @SvelteReactivity.XM.flush_once_nested)))))))))

/-- **reactivity.inv.batching** (sec-reactivity-invariant-batching): A write MUST NOT run effects synchronously,
    except eager effects and, during the user effects of a flush, the block effects that the write invalidates
    (reactivity.set.schedules). All writes made between two flushes form one ... -/
def reactivity_inv_batching : Req := .of "reactivity.inv.batching"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.write_runs_nothing
    (And.intro @SvelteReactivity.Pkg07Reactivity01.burst_one_batch
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushNow_once
    (And.intro @SvelteReactivity.Pkg07Reactivity01.go_sval
    (And.intro @SvelteReactivity.Pkg07Reactivity01.flushNow_applies
    (And.intro @SvelteReactivity.Pkg07Reactivity01.batch_flushed
    (And.intro @SvelteReactivity.Pkg07Reactivity01.read_after_write
    (And.intro @SvelteReactivity.Pkg07Reactivity01.read_fresh
    (And.intro @SvelteReactivity.Once.flush_batch_once_final
    (And.intro @SvelteReactivity.Pkg07Reactivity01.clean_values
    @SvelteReactivity.Pkg07Reactivity01.flushNow_at_most_once))))))))))

/-- **reactivity.error.effect-no-boundary** (sec-reactivity-error-requirements): An exception thrown by the
    function of an effect that has no live error boundary among its ancestors, and that was not destroyed
    during that run, MUST propagate out of the operation that performed the flush (`flushSync()`, ... -/
def reactivity_error_effect_no_boundary : Req := .of "reactivity.error.effect-no-boundary"
    (And.intro @SvelteReactivity.Pkg07Reactivity04.effect_no_boundary
    @SvelteReactivity.Pkg07Reactivity04.noLive_of)

/-- **reactivity.error.effect-no-boundary-ends-flush** (sec-reactivity-error-requirements): When such an exception,
    or `effect_update_depth_exceeded`, propagates out of a flush, the flush MUST end (sec-flushbatch): the effects of the batch
    that have not run yet (for example the user effects after the failing one) MUST NOT run in that flush, nor in a later ... -/
def reactivity_error_effect_no_boundary_ends_flush : Req := .of "reactivity.error.effect-no-boundary-ends-flush"
    (And.intro @SvelteReactivity.Pkg07Reactivity04.effect_no_boundary
    (And.intro @SvelteReactivity.Pkg07Reactivity04.idle_flush
    (And.intro @SvelteReactivity.Pkg07Reactivity04.next_scheduled
    (And.intro @SvelteReactivity.Pkg07Reactivity04.reruns
    (And.intro @SvelteReactivity.Pkg07Reactivity04.reruns_derived
    (And.intro @SvelteReactivity.Pkg07Reactivity04.failed_reads
    (And.intro @SvelteReactivity.Pkg07Reactivity04.write_in_flush
    (And.intro @SvelteReactivity.Pkg07Reactivity04.failed_current
    (And.intro @SvelteReactivity.Pkg07Reactivity14.change_runs
    (And.intro @SvelteReactivity.Pkg07Reactivity14.write_runs
    (And.intro @SvelteSSR.Pkg00Front24.throw_flush
    (And.intro @SvelteSSR.Pkg00Front24.throw_rest
    (And.intro @SvelteSSR.Pkg00Front24.throw_wake
    @SvelteSSR.Pkg00Front24.quit_eff)))))))))))))

/-- **batch.depth-exceeded** (sec-reactivity-update-depth): If effects keep invalidating each other or themselves,
    the implementation MUST end the flush by throwing a runtime error with code `effect_update_depth_exceeded`
    (passed to an error boundary as specified below, otherwise thrown ... -/
def batch_depth_exceeded : Req := .of "batch.depth-exceeded"
    (And.intro @SvelteReactivity.Pkg07Reactivity04.never_settles
    (And.intro @SvelteReactivity.Pkg07Reactivity04.depth_thrown
    (And.intro @SvelteReactivity.Pkg07Reactivity04.flush_total
    (And.intro @SvelteReactivity.Pkg07Reactivity04.depth_hard
    (And.intro @SvelteReactivity.Pkg07Reactivity04.depth_unhandled
    @SvelteReactivity.Pkg07Reactivity04.up_err)))))

/-- **tick.applies-pending** (sec-tick): The promise returned by `tick()` MUST resolve to undefined after all
    changes pending at the time of the call have been flushed. If the flush that `tick()` performs (step 2 of
    Tick) throws, the promise MUST be rejected with the ... -/
def tick_applies_pending : Req := .of "tick.applies-pending"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_after_flush
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_settles
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_idle_async
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_resolves
    @SvelteReactivity.Pkg07Reactivity01.clean_values))))

/-- **tick.idle** (sec-tick): `tick()` MUST return a promise even when nothing is pending; the promise resolves. -/
def tick_idle : Req := .of "tick.idle"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_idle
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_idle_async
    (And.intro @SvelteReactivity.Pkg07Reactivity01.tick_after_flush
    @SvelteReactivity.Pkg07Reactivity01.tick_resolves)))

/-- **batch.settled** (sec-settled): The promise returned by `settled()` MUST resolve (to undefined) once the
    current batch has been flushed and its effects have run (and, in experimental async mode, once its async
    work has resolved, sec-async). If an exception ends ... -/
def batch_settled : Req := .of "batch.settled"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.settled_after_flush
    (And.intro @SvelteReactivity.Pkg07Reactivity01.settled_resolves
    (And.intro @SvelteReactivity.Pkg07Reactivity01.settled_by_microtask
    (And.intro @SvelteReactivity.Pkg07Reactivity01.round_visits
    (And.intro @SvelteAsync.Full.Conn.int_settled_resolves
    (And.intro @SvelteAsync.Full.Conn.int_settled_waits
    @SvelteReactivity.Pkg07Reactivity01.settled_resolves_undefined))))))

/-- **batch.settled-idle** (sec-settled): If no batch exists, `settled()` creates one (which is flushed by a
    microtask flush with nothing to do), so the promise resolves. -/
def batch_settled_idle : Req := .of "batch.settled-idle"
    @SvelteAsync.Full.Conn.int_settled_idle

/-- **async.settled.resolves** (sec-async-settled): On the client, the promise returned by `settled()` MUST
    resolve after the batch that is current when `settled()` is called (a new batch if none is) has been
    committed, that is after all the async work caused by its changes has ... -/
def async_settled_resolves : Req := .of "async.settled.resolves"
    (And.intro @SvelteAsync.Full.Conn.int_settled_resolves
    (And.intro @SvelteAsync.Full.Conn.int_settled_waits
    @SvelteAsync.Full.full_effect_pending_zero))

/-- **async.settled.merged** (sec-async-settled): When a batch is merged into an earlier batch (sec-mergebatch),
    the promises returned by `settled()` for the merged batch MUST resolve when the earlier batch is
    committed. -/
def async_settled_merged : Req := .of "async.settled.merged"
    (And.intro @SvelteAsync.Full.Conn.int_settled_merged
    @SvelteAsync.Full.Conn.int_settled_waits)

/-- **async.settled.idle** (sec-async-settled): If no state has been changed and no work is pending, the promise
    returned by `settled()` MUST still resolve. -/
def async_settled_idle : Req := .of "async.settled.idle"
    @SvelteAsync.Full.Conn.int_settled_idle

/-- **untrack.reads** (sec-untrack): Reads made while fn runs MUST NOT record dependencies, including reads of
    deriveds (which are still evaluated if needed, sec-updatederived). -/
def untrack_reads : Req := .of "untrack.reads"
    (And.intro @SvelteReactivity.Pkg07Reactivity08.no_reaction
    (And.intro @SvelteReactivity.Pkg07Reactivity08.dependency_origin
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untracked_records_nothing
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untracked_places
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untracked_derived
    @SvelteReactivity.Pkg07Reactivity08.evaluation_deps)))))

/-- **untrack.returns** (sec-untrack): `untrack(fn)` MUST call fn exactly once, with no arguments, and return its
    result. -/
def untrack_returns : Req := .of "untrack.returns"
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untrack_once
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untrack_result
    @SvelteReactivity.Pkg07Reactivity08.stateExt_untrack))

/-- **untrack.nested** (sec-untrack): Calls of `untrack` nest: when an inner call returns, reads are still
    untracked until the outermost call returns; after that, reads are tracked again. -/
def untrack_nested : Req := .of "untrack.nested"
    (And.intro @SvelteReactivity.Pkg07Reactivity08.nested_inner
    (And.intro @SvelteReactivity.Pkg07Reactivity08.nested_log
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untrack_restores
    @SvelteReactivity.Pkg07Reactivity08.stateExt_nested)))

/-- **untrack.throws** (sec-untrack): If fn throws, `untrack` MUST propagate the exception after restoring the
    previous tracking state. -/
def untrack_throws : Req := .of "untrack.throws"
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untrack_once
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untrack_result
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untrack_restores
    (And.intro @SvelteReactivity.Pkg07Reactivity08.stateExt_untrack
    @SvelteReactivity.Pkg07Reactivity08.stateExt_nested))))

/-- **untrack.inv.untracked** (sec-reactivity-invariant-batching): Reads made inside `untrack(fn)`, or while no
    reaction runs (event handlers, timers, code after an `await` outside a reaction's run, the top level of a
    script, the functions of branch and root effects, teardowns), MUST NOT become ... -/
def untrack_inv_untracked : Req := .of "untrack.inv.untracked"
    (And.intro @SvelteReactivity.Pkg07Reactivity08.dependency_origin
    (And.intro @SvelteReactivity.Pkg07Reactivity08.no_reaction
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untracked_inv
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untracked_inv_derived
    (And.intro @SvelteReactivity.Pkg07Reactivity08.write_reaches_iff
    (And.intro @SvelteReactivity.Pkg07Reactivity08.callback_no_rerun
    (And.intro @SvelteReactivity.Pkg07Reactivity08.untracked_derived
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.fresh_not_run
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.not_dependency
    (And.intro @SvelteReactivity.getU_ok
    @SvelteReactivity.XM.consistency))))))))))

/-- **derived.deps.untrack** (sec-evaluatederived): Values read inside `Untrack(fn)` (the `untrack` function of
    the `svelte` module) during the evaluation of a derived MUST NOT be dependencies of the derived. -/
def derived_deps_untrack : Req := .of "derived.deps.untrack"
    (And.intro @SvelteReactivity.XM.untracked_not_dep
    (And.intro @SvelteReactivity.XM.write_keeps
    @SvelteReactivity.Values.DSys.untrack_read_not_dep))

/-- **state.unsafe-mutation.untrack** (sec-state-unsafe-mutation): Assigning a state variable, or assigning or
    deleting a property of a state proxy, inside `untrack(fn)` called during the evaluation of a derived or of
    a template expression MUST NOT throw `state_unsafe_mutation`. -/
def state_unsafe_mutation_untrack : Req := .of "state.unsafe-mutation.untrack"
    (And.intro @SvelteReactivity.Pkg04State06.untrack_ok
    (And.intro @SvelteReactivity.Pkg04State06.untrack_restores
    @SvelteReactivity.Pkg04State06.untrack_write_ok))

/-- **reactivity.set.unsafe-mutation.untracked** (sec-checkmutation): A write made inside `untrack` while a
    derived runs MUST NOT throw `state_unsafe_mutation`. -/
def reactivity_set_unsafe_mutation_untracked : Req := .of "reactivity.set.unsafe-mutation.untracked"
    (And.intro @SvelteReactivity.Pkg07Reactivity09.untracked_passes
    (And.intro @SvelteReactivity.Pkg07Reactivity09.untracked_block_passes
    (And.intro @SvelteReactivity.Pkg07Reactivity09.check_iff
    (And.intro @SvelteReactivity.Pkg04State06.untrack_write_ok
    @SvelteReactivity.StateExt.untrack_write))))

/-- **reactivity.get.tracks** (sec-adddependency): A read of a signal while a reaction runs, outside `untrack`,
    MUST make the signal a dependency of the reaction: when the signal changes, the reaction is invalidated. A
    change to a signal that the reaction did not read MUST NOT ... -/
def reactivity_get_tracks : Req := .of "reactivity.get.tracks"
    (And.intro @SvelteReactivity.Pkg07Reactivity06.get_tracks
    (And.intro @SvelteReactivity.Pkg07Reactivity06.get_tracks_derived
    (And.intro @SvelteReactivity.Pkg07Reactivity06.write_exact
    (And.intro @SvelteReactivity.Pkg07Reactivity06.run_reads
    (And.intro @SvelteReactivity.Pkg07Reactivity06.setR_eq
    (And.intro @SvelteReactivity.Pkg07Reactivity06.reachable_core
    (And.intro @SvelteReactivity.Pkg07Reactivity06.write_reaches
    (And.intro @SvelteReactivity.Pkg07Reactivity06.Met.linked
    (And.intro @SvelteReactivity.Pkg07Reactivity06.ext_write_tracks
    @SvelteReactivity.Pkg07Reactivity06.derived_deps_ext)))))))))

/-- **lifecycle.during-init** (sec-lifecycle-requirements): `onMount` and `onDestroy` MUST be callable during the
    initialization of a component instance, directly or through functions of other modules; they apply to the
    instance being initialized. The initialization includes the ... -/
def lifecycle_during_init : Req := .of "lifecycle.during-init"
    (And.intro @SvelteRender.Pkg15Components07.during_init
    (And.intro @SvelteRender.Pkg15Components07.call_act
    (And.intro @SvelteRender.Pkg15Components07.hook_runs
    (And.intro @SvelteRender.Pkg15Components07.teardown_registered
    (And.intro @SvelteRender.Pkg15Components07.destroyed_with
    (And.intro @SvelteRender.Pkg15Components07.tears_run
    (And.intro @SvelteRender.Pkg15Components07.during_init_anywhere
    @SvelteRender.Pkg15Components07.hook_in_reaction)))))))

/-- **lifecycle.outside** (sec-lifecycle-requirements): `onMount`, `onDestroy`, `beforeUpdate` and `afterUpdate`
    MUST throw a runtime error with code `lifecycle_outside_component` when there is no current component
    context (for example when called in an event handler). -/
def lifecycle_outside : Req := .of "lifecycle.outside"
    (And.intro @SvelteRender.Pkg15Components07.lifecycle_outside
    (And.intro @SvelteRender.Pkg15Components07.handler_act
    (And.intro @SvelteRender.Pkg15Components07.call_act
    (And.intro @SvelteRender.Pkg15Components07.lifecycle_inside
    @SvelteRender.Pkg15Components07.current))))

/-- **lifecycle.onmount.timing** (sec-lifecycle-requirements): An `onMount` callback MUST run after the instance
    has been initialized and its DOM nodes have been inserted in the document, in the flush that follows the
    instantiation (not synchronously during `mount`, ... -/
def lifecycle_onmount_timing : Req := .of "lifecycle.onmount.timing"
    (And.intro @SvelteRender.Pkg15Components08.onMount_runs
    (And.intro @SvelteRender.Pkg15Components08.callback_in_document
    (And.intro @SvelteRender.Pkg15Components08.only_flush_runs
    (And.intro @SvelteRender.Pkg15Components08.mount_defers
    @SvelteRender.Pkg15Components08.nodes_together))))

/-- **lifecycle.onmount.order** (sec-lifecycle-requirements): The `onMount` callbacks of child instances MUST run
    before those of their parent; those of sibling instances run in document order. -/
def lifecycle_onmount_order : Req := .of "lifecycle.onmount.order"
    (And.intro @SvelteRender.Comp.mount_runs_order
    (And.intro @SvelteRender.Link.machine_mount_order
    @SvelteRender.Upd.machine_flush_order))

/-- **lifecycle.onmount.effect** (sec-lifecycle-requirements): Within an instance, `onMount` callbacks and
    top-level `$effect` callbacks MUST run in the order in which they were registered. -/
def lifecycle_onmount_effect : Req := .of "lifecycle.onmount.effect"
    (And.intro @SvelteRender.Comp.mount_runs_order
    @SvelteRender.Upd.machine_flush_order)

/-- **lifecycle.onmount.untracked** (sec-lifecycle-requirements): An `onMount` callback MUST run exactly once per
    instance, or not at all if the instance is destroyed before the flush that would run it
    (lifecycle.onmount.timing): signals read by it are not tracked, so later changes of state do ... -/
def lifecycle_onmount_untracked : Req := .of "lifecycle.onmount.untracked"
    (And.intro @SvelteRender.Pkg15Components08.onMount_once
    (And.intro @SvelteRender.Pkg15Components08.onMount_stays
    (And.intro @SvelteRender.Pkg15Components08.never_called
    (And.intro @SvelteRender.Pkg15Components08.destroyed_before_flush
    @SvelteRender.Pkg15Components08.not_run_not_cleaned))))

/-- **lifecycle.onmount.cleanup** (sec-lifecycle-requirements): If an `onMount` callback returns a function
    synchronously, that function MUST be called when the instance is destroyed. Any other return value,
    including a promise returned by an async function, is ignored. -/
def lifecycle_onmount_cleanup : Req := .of "lifecycle.onmount.cleanup"
    (And.intro @SvelteRender.Pkg15Components08.onMount_cleanup
    @SvelteRender.Pkg15Components08.cleans_eq)

/-- **component.instance.effects-order** (sec-instantiatecomponent): The top-level `$effect` callbacks (and
    `onMount` callbacks) of a child instance MUST run, in the first flush after the instantiation, before
    those of its parent; those of sibling instances run in document order. -/
def component_instance_effects_order : Req := .of "component.instance.effects-order"
    (And.intro @SvelteRender.Comp.mount_runs_order
    (And.intro @SvelteRender.Link.machine_mount_order
    @SvelteRender.Upd.machine_flush_order))

/-- **legacy.lifecycle.order** (sec-legacy-lifecycle-client): At initialization the order MUST be: the instance
    script, the reactive statements, the `beforeUpdate` callbacks (synchronously, during instantiation), then,
    at the next flush, the `onMount` callbacks and the `afterUpdate` ... -/
def legacy_lifecycle_order : Req := .of "legacy.lifecycle.order"
    @SvelteLegacy.LegacyFull.tree_init

/-- **legacy.lifecycle.nesting** (sec-legacy-lifecycle-client): For a legacy parent with a legacy child, at
    initialization the order MUST be: the parent's reactive statements and `beforeUpdate` callbacks; the
    child's instance script, reactive statements and `beforeUpdate` callbacks; then, at ... -/
def legacy_lifecycle_nesting : Req := .of "legacy.lifecycle.nesting"
    (And.intro @SvelteLegacy.LegacyFull.tree_init
    (And.intro @SvelteLegacy.LegacyFull.nesting_child
    (And.intro @SvelteLegacy.LegacyFull.nesting_parent_child
    @SvelteLegacy.LegacyFull.tree_batch)))

/-- **renderer.construct.effects** (sec-custom-renderer-constructs): Effects, `$effect.pre`, `onMount`,
    `onDestroy` and teardown functions MUST run in the same order as in a DOM component. -/
def renderer_construct_effects : Req := .of "renderer.construct.effects"
    (And.intro @SvelteElements.Pkg22CustomRenderers10.program_as_dom
    (And.intro @SvelteElements.Pkg22CustomRenderers10.console_as_dom
    (And.intro @SvelteElements.Pkg22CustomRenderers10.effects_run
    @SvelteElements.Pkg22CustomRenderers10.enter_ok)))

/-- **lifecycle.ondestroy** (sec-lifecycle-requirements): An `onDestroy` callback MUST be called once, when the
    instance is destroyed, if the flush that first runs the `onMount` callbacks and `$effect`s of the instance
    has taken place. If the instance is destroyed before that flush, the ... -/
def lifecycle_ondestroy : Req := .of "lifecycle.ondestroy"
    (And.intro @SvelteRender.Pkg15Components08.onDestroy_once
    (And.intro @SvelteRender.Pkg15Components08.never_called
    (And.intro @SvelteRender.Pkg15Components08.destroyed_before_flush
    (And.intro @SvelteRender.Pkg15Components08.cleans_eq
    @SvelteRender.Pkg15Components08.not_run_not_cleaned))))

/-- **lifecycle.ondestroy.order** (sec-lifecycle-requirements): When an instance is destroyed, the destruction
    callbacks of its descendants MUST run before its own; those of sibling instances run in document order;
    within an instance, `onDestroy` callbacks and functions returned by `onMount` ... -/
def lifecycle_ondestroy_order : Req := .of "lifecycle.ondestroy.order"
    (And.intro @SvelteRender.Comp.unmount_order
    (And.intro @SvelteRender.Comp.slot_switch
    (And.intro @SvelteRender.Upd.machine_unmount_spec
    @SvelteRender.Upd.machine_flush_teardowns_d1)))

/-- **lifecycle.ondestroy.after-removal** (sec-lifecycle-requirements): When an instance is destroyed without an
    outro (or after its outros have finished), its DOM nodes MUST be removed from the document before its
    `onMount` cleanups and `onDestroy` callbacks run: destroying an effect removes its DOM ... -/
def lifecycle_ondestroy_after_removal : Req := .of "lifecycle.ondestroy.after-removal"
    (And.intro @SvelteRender.Pkg15Components08.called_after_removal
    (And.intro @SvelteRender.Pkg15Components08.destroy_order
    @SvelteRender.Pkg15Components08.cleans_eq))

/-- **bind.this.destroy-timing** (sec-bindthis): When the bound element is destroyed together with an ancestor
    block or component, the null of bind.this.destroy MUST be assigned during the teardown of the outermost
    ancestor effect that is being destroyed (stopping at the effect ... -/
def bind_this_destroy_timing : Req := .of "bind.this.destroy-timing"
    (And.intro @SvelteRender.Pkg11Bindings08.null_timing
    (And.intro @SvelteRender.Pkg11Bindings08.update_placed
    (And.intro @SvelteRender.Pkg11Bindings08.destroyTop_under
    (And.intro @SvelteRender.Pkg11Bindings08.destroyF_teardowns
    (And.intro @SvelteRender.Pkg11Bindings08.flush_nullLast
    (And.intro @SvelteRender.Pkg11Bindings08.teardown_sees_element
    (And.intro @SvelteRender.Pkg11Bindings08.null_order
    @SvelteRender.Pkg11Bindings08.destroyF_order)))))))

/-- **transition.outro.teardown-view** (sec-outros-requirements): When content is destroyed outside a flush
    because its outros have finished, its teardown functions (including those of `$effect` and `onDestroy`)
    MUST see each source written by the batch whose flush started the removal with the ... -/
def transition_outro_teardown_view : Req := .of "transition.outro.teardown-view"
    (And.intro @SvelteRender.Pkg13Transitions09.teardown_view
    (And.intro @SvelteRender.Pkg13Transitions09.teardown_view_flush
    (And.intro @SvelteRender.Pkg13Transitions09.teardown_view_only
    (And.intro @SvelteRender.Pkg13Transitions09.teardown_flush_only
    @SvelteRender.Pkg13Transitions09.teardown_flush_group))))

/-- **context.get** (sec-context-requirements): `getContext(key)` MUST return the value set under *key* by the
    nearest component (the current instance itself or an ancestor) that set it, at any depth. -/
def context_get : Req := .of "context.get"
    (And.intro @SvelteRender.Comp.mount_read
    (And.intro @SvelteRender.Comp.cget_applySets
    (And.intro @SvelteRender.Comp.inst_read
    (And.intro @SvelteRender.Integ.xmount_read
    (And.intro @SvelteRender.Upd.machine_flush_reads
    @SvelteRender.Integ.mount_flush_log)))))

/-- **context.get.missing** (sec-context-requirements): `getContext(key)` MUST return undefined when no such
    component set *key*. -/
def context_get_missing : Req := .of "context.get.missing"
    (And.intro @SvelteRender.Comp.mount_read
    (And.intro @SvelteRender.Comp.cget_applySets_unset
    (And.intro @SvelteRender.Upd.machine_flush_reads
    @SvelteRender.Integ.mount_flush_log)))

/-- **context.get.nearest** (sec-context-requirements): When several ancestors set the same key, the value set by
    the closest one MUST be returned. -/
def context_get_nearest : Req := .of "context.get.nearest"
    (And.intro @SvelteRender.Comp.mount_read
    (And.intro @SvelteRender.Comp.cget_nearest
    @SvelteRender.Upd.machine_flush_reads))

/-- **context.set** (sec-context-requirements): `setContext(key, value)` called during the initialization of a
    component instance MUST make *value* available under *key* to `getContext` calls of that instance and of
    all instances created below it. -/
def context_set : Req := .of "context.set"
    (And.intro @SvelteRender.Comp.mount_read
    (And.intro @SvelteRender.Comp.cget_applySets
    (And.intro @SvelteRender.Integ.xmount_read
    (And.intro @SvelteRender.Upd.machine_flush_reads
    @SvelteRender.Integ.mount_flush_log))))

/-- **context.set.own-component** (sec-context-requirements): A `setContext` call in a component MUST be visible
    to the `getContext` calls of the same component that run after it, and not to those that ran before it
    (which see the ancestors' value). -/
def context_set_own_component : Req := .of "context.set.own-component"
    (And.intro @SvelteRender.Comp.runScript_read
    (And.intro @SvelteRender.Comp.mount_read
    (And.intro @SvelteRender.Integ.get_after_set
    @SvelteRender.Integ.mount_flush_log)))

/-- **context.set.no-effect-on-ancestors** (sec-context-requirements): Context set by a component MUST NOT be
    visible to its parent, its ancestors or its siblings and their descendants. -/
def context_set_no_effect_on_ancestors : Req := .of "context.set.no-effect-on-ancestors"
    (And.intro @SvelteRender.Comp.mount_read
    (And.intro @SvelteRender.Integ.xmount_read
    (And.intro @SvelteRender.Upd.machine_store
    @SvelteRender.Upd.machine_flush_reads)))

/-- **context.key** (sec-context-requirements): Keys MAY be any ECMAScript value and MUST be compared with
    SameValueZero, as by a Map: objects by identity, `1` and `"1"` are different keys, `NaN` is equal to
    `NaN`. -/
def context_key : Req := .of "context.key"
    (And.intro @SvelteRender.Pkg15Components06.svz_iff
    (And.intro @SvelteRender.Pkg15Components06.svz_num
    (And.intro @SvelteRender.Pkg15Components06.svz_types
    (And.intro @SvelteRender.Pkg15Components06.read_after_set
    (And.intro @SvelteRender.Pkg15Components06.same_key
    (And.intro @SvelteRender.Pkg15Components06.read_nearest
    @SvelteRender.Pkg15Components06.all_entries))))))

/-- **context.parent.render-tree** (sec-context-requirements): The ancestors of an instance for the purpose of
    context MUST be the instances that were being initialized (or whose reactions were running) when it was
    created: a component rendered by a snippet passed to another component sees ... -/
def context_parent_render_tree : Req := .of "context.parent.render-tree"
    (And.intro @SvelteRender.Integ.xev_expand
    (And.intro @SvelteRender.Integ.xmount_read
    @SvelteRender.Upd.machine_flush_reads))

/-- **context.snippet-content** (sec-context-requirements): A `getContext` call in an expression of a snippet,
    including the content of a component element passed as its `children` snippet, MUST read the context of
    the component that renders the snippet, not the context of the component ... -/
def context_snippet_content : Req := .of "context.snippet-content"
    (And.intro @SvelteRender.Pkg15Components07.snippet_content
    (And.intro @SvelteRender.Pkg15Components07.snippet_expression
    (And.intro @SvelteRender.Pkg15Components07.render_snippet
    (And.intro @SvelteRender.Pkg15Components07.current
    @SvelteRender.Pkg15Components07.snippet_read))))

/-- **context.in-reaction** (sec-context-requirements): The context functions that read context MUST also work
    when called by a derived or an effect of a component, including when it runs again after the
    initialization: they use the component context of that derived or effect. -/
def context_in_reaction : Req := .of "context.in-reaction"
    (And.intro @SvelteRender.Pkg15Components07.reaction_context
    (And.intro @SvelteRender.Pkg15Components07.in_reaction
    (And.intro @SvelteRender.Pkg15Components07.in_reaction_map
    (And.intro @SvelteRender.Pkg15Components07.current
    (And.intro @SvelteRender.Pkg15Components07.grow_later
    (And.intro @SvelteRender.Pkg15Components07.effect_context
    (And.intro @SvelteRender.Pkg15Components07.derived_context
    (And.intro @SvelteRender.Pkg15Components07.reaction_reads
    @SvelteRender.Pkg15Components07.during_init_anywhere))))))))

/-- **context.outside** (sec-context-requirements): `setContext`, `getContext`, `hasContext` and `getAllContexts`
    MUST throw a runtime error with code `lifecycle_outside_component` when there is no current component
    context (for example in an event handler, a timer callback or ... -/
def context_outside : Req := .of "context.outside"
    (And.intro @SvelteRender.Integ.handlers_throw
    @SvelteRender.Integ.mountW_cur)

/-- **derived.component-context** (sec-initializederiveddeclarator): The derived function of a derived created
    during the initialization of a component MUST be called with the context of that component as the current
    component context, whenever the derived is evaluated: `getContext` in the derived ... -/
def derived_component_context : Req := .of "derived.component-context"
    (And.intro @SvelteRender.Pkg05DerivedEffects08.derived_start
    (And.intro @SvelteRender.Pkg05DerivedEffects08.derived_context
    (And.intro @SvelteRender.Pkg05DerivedEffects08.derived_first_read
    (And.intro @SvelteRender.Pkg05DerivedEffects08.Creates.of_init
    @SvelteRender.Pkg05DerivedEffects08.Creates.of_reaction))))

/-- **async.script.context-restored** (sec-runscriptsteps): `getContext` (and the other context functions that
    read context) MUST work after a top-level await. Context set with `setContext` before the first top-level
    await MUST be visible to child components. -/
def async_script_context_restored : Req := .of "async.script.context-restored"
    (And.intro @SvelteAsync.Pkg08Async08.get_context
    (And.intro @SvelteAsync.Pkg08Async08.context_found
    @SvelteAsync.Pkg08Async08.set_context_before))

/-- **decl.await.context** (sec-evaluatedeclarationtag): With `experimental.async`, the component context and the
    owning effect MUST be restored after each suspending await of a declaration tag, so that the declarators
    that follow in the same tag are evaluated as during synchronous ... -/
def decl_await_context : Req := .of "decl.await.context"
    (And.intro @SvelteAsync.Pkg10TemplateTags12.context_restored
    (And.intro @SvelteAsync.Pkg10TemplateTags12.owner_restored
    (And.intro @SvelteAsync.Pkg10TemplateTags12.no_context_error
    (And.intro @SvelteAsync.Pkg10TemplateTags12.goes_on
    @SvelteAsync.Pkg10TemplateTags12.goes_on_ordered))))

/-- **context.set.returns** (sec-context-requirements): `setContext` MUST return its second argument. -/
def context_set_returns : Req := .of "context.set.returns"
    (And.intro @SvelteRender.Pkg15Components06.set_returns
    (And.intro @SvelteRender.Pkg15Components06.set_only
    @SvelteRender.Pkg15Components06.create_set))

/-- **context.set.after-init** (sec-context-requirements): When the component calling `setContext` is compiled in
    experimental async mode (so that async mode is enabled), `setContext` called after the synchronous
    initialization of the instance (in an effect, or after a top-level `await`, ... -/
def context_set_after_init : Req := .of "context.set.after-init"
    (And.intro @SvelteRender.Pkg15Components07.set_async
    (And.intro @SvelteRender.Pkg15Components07.set_after_init
    (And.intro @SvelteRender.Pkg15Components07.set_during_init
    (And.intro @SvelteRender.Pkg15Components07.set_sync
    (And.intro @SvelteRender.Pkg15Components07.set_outside
    (And.intro @SvelteRender.Pkg15Components07.running_plain
    @SvelteRender.Pkg15Components07.initialized))))))

/-- **async.script.set-context** (sec-runscriptsteps): Calling `setContext` after a top-level await of the
    instance script, on the client or on the server, MUST throw a runtime error with code
    `set_context_after_init`. (On the client, an error thrown by a step propagates as specified ... -/
def async_script_set_context : Req := .of "async.script.set-context"
    (And.intro @SvelteAsync.Pkg08Async08.set_context_throws
    (And.intro @SvelteAsync.Pkg08Async08.set_context_reported
    @SvelteAsync.Pkg08Async08.set_context_before))

/-- **context.has** (sec-context-requirements): `hasContext(key)` MUST return true if and only if the current
    instance or an ancestor set *key*, even if the value set was undefined. -/
def context_has : Req := .of "context.has"
    (And.intro @SvelteRender.Comp.mount_read
    (And.intro @SvelteRender.Comp.has_applySets
    (And.intro @SvelteRender.Upd.machine_flush_reads
    @SvelteRender.Integ.mount_flush_log)))

/-- **context.all** (sec-context-requirements): `getAllContexts()` MUST return a Map whose entries are all the
    entries visible to the current instance: those inherited from ancestors, in the order in which they were
    first set, followed by the keys first set by the instance ... -/
def context_all : Req := .of "context.all"
    (And.intro @SvelteRender.Pkg15Components06.all_entries
    (And.intro @SvelteRender.Pkg15Components06.all_order
    (And.intro @SvelteRender.Pkg15Components06.all_inherited_first
    @SvelteRender.Pkg15Components06.inv_run)))

/-- **context.create** (sec-context-requirements): `createContext()` MUST return an Array of three functions
    `[get, set, has]` that use a key that is distinct from the key of every other call of `createContext` and
    from every value that user code can obtain without reading it ... -/
def context_create : Req := .of "context.create"
    (And.intro @SvelteRender.Pkg15Components06.create_result
    (And.intro @SvelteRender.Pkg15Components06.elements
    (And.intro @SvelteRender.Pkg15Components06.create_fresh
    (And.intro @SvelteRender.Pkg15Components06.create_distinct
    (And.intro @SvelteRender.Pkg15Components06.created_persists
    @SvelteRender.Pkg15Components06.key_secret)))))

/-- **context.create.key** (sec-context-requirements): Two calls of `createContext` MUST use different keys:
    setting the context of one does not set the context of the other. -/
def context_create_key : Req := .of "context.create.key"
    (And.intro @SvelteRender.Comp.createMany_nodup
    @SvelteRender.Comp.ctxGet_set_other)

/-- **context.create.set** (sec-context-requirements): `set(value)` MUST behave as `setContext(key, value)` and
    return *value*. -/
def context_create_set : Req := .of "context.create.set"
    (And.intro @SvelteRender.Pkg15Components06.create_set
    (And.intro @SvelteRender.Pkg15Components06.elements
    @SvelteRender.Pkg15Components06.created_persists))

/-- **context.create.get** (sec-context-requirements): `get()` MUST return the value of the nearest component that
    set the key, as `getContext(key)` does. -/
def context_create_get : Req := .of "context.create.get"
    (And.intro @SvelteRender.Pkg15Components06.create_get
    (And.intro @SvelteRender.Pkg15Components06.elements
    (And.intro @SvelteRender.Pkg15Components06.created_persists
    @SvelteRender.Pkg15Components06.nearest_set)))

/-- **context.create.has** (sec-context-requirements): `has()` MUST behave as `hasContext(key)`. -/
def context_create_has : Req := .of "context.create.has"
    (And.intro @SvelteRender.Pkg15Components06.create_has
    (And.intro @SvelteRender.Pkg15Components06.elements
    @SvelteRender.Pkg15Components06.created_persists))

/-- **context.create.missing** (sec-context-requirements): `get()` MUST throw a runtime error with code
    `missing_context` when no component (the current one or an ancestor) has set the key. -/
def context_create_missing : Req := .of "context.create.missing"
    (And.intro @SvelteRender.Pkg15Components06.create_missing
    (And.intro @SvelteRender.Pkg15Components06.elements
    @SvelteRender.Pkg15Components06.created_persists))

/-- **snippet.raw.render** (sec-renderrawsnippet): Rendering a raw snippet MUST insert the element produced by the
    String that `render` returns (after trimming white space). -/
def snippet_raw_render : Req := .of "snippet.raw.render"
    (And.intro @SvelteSSR.Pkg10TemplateTags10.raw_tag
    (And.intro @SvelteSSR.Pkg10TemplateTags10.raw_inserted
    (And.intro @SvelteSSR.Pkg10TemplateTags10.frag_shows
    (And.intro @SvelteSSR.Pkg10TemplateTags10.mounted_now
    (And.intro @SvelteSSR.Pkg10TemplateTags10.flushed_now
    (And.intro @SvelteSSR.Pkg10TemplateTags10.mounted_tag
    @SvelteSSR.Pkg10TemplateTags10.flushed_tag))))))

/-- **snippet.raw.getters** (sec-renderrawsnippet): The function passed to `createRawSnippet` MUST receive exactly
    one function per argument of the render tag (no function is passed for a parameter that has no argument);
    calling it returns the current value of the argument ... -/
def snippet_raw_getters : Req := .of "snippet.raw.getters"
    (And.intro @SvelteSSR.Pkg10TemplateTags10.raw_getters
    (And.intro @SvelteSSR.Pkg10TemplateTags10.effect_reads
    (And.intro @SvelteSSR.Pkg10TemplateTags10.effect_reruns
    @SvelteSSR.Pkg10TemplateTags10.getter_effect)))

/-- **snippet.raw.setup** (sec-renderrawsnippet): When `setup` is neither `undefined` nor `null`, it MUST be
    called once per render with the inserted element, after the element has been inserted before the anchor
    (the anchor may itself not yet be connected to the document, for ... -/
def snippet_raw_setup : Req := .of "snippet.raw.setup"
    (And.intro @SvelteSSR.Pkg10TemplateTags10.raw_events
    (And.intro @SvelteSSR.Pkg10TemplateTags10.raw_setup
    (And.intro @SvelteSSR.Pkg10TemplateTags10.flush_each
    (And.intro @SvelteSSR.Pkg10TemplateTags10.silent
    @SvelteSSR.Pkg10TemplateTags10.unmounted))))

/-- **snippet.raw.teardown** (sec-renderrawsnippet): When `setup` returns a function, that function MUST be called
    when the rendered snippet is destroyed. -/
def snippet_raw_teardown : Req := .of "snippet.raw.teardown"
    (And.intro @SvelteSSR.Pkg10TemplateTags10.torn_down
    (And.intro @SvelteSSR.Pkg10TemplateTags10.raw_removed
    (And.intro @SvelteSSR.Pkg10TemplateTags10.flush_each
    @SvelteSSR.Pkg10TemplateTags10.unmounted)))

/-- **snippet.raw.not-reactive** (sec-renderrawsnippet): `render` is called only once per render of the snippet;
    changes of the arguments do not call `render` again. Updates after the initial render are the
    responsibility of `setup`. -/
def snippet_raw_not_reactive : Req := .of "snippet.raw.not-reactive"
    (And.intro @SvelteSSR.Pkg10TemplateTags10.render_once
    (And.intro @SvelteSSR.Pkg10TemplateTags10.raw_kept
    @SvelteSSR.Pkg10TemplateTags10.flush_each))

/-- **snippet.raw.single-element** (sec-renderrawsnippet): In development mode, when the trimmed HTML does not
    consist of exactly one element, the client MUST emit the runtime warning `invalid_raw_snippet_render`.
    Only the first node of the HTML is inserted. -/
def snippet_raw_single_element : Req := .of "snippet.raw.single-element"
    @SvelteSSR.Pkg10TemplateTags10.single_element

/-- **snippet.raw.hydrate** (sec-createrawsnippet-hydration): When hydrating, a raw snippet MUST adopt the element
    produced by server rendering instead of calling `render`; `setup` is then called with that element. -/
def snippet_raw_hydrate : Req := .of "snippet.raw.hydrate"
    (And.intro @SvelteSSR.Pkg10TemplateTags10.adopt_order
    (And.intro @SvelteSSR.Pkg10TemplateTags10.hydrated
    (And.intro @SvelteSSR.Pkg10TemplateTags10.hydrate_same
    @SvelteSSR.Pkg10TemplateTags10.hydrate_no_mismatch)))

/-- **renderer.snippet.raw** (sec-custom-renderer-foreign-snippets): When a snippet created with
    `createRawSnippet` is rendered by other means while a custom renderer is current (for example as the
    `failed` snippet of a `<svelte:boundary>` in a custom renderer component), the implementation MUST ... -/
def renderer_snippet_raw : Req := .of "renderer.snippet.raw"
    (And.intro @SvelteElements.Pkg22CustomRenderers06.raw_invalid
    (And.intro @SvelteElements.Pkg22CustomRenderers06.raw_failed
    (And.intro @SvelteElements.Pkg22CustomRenderers06.raw_failed_update
    (And.intro @SvelteElements.Pkg22CustomRenderers06.prop_passes
    @SvelteElements.Pkg22CustomRenderers06.render_no_check))))

/-- **reactivity.abort.same-run** (sec-reactivity-abort-runs): Calls of `getAbortSignal()` during the same run of
    a reaction MUST return the same signal, which is not aborted while the run is current. -/
def reactivity_abort_same_run : Req := .of "reactivity.abort.same-run"
    (And.intro @SvelteReactivity.Pkg07Reactivity12.same_run
    (And.intro @SvelteReactivity.Pkg07Reactivity12.signal_returns
    (And.intro @SvelteReactivity.Pkg07Reactivity12.current_not_aborted
    (And.intro @SvelteReactivity.Pkg07Reactivity12.aborted_iff
    (And.intro @SvelteReactivity.Pkg07Reactivity12.started_effect
    (And.intro @SvelteReactivity.Pkg07Reactivity12.started_derived
    (And.intro @SvelteReactivity.Pkg07Reactivity12.runs_end
    (And.intro @SvelteReactivity.Pkg07Reactivity12.run_new
    @SvelteReactivity.Pkg07Reactivity12.signal_in_run))))))))

/-- **reactivity.abort.rerun** (sec-reactivity-abort-runs): The signal of a run MUST be aborted before the next
    run of the same reaction that starts after its end (step 5 of sec-updatereaction). If the reaction runs
    again while the run is in progress (because the run calls `flushSync()`), ... -/
def reactivity_abort_rerun : Req := .of "reactivity.abort.rerun"
    (And.intro @SvelteReactivity.Pkg07Reactivity12.rerun_aborts
    (And.intro @SvelteReactivity.Pkg07Reactivity12.reevaluation_aborts
    (And.intro @SvelteReactivity.Pkg07Reactivity12.inner_aborted
    (And.intro @SvelteReactivity.Pkg07Reactivity12.current_not_aborted
    (And.intro @SvelteReactivity.Pkg07Reactivity12.runs_end
    (And.intro @SvelteReactivity.Pkg07Reactivity12.nested_done
    (And.intro @SvelteReactivity.Pkg07Reactivity12.nested_aborted
    @SvelteReactivity.Pkg07Reactivity12.run_new)))))))

/-- **reactivity.abort.reason** (sec-reactivity-abort-runs): The abort reason MUST be the stale reaction error:
    `reason instanceof Error` is true. -/
def reactivity_abort_reason : Req := .of "reactivity.abort.reason"
    @SvelteReactivity.XM.abort_reason_error

/-- **reactivity.abort.destroy** (sec-reactivity-abort-runs): The signal of an effect MUST be aborted when the
    effect is destroyed as a child of an effect that is destroyed or re-runs (DestroyEffectChildren,
    sec-destroyeffectchildren), before its teardown and the teardowns of its ... -/
def reactivity_abort_destroy : Req := .of "reactivity.abort.destroy"
    (And.intro @SvelteReactivity.Pkg07Reactivity12.child_aborted
    (And.intro @SvelteReactivity.Pkg07Reactivity12.child_abort_first
    (And.intro @SvelteReactivity.Pkg07Reactivity12.children_taken
    (And.intro @SvelteReactivity.Pkg07Reactivity12.rerun_children
    (And.intro @SvelteReactivity.Pkg07Reactivity12.destroy_children
    (And.intro @SvelteReactivity.Pkg07Reactivity12.teardown_after_abort
    (And.intro @SvelteReactivity.Pkg07Reactivity12.own_run_aborted
    (And.intro @SvelteReactivity.Pkg07Reactivity12.destroyed_during_run
    (And.intro @SvelteReactivity.Pkg07Reactivity12.endRun_dead
    (And.intro @SvelteReactivity.Pkg07Reactivity12.gone_not_started
    @SvelteReactivity.Pkg07Reactivity12.current_not_aborted))))))))))

/-- **reactivity.abort.derived-owned** (sec-reactivity-abort-runs): The signal of an effect owned by a derived
    MUST NOT be aborted when the derived is re-evaluated and destroys the effect (step 5 of
    sec-executederived). When the derived disconnects, the effect is suspended ... -/
def reactivity_abort_derived_owned : Req := .of "reactivity.abort.derived-owned"
    (And.intro @SvelteReactivity.Pkg07Reactivity05.aborted_why
    (And.intro @SvelteReactivity.Pkg07Reactivity05.reevaluation_keeps
    @SvelteReactivity.Pkg07Reactivity05.suspend_turn))

/-- **reactivity.abort.listener-writes** (sec-reactivity-abort-runs): Because a signal is aborted while
    ActiveReaction is null, a state write made by an abort listener MUST NOT throw `state_unsafe_mutation`,
    even when the aborted run is the run of a derived, and MUST be flushed like a write made by ... -/
def reactivity_abort_listener_writes : Req := .of "reactivity.abort.listener-writes"
    (And.intro @SvelteReactivity.Pkg07Reactivity05.listener_write
    (And.intro @SvelteReactivity.Pkg07Reactivity05.assign_newer
    (And.intro @SvelteReactivity.Pkg07Reactivity05.write_flushed
    (And.intro @SvelteReactivity.Pkg07Reactivity05.read_records
    (And.intro @SvelteReactivity.Pkg07Reactivity05.read_kept
    (And.intro @SvelteReactivity.Pkg07Reactivity05.commit_version
    (And.intro @SvelteReactivity.Pkg07Reactivity05.outdated_flushed
    (And.intro @SvelteReactivity.Pkg07Reactivity05.flush_done
    @SvelteReactivity.Pkg07Reactivity05.history_ver))))))))

/-- **reactivity.abort.disconnect** (sec-reactivity-abort-runs): The signal of a derived MUST be aborted when the
    derived becomes disconnected (sec-reactivity-connection); the derived is then re-evaluated when it is next
    read (unless its owner has been destroyed or is inert, ... -/
def reactivity_abort_disconnect : Req := .of "reactivity.abort.disconnect"
    (And.intro @SvelteReactivity.Pkg07Reactivity05.disconnect_now
    (And.intro @SvelteReactivity.Pkg07Reactivity05.disconnected_aborted
    (And.intro @SvelteReactivity.Pkg07Reactivity05.disconnect_state
    (And.intro @SvelteReactivity.Pkg07Reactivity05.disconnected_dirty
    (And.intro @SvelteReactivity.Pkg07Reactivity05.stays_stale
    (And.intro @SvelteReactivity.Pkg07Reactivity05.evalD_calls
    @SvelteReactivity.Pkg07Reactivity05.stale_read))))))

/-- **async.abort.rerun** (sec-getabortsignal): The signal returned by `getAbortSignal()` MUST be aborted when the
    evaluation that obtained it is replaced by a new evaluation of the reaction outside a fork, as defined
    above. For an async expression or async derived, this ... -/
def async_abort_rerun : Req := .of "async.abort.rerun"
    (And.intro @SvelteAsync.Full.Pkg08Async05.rerun_aborts
    (And.intro @SvelteAsync.Full.Pkg08Async05.not_included_kept
    (And.intro @SvelteAsync.Full.Pkg08Async05.included_aborts
    (And.intro @SvelteAsync.Full.Pkg08Async05.aborted_iff
    (And.intro @SvelteAsync.Full.Pkg08Async05.abort_cause
    (And.intro @SvelteAsync.Full.Pkg08Async05.rerun_signal
    @SvelteAsync.Full.Pkg08Async05.kept_signal))))))

/-- **async.abort.discard-outcome** (sec-getabortsignal): When the signal of a run of an async expression has been
    aborted because the expression was evaluated again, the run MUST be obsolete: its fulfillment value is
    never shown, a rejection is never passed to an error boundary, and ... -/
def async_abort_discard_outcome : Req := .of "async.abort.discard-outcome"
    (And.intro @SvelteAsync.Full.ext_abort_ignored
    (And.intro @SvelteAsync.Full.ext_spec_abort_dead
    (And.intro @SvelteAsync.Full.ext_fail_obsolete
    (And.intro @SvelteAsync.Full.ext_error_aborted
    (And.intro @SvelteAsync.Full.reach_inv
    (And.intro @SvelteAsync.Full.full_pending_or_committed
    (And.intro @SvelteAsync.Full.full_no_conflict
    @SvelteAsync.Full.Row08.row08_merge_no_conflict)))))))

/-- **async.abort.fork-speculative** (sec-getabortsignal): Evaluating a reaction again in the view of a fork MUST
    NOT abort the signal of the reaction's evaluation in the real world. -/
def async_abort_fork_speculative : Req := .of "async.abort.fork-speculative"
    (And.intro @SvelteAsync.Full.Pkg08Async05.speculative
    (And.intro @SvelteAsync.Full.Pkg08Async05.fork_aborts_nothing
    (And.intro @SvelteAsync.Full.Pkg08Async05.abort_cause
    @SvelteAsync.Full.Pkg08Async05.fork_signal)))

/-- **async.abort.fork-discard** (sec-getabortsignal): When a fork is discarded, the signals of the evaluations
    made in its view MUST be aborted immediately. -/
def async_abort_fork_discard : Req := .of "async.abort.fork-discard"
    @SvelteAsync.discard_aborts

/-- **async.abort.fork-commit** (sec-getabortsignal): When a fork is committed, the signals of the real-world
    evaluations that the fork's evaluations replace MUST be aborted: before `commit()` returns if the batch of
    the fork is committed by then, otherwise at the latest when that ... -/
def async_abort_fork_commit : Req := .of "async.abort.fork-commit"
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_aborts_committed
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_aborts_view
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_aborts
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_signal
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_signal_included
    @SvelteAsync.Full.Pkg08Async05.rerun_signal)))))

/-- **async.abort.destroy** (sec-getabortsignal): The signal MUST be aborted when the reaction that obtained it is
    destroyed (for example when the enclosing block or component is removed). When content is removed before
    it has been shown, the moment is implementation-defined as ... -/
def async_abort_destroy : Req := .of "async.abort.destroy"
    (And.intro @SvelteAsync.Full.Pkg08Async07.destroyed_aborted
    (And.intro @SvelteAsync.Full.Pkg08Async07.unmount_destroys
    (And.intro @SvelteAsync.Full.Row08.row08_destroy_abort
    (And.intro @SvelteAsync.Full.Row08.row08_destroy_nest
    @SvelteAsync.Full.Pkg08Async06.effect_signal_iff))))

/-- **async.abort.effect** (sec-getabortsignal): `getAbortSignal()` MUST be usable in effects and in synchronous
    deriveds as well as in async expressions, with the same abort conditions, also those that concern several
    batches and forks. -/
def async_abort_effect : Req := .of "async.abort.effect"
    (And.intro @SvelteAsync.Pkg08Async11.aborted_iff
    (And.intro @SvelteAsync.Pkg08Async11.held_live
    (And.intro @SvelteAsync.Pkg08Async11.current_live
    (And.intro @SvelteAsync.Pkg08Async11.rerun_aborts
    (And.intro @SvelteAsync.Pkg08Async11.validate_fresh
    (And.intro @SvelteAsync.Pkg08Async11.merge_aborts
    (And.intro @SvelteAsync.Pkg08Async11.commit_aborts
    (And.intro @SvelteAsync.Pkg08Async11.discard_aborts
    (And.intro @SvelteAsync.Pkg08Async11.effects_aborts
    (And.intro @SvelteAsync.Pkg08Async11.effects_fresh
    (And.intro @SvelteAsync.Pkg08Async11.dead_aborted
    (And.intro @SvelteAsync.Pkg08Async11.unread_aborted
    (And.intro @SvelteAsync.Pkg08Async11.signal_values
    (And.intro @SvelteAsync.Pkg08Async11.signal_requested
    (And.intro @SvelteAsync.Full.Pkg08Async06.abort_before_run
    @SvelteAsync.Full.Pkg08Async06.derived_signal)))))))))))))))

/-- **async.abort.reason** (sec-getabortsignal): The abort reason MUST be an `Error` object. -/
def async_abort_reason : Req := .of "async.abort.reason"
    (And.intro @SvelteAsync.Full.Pkg08Async05.abort_reason
    @SvelteAsync.Full.Pkg08Async05.abort_reason_destroy)

/-- **async.abort.outside-reaction** (sec-getabortsignal): On the client, calling `getAbortSignal()` when no
    reaction is active (for example in an event handler) MUST throw a runtime error with code
    `get_abort_signal_outside_reaction`. -/
def async_abort_outside_reaction : Req := .of "async.abort.outside-reaction"
    @SvelteAsync.Full.ext_get_abort_signal_outside

/-- **async.abort.after-await** (sec-getabortsignal): Calling `getAbortSignal()` in an async expression after one
    of its suspending awaits MUST throw a runtime error with code `get_abort_signal_after_await`; the error is
    handled like any other error of the expression ... -/
def async_abort_after_await : Req := .of "async.abort.after-await"
    (And.intro @SvelteAsync.Full.Pkg08Async04.abort_after_await
    (And.intro @SvelteAsync.Full.Pkg08Async04.abort_signal_calls
    (And.intro @SvelteAsync.Full.Pkg08Async04.abort_after_await_fails
    (And.intro @SvelteAsync.Full.Pkg08Async04.call_rejects
    (And.intro @SvelteAsync.Full.Pkg08Async04.runs_stopped
    (And.intro @SvelteAsync.Full.Pkg08Async04.error_shown
    @SvelteAsync.Full.ext_get_abort_signal_error))))))

/-- **legacy.dispatcher.dispatch** (sec-createeventdispatcher): Calling a dispatcher MUST call each component
    event listener of the instance for the given type, in order, with a `CustomEvent` whose `type` is the type
    and whose `detail` is the given detail (null if it is undefined or absent); ... -/
def legacy_dispatcher_dispatch : Req := .of "legacy.dispatcher.dispatch"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_spec
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.dce_calls
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.Calls.get
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.Calls.at
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.root_dispatch
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_exact
    @SvelteLegacy.Pkg91AnnexBLegacy10.dce_completes))))))

/-- **legacy.dispatcher.result** (sec-createeventdispatcher): A dispatcher MUST return false if the event is
    cancelable (`{ cancelable: true }`) and a listener called `preventDefault()`, and true otherwise,
    including when there is no listener. -/
def legacy_dispatcher_result : Req := .of "legacy.dispatcher.result"
    @SvelteLegacy.dispatch_spec

/-- **legacy.dispatcher.options** (sec-createeventdispatcher): The options argument of a dispatcher MUST be read
    only when the event type has listeners, as in step 3c: `null` options then throw a TypeError before any
    listener is called, and options that are not objects but not `null` or ... -/
def legacy_dispatcher_options : Req := .of "legacy.dispatcher.options"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.dispatch_spec
    @SvelteLegacy.Pkg91AnnexBLegacy10.readOpts_log)

/-- **legacy.dispatcher.outside** (sec-createeventdispatcher): `createEventDispatcher` called on the client when
    there is no current component context MUST throw a runtime error with code `lifecycle_outside_component`. -/
def legacy_dispatcher_outside : Req := .of "legacy.dispatcher.outside"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.create_spec
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy10.create_in_function
    @SvelteLegacy.Pkg91AnnexBLegacy10.create_outside))

/-- **ce.event.dispatcher** (sec-addcomponenteventlistener): A component event dispatched by a hosted instance
    (with a dispatcher returned by `createEventDispatcher`) after its creation (step 12 of sec-host-connected)
    MUST call every function listener added to the element for that event ... -/
def ce_event_dispatcher : Req := .of "ce.event.dispatcher"
    (And.intro @SvelteElements.Pkg19CustomElements05.dispatcher_calls
    (And.intro @SvelteElements.Pkg19CustomElements05.dispatcher_no_instance
    @SvelteElements.Pkg19CustomElements05.dispatcher_once))

/-- **legacy.lifecycle.before-update** (sec-legacy-lifecycle-client): A `beforeUpdate` callback MUST run once
    synchronously during the instantiation of the component, after its reactive statements have run and before
    its template is created (so before `mount` returns), and then before the DOM of ... -/
def legacy_lifecycle_before_update : Req := .of "legacy.lifecycle.before-update"
    (And.intro @SvelteLegacy.LegacyFull.creation_trace
    (And.intro @SvelteLegacy.LegacyFull.tree_init
    (And.intro @SvelteLegacy.LegacyFull.external_stale_iff
    (And.intro @SvelteLegacy.LegacyFull.runEff_records
    (And.intro @SvelteLegacy.LegacyFull.batch_runs_stale
    @SvelteLegacy.LegacyFull.tree_batch)))))

/-- **legacy.lifecycle.reactive-before** (sec-legacy-lifecycle-client): In each flush, the reactive statements of
    a component that need to run MUST run before its `beforeUpdate` callbacks. -/
def legacy_lifecycle_reactive_before : Req := .of "legacy.lifecycle.reactive-before"
    (And.intro @SvelteLegacy.LegacyFull.tree_batch
    @SvelteLegacy.LegacyFull.batch_trace)

/-- **legacy.lifecycle.triggers** (sec-legacy-lifecycle-client): The callbacks MUST run again when legacy state of
    the component or one of its props changes, whether the parent passes a new value for the prop or the
    component assigns the prop itself, and MUST NOT run when a variable that is ... -/
def legacy_lifecycle_triggers : Req := .of "legacy.lifecycle.triggers"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_state
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_state_value
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_prop
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_prop_value
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.immutable_new
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_not
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_cause
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.not_state_raw
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.states_reach
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.prop_current
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_own
    @SvelteLegacy.Pkg91AnnexBLegacy07.own_write_callbacks)))))))))))

/-- **legacy.lifecycle.store** (sec-legacy-lifecycle-client): An `afterUpdate` callback MUST run again when the
    value of a store subscription of the component changes. A `beforeUpdate` callback MUST run again for such
    a change only if the subscription existed when the `beforeUpdate` ... -/
def legacy_lifecycle_store : Req := .of "legacy.lifecycle.store"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.store_after
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.store_before
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.store_before_runs
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.store_before_not
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.store_template_only
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.store_after_rerun
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.sub_exists
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_cause
    @SvelteLegacy.Pkg91AnnexBLegacy13.silent_no_run))))))))

/-- **legacy.lifecycle.update-signals** (sec-legacy-lifecycle-client): The update signals MUST be those that exist
    when the callbacks run, as defined above. -/
def legacy_lifecycle_update_signals : Req := .of "legacy.lifecycle.update-signals"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.mem_signals
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.signals_recorded
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.signals_imports
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.update_signal_calls
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.change_calls
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.own_prop_calls
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.called_or_same
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.write_marks
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.batch_runs_iff
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.immutable_previous
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.immutable_changed_iff
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.immutable_single
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.immutable_runs_iff
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.immutable_change_calls
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.states_exec
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.src_unbound
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.mem_nestedProxy
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.nested_calls
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.prop_value
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy16.prop_current
    @SvelteLegacy.Pkg91AnnexBLegacy16.immutable_attr_calls))))))))))))))))))))

/-- **legacy.lifecycle.immutable-props** (sec-legacy-lifecycle-client): In an immutable component, a mutation by
    the parent of an object passed as a prop MUST NOT run the `beforeUpdate` and `afterUpdate` callbacks of
    the child; passing a different value MUST run them, and so MUST no longer passing a ... -/
def legacy_lifecycle_immutable_props : Req := .of "legacy.lifecycle.immutable-props"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.immutable_mutation
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.immutable_same
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.immutable_new
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.mutation_runs
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.triggers_prop_value
    @SvelteLegacy.Pkg91AnnexBLegacy13.prev_current)))))

/-- **legacy.lifecycle.self-write** (sec-legacy-lifecycle-self-write): A write to legacy state made by a
    `beforeUpdate` or `afterUpdate` callback MUST NOT by itself cause the callbacks of the same list to run
    again in the same flush; they run again only if other code that runs because of the write, ... -/
def legacy_lifecycle_self_write : Req := .of "legacy.lifecycle.self-write"
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.self_write
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.self_write_once
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.self_write_before_twice
    (And.intro @SvelteLegacy.Pkg91AnnexBLegacy13.self_write_after
    @SvelteLegacy.Pkg91AnnexBLegacy13.template_current))))

/-- **lifecycle.legacy-only** (sec-lifecycle-requirements): On the client, `beforeUpdate` and `afterUpdate` called
    during the initialization of a component in runes mode MUST throw a runtime error with code
    `lifecycle_legacy_only`. During server rendering, `beforeUpdate` and `afterUpdate` ... -/
def lifecycle_legacy_only : Req := .of "lifecycle.legacy-only"
    (And.intro @SvelteRender.Pkg15Components07.legacy_only
    (And.intro @SvelteRender.Pkg15Components07.legacy_only_init
    (And.intro @SvelteRender.Pkg15Components07.mode_later
    (And.intro @SvelteRender.Pkg15Components07.server_nothing
    (And.intro @SvelteRender.Pkg15Components07.server_no_effects
    @SvelteRender.Pkg15Components07.legacy_registers)))))

/-- **legacy.lifecycle.after-update** (sec-legacy-lifecycle-client): An `afterUpdate` callback MUST run once after
    the `onMount` callbacks, and then after the DOM of the component has been updated for each change of its
    update signals. -/
def legacy_lifecycle_after_update : Req := .of "legacy.lifecycle.after-update"
    (And.intro @SvelteLegacy.LegacyFull.init_trace
    (And.intro @SvelteLegacy.LegacyFull.tree_init
    (And.intro @SvelteLegacy.LegacyFull.external_stale_iff
    (And.intro @SvelteLegacy.LegacyFull.runEff_records
    (And.intro @SvelteLegacy.LegacyFull.batch_runs_stale
    @SvelteLegacy.LegacyFull.tree_batch)))))

/-- **async.fork.speculative** (sec-fork): The state changes made by `fn` MUST NOT be applied to the DOM, and
    effects depending on them MUST NOT run, until the fork is committed, even when the fork has no pending
    async work. -/
def async_fork_speculative : Req := .of "async.fork.speculative"
    (And.intro @SvelteAsync.Full.Pkg08Async06.fork_speculative
    (And.intro @SvelteAsync.Full.Pkg08Async06.effects_wait
    (And.intro @SvelteAsync.Full.Pkg08Async06.rerun_changed
    @SvelteAsync.Full.Pkg08Async06.commit_runs)))

/-- **async.fork.reverted** (sec-fork): After `fork(fn)` returns, reading the state written by `fn` outside the
    fork MUST give the values from before `fn` ran. Async expressions that depend on the changes MUST have
    been evaluated (their work started) in the fork. -/
def async_fork_reverted : Req := .of "async.fork.reverted"
    (And.intro @SvelteAsync.fork_speculative
    @SvelteAsync.reach_inv)

/-- **async.fork.commit** (sec-fork): `commit()` MUST apply the fork's changes synchronously, before it returns
    its promise. If the fork's async work has settled and the fork overlaps no earlier open batch other than
    forks (sec-async-commit), the DOM MUST also be ... -/
def async_fork_commit : Req := .of "async.fork.commit"
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_reads
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_settled
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_overlap
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_unsettled
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_hidden
    @SvelteAsync.Full.Pkg08Async05.commit_later)))))

/-- **async.fork.commit-promise** (sec-fork): The promise returned by `commit()` MUST resolve after the fork's
    batch has been committed. -/
def async_fork_commit_promise : Req := .of "async.fork.commit-promise"
    (And.intro @SvelteAsync.Full.Pkg08Async05.promise_fate
    (And.intro @SvelteAsync.Full.Pkg08Async05.promise_resolves
    (And.intro @SvelteAsync.Full.Pkg08Async05.promise_kept
    @SvelteAsync.Full.Pkg08Async05.commit_later)))

/-- **async.fork.commit-order** (sec-fork): A write of the fork to a state that a batch created after the fork has
    also written MUST NOT overwrite the later value when the fork is committed; the fork's other writes MUST
    be applied. -/
def async_fork_commit_order : Req := .of "async.fork.commit-order"
    (And.intro @SvelteAsync.no_lost_updates
    (And.intro @SvelteAsync.reach_inv
    @SvelteAsync.latest_spec))

/-- **async.fork.commit-superseded** (sec-fork): If, when `commit()` is called, no write of the fork would take
    effect (every state it wrote has been written by a batch created after the fork and since committed, or
    its writes left every state unchanged), `commit()` MUST apply ... -/
def async_fork_commit_superseded : Req := .of "async.fork.commit-superseded"
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_superseded
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_no_effect
    (And.intro @SvelteAsync.Full.Pkg08Async05.superseded_later
    (And.intro @SvelteAsync.Full.Pkg08Async05.promise_fate
    (And.intro @SvelteAsync.Full.Pkg08Async05.covered_gone
    @SvelteAsync.Full.Pkg08Async05.commit_superseded_once)))))

/-- **async.fork.commit-again** (sec-fork): Calling `commit()` again on a committed fork MUST NOT apply its
    changes again; the promise it returns resolves. -/
def async_fork_commit_again : Req := .of "async.fork.commit-again"
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_again
    (And.intro @SvelteAsync.Full.Pkg08Async05.promise_fate
    @SvelteAsync.Full.Pkg08Async05.promise_resolves))

/-- **async.fork.discard** (sec-fork): After `discard()`, the fork's changes MUST never be applied, and later
    updates MUST behave as if the fork had never existed. -/
def async_fork_discard : Req := .of "async.fork.discard"
    @SvelteAsync.fork_discard

/-- **async.fork.discard-after-commit** (sec-fork): Calling `discard()` on a fork that has been committed MUST
    have no effect. -/
def async_fork_discard_after_commit : Req := .of "async.fork.discard-after-commit"
    @SvelteAsync.Full.Pkg08Async05.discard_after_commit

/-- **async.fork.commit-discarded** (sec-fork): Calling `commit()` on a discarded fork MUST return a promise that
    rejects with a runtime error with code `fork_discarded`. -/
def async_fork_commit_discarded : Req := .of "async.fork.commit-discarded"
    (And.intro @SvelteAsync.Full.Pkg08Async05.commit_discarded
    (And.intro @SvelteAsync.Full.Pkg08Async05.promise_fate
    @SvelteAsync.Full.Pkg08Async05.promise_kept))

/-- **async.fork.timing** (sec-fork): Calling `fork()` while an effect is running, or inside the function passed
    to another `fork()`, MUST throw a runtime error with code `fork_timing`. Calling it after state changes
    that have not been flushed yet is allowed: those ... -/
def async_fork_timing : Req := .of "async.fork.timing"
    (And.intro @SvelteAsync.Full.Pkg08Async05.fork_timing
    (And.intro @SvelteAsync.Full.Pkg08Async05.inner_fork_timing
    (And.intro @SvelteAsync.Full.Pkg08Async05.effect_fork_timing
    @SvelteAsync.Full.Pkg08Async05.fork_flushes)))

/-- **async.fork.throws** (sec-fork): If `fn` throws, `fork()` MUST discard the fork and rethrow the exception;
    the changes made by `fn` before it threw MUST NOT be applied. -/
def async_fork_throws : Req := .of "async.fork.throws"
    @SvelteAsync.Full.Pkg08Async05.fork_throws

/-- **async.eager.fork** (sec-async-eager): Changes made in a fork (sec-async-fork) MUST NOT be reflected by
    `$state.eager` until the fork is committed. -/
def async_eager_fork : Req := .of "async.eager.fork"
    (And.intro @SvelteAsync.ext_eager_fork
    @SvelteAsync.ext_eager_latest)

/-- **diag.experimental_async_required.fork** (sec-diagnostics-async-required): If the client runtime is not in
    async mode, a call of `fork(fn)` (sec-async-fork) in the client runtime MUST throw a runtime error with
    code `experimental_async_required` before *fn* is called. (The server runtime's `fork` is ... -/
def diag_experimental_async_required_fork : Req := .of "diag.experimental_async_required.fork"
    (And.intro @SvelteAsync.Pkg92AnnexCDiagnostics06.fork_requires_async
    (And.intro @SvelteAsync.Pkg92AnnexCDiagnostics06.fork_throws
    (And.intro @SvelteAsync.Pkg92AnnexCDiagnostics06.required_only_then
    (And.intro @SvelteAsync.Pkg92AnnexCDiagnostics06.asyncMode_iff
    @SvelteAsync.Pkg92AnnexCDiagnostics06.code_iff))))

/-- **api.hydratable.client.transferred** (sec-hydratable-client): During hydration, when the server transferred a
    value for the key, `hydratable` MUST return a deserialized copy of it (equal under the serialization) and
    MUST NOT call *fn*. -/
def api_hydratable_client_transferred : Req := .of "api.hydratable.client.transferred"
    (And.intro @SvelteSSR.HSer.render_hydrate_ref
    (And.intro @SvelteSSR.HSer.render_hydrate_hser
    @SvelteSSR.HSer.deser_ser_plain))

/-- **api.hydratable.client.not-hydrating** (sec-hydratable-client): When the runtime is not hydrating (in an
    instance created by `mount`, or after hydration has finished), `hydratable` MUST call *fn* and return its
    result. -/
def api_hydratable_client_not_hydrating : Req := .of "api.hydratable.client.not-hydrating"
    (And.intro @SvelteSSR.Pkg18SsrHydration03.Client.not_hydrating
    (And.intro @SvelteSSR.Pkg18SsrHydration03.Client.mount_calls
    (And.intro @SvelteSSR.Pkg18SsrHydration03.Client.flag_agrees
    @SvelteSSR.Pkg18SsrHydration03.Client.hydratingAt_iff)))

/-- **api.hydratable.client.missing-dev** (sec-hydratable-client): In development mode, during hydration, when the
    server transferred no value for the key, `hydratable` MUST throw a runtime error with code
    `hydratable_missing_but_required`. -/
def api_hydratable_client_missing_dev : Req := .of "api.hydratable.client.missing-dev"
    @SvelteSSR.HSer.render_hydrate_missing

/-- **api.hydratable.client.missing-prod** (sec-hydratable-client): In production mode, during hydration, when the
    server transferred no value for the key, `hydratable` MUST emit a runtime warning with code
    `hydratable_missing_but_expected`, then call *fn* and return its result. -/
def api_hydratable_client_missing_prod : Req := .of "api.hydratable.client.missing-prod"
    @SvelteSSR.HSer.render_hydrate_missing

/-- **diag.experimental_async_required.hydratable** (sec-diagnostics-async-required): If the runtime is not in
    async mode, a call of `hydratable(key, fn)` (sec-hydratable) MUST throw a runtime error with code
    `experimental_async_required`, in the client runtime and in the server runtime, before *fn* is called and
    ... -/
def diag_experimental_async_required_hydratable : Req := .of "diag.experimental_async_required.hydratable"
    (And.intro @SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_requires_async
    (And.intro @SvelteAsync.Pkg92AnnexCDiagnostics06.hydratable_throws
    (And.intro @SvelteAsync.Pkg92AnnexCDiagnostics06.required_only_then
    (And.intro @SvelteAsync.Pkg92AnnexCDiagnostics06.asyncMode_iff
    @SvelteAsync.Pkg92AnnexCDiagnostics06.code_iff))))

end SvelteElements.Pkg00Front18.Reqs
