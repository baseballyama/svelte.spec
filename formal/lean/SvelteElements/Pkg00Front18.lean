/-
  Annex D.12 (SvelteElements), work package 00-front-18: conformance.runtime.exports, that a runtime
  provides every export of the public modules with the behavior specified for it
  (sec-conformance-runtime-exports).

  `clientRequired` and `serverRequired` are the specification side: for every export of the table of the clause and of the
  other public modules, the ids of the requirements that specify it in this runtime. `behaviours` is
  the side of the implementation: for each function that a module of the runtime declares, the
  requirements that the model of this function is proved to satisfy (Pkg00Front18Reqs*.lean).
  `exports_behave` links the two with the resolution and linking of SvelteStdlib/Pkg00Front10.lean:
  under every list of conditions of a runtime, the binding that an import gives has every required behavior.
  The command `export-requirements` prints the two lists, and the generator compares them with the
  clauses. See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-pkg-00-front-18).
-/
import SvelteElements.Pkg00Front10Behaviour
import SvelteElements.Pkg00Front18ReqsA
import SvelteElements.Pkg00Front18ReqsB
import SvelteElements.Pkg00Front18ReqsC
import SvelteElements.Pkg00Front18ReqsD
import SvelteElements.Pkg00Front18ReqsE

namespace SvelteElements.Pkg00Front18

open SvelteStdlib.Pkg00Front10
open SvelteElements.Pkg00Front10 (Side)

/-! ## What the specification requires -/

/-- An export of a public module in one runtime (conformance.runtime.exports): the specifier, the name,
    `typeof` of the value, and the ids of the requirements that specify its behavior. -/
structure Export where
  spec : String
  name : String
  type : String
  ids : List String
deriving DecidableEq, Repr

/-- The behavior of each binding of the runtime of svelte 5.59.2 (conformance.runtime.exports): the module that
    declares it and its name there, and the requirements that the model of this function is proved to
    satisfy. An export that both runtimes take from the same module has one entry. -/
def behaviours : List ((String × String) × List Req) := [
  (("internal/client/render.js", "mount"), [
    Reqs.component_mount_target, Reqs.component_mount_anchor, Reqs.component_mount_props,
      Reqs.component_mount_context, Reqs.component_mount_context_parent, Reqs.component_mount_intro,
      Reqs.component_mount_returns, Reqs.component_mount_effects_deferred, Reqs.api_mount_other_document,
      Reqs.api_mount_throw, Reqs.api_mount_throw_cleanup, Reqs.api_mount_context_copy, Reqs.api_mount_multiple,
      Reqs.context_mount_isolation, Reqs.transition_intro_mount_option, Reqs.async_initial_root_waits,
      Reqs.props_bound_own_setter, Reqs.props_bound_state_proxy, Reqs.reactivity_error_creation,
      Reqs.svelte_boundary_no_handler, Reqs.renderer_mount_target, Reqs.renderer_mount_anchor,
      Reqs.renderer_mount_unmount, Reqs.renderer_mount_props_exports, Reqs.renderer_mount_context,
      Reqs.renderer_mount_identity, Reqs.renderer_mount_class_component, Reqs.renderer_cross_connection_error,
      Reqs.renderer_cross_mount_dom_target, Reqs.renderer_cross_mount_dom_component,
      Reqs.api_misuse_legacy_methods, Reqs.legacy_on_mount_events, Reqs.legacy_api_v4_mount,
      Reqs.legacy_api_v4_mount_on, Reqs.component_function_wrapper, Reqs.context_mount_option,
      Reqs.transition_intro_after_mount, Reqs.transition_intro_async, Reqs.host_not_custom_element,
      Reqs.async_script_exports, Reqs.effect_timing_mount, Reqs.event_special_failed_mount_teardown,
      Reqs.event_delegate_root_listener_order,
      Reqs.source_interface_default_export, Reqs.ce_compile_accessors, Reqs.ce_slot_regular_instance,
      Reqs.svelte_boundary_catch_render, Reqs.svelte_head_title_client_several,
      Reqs.event_delegate_late_registration,
      Reqs.ce_compile_accessor_sync, Reqs.ce_compile_accessor_fallback,
      Reqs.ce_compile_accessor_legacy_undefined, Reqs.source_interface_module_exports_not_instance]),
  (("internal/client/render.js", "unmount"), [
    Reqs.component_unmount, Reqs.component_unmount_no_residue, Reqs.component_unmount_promise,
      Reqs.component_unmount_outro, Reqs.component_unmount_outro_none, Reqs.component_unmount_not_mounted,
      Reqs.api_unmount_hydrated, Reqs.api_mount_multiple, Reqs.effect_teardown_destroy,
      Reqs.reactivity_error_teardown_no_boundary, Reqs.renderer_mount_unmount]),
  (("internal/client/reactivity/batch.js", "flushSync"), [
    Reqs.batch_flushsync_applies, Reqs.batch_flushsync_idle, Reqs.batch_flushsync_callback,
      Reqs.batch_flushsync_falsy_callback, Reqs.batch_flushsync_callback_throws, Reqs.batch_flushsync_nested,
      Reqs.batch_inv_flush_completeness, Reqs.reactivity_inv_no_lost_updates, Reqs.reactivity_inv_termination,
      Reqs.reactivity_inv_batching, Reqs.reactivity_error_effect_no_boundary,
      Reqs.reactivity_error_effect_no_boundary_ends_flush, Reqs.batch_depth_exceeded,
      Reqs.svelte_boundary_timing, Reqs.svelte_boundary_no_handler_update,
      Reqs.svelte_boundary_hydrate_pending, Reqs.effect_order_rounds, Reqs.effect_timing_microtask,
      Reqs.batch_microtask, Reqs.transition_fn_deferred, Reqs.animate_run, Reqs.event_managed_pointer_timing,
      Reqs.reactivity_effect_teardown_previous_values, Reqs.reactivity_effect_teardown_own_writes,
      Reqs.reactivity_inv_teardown_view]),
  (("internal/client/runtime.js", "tick"), [
    Reqs.tick_applies_pending, Reqs.tick_idle, Reqs.batch_inv_flush_completeness,
      Reqs.reactivity_error_effect_no_boundary, Reqs.batch_depth_exceeded]),
  (("internal/client/runtime.js", "settled"), [
    Reqs.batch_settled, Reqs.batch_settled_idle, Reqs.async_settled_resolves, Reqs.async_settled_merged,
      Reqs.async_settled_idle, Reqs.batch_inv_flush_completeness]),
  (("internal/client/runtime.js", "untrack"), [
    Reqs.untrack_reads, Reqs.untrack_returns, Reqs.untrack_nested, Reqs.untrack_throws,
      Reqs.untrack_inv_untracked, Reqs.derived_deps_untrack, Reqs.state_unsafe_mutation_untrack,
      Reqs.reactivity_set_unsafe_mutation_untracked, Reqs.reactivity_get_tracks,
      Reqs.state_unsafe_mutation_derived, Reqs.state_unsafe_mutation_proxy,
      Reqs.state_unsafe_mutation_template, Reqs.state_unsafe_mutation_eager,
      Reqs.reactivity_set_unsafe_mutation_derived, Reqs.reactivity_set_unsafe_mutation_block,
      Reqs.reactivity_set_unsafe_mutation_eager, Reqs.effect_tracking, Reqs.reactivity_inv_no_spurious_reruns,
      Reqs.if_test_reevaluation]),
  (("index-client.js", "onMount"), [
    Reqs.lifecycle_during_init, Reqs.lifecycle_outside, Reqs.lifecycle_onmount_timing,
      Reqs.lifecycle_onmount_order, Reqs.lifecycle_onmount_effect, Reqs.lifecycle_onmount_untracked,
      Reqs.lifecycle_onmount_cleanup, Reqs.component_instance_effects_order,
      Reqs.component_mount_effects_deferred, Reqs.component_mount_context_parent, Reqs.hydrate_effects,
      Reqs.legacy_lifecycle_order, Reqs.legacy_lifecycle_nesting, Reqs.renderer_construct_effects,
      Reqs.ce_lifecycle_no_flush, Reqs.ce_compile_css_before_effects]),
  (("index-client.js", "onDestroy"), [
    Reqs.lifecycle_during_init, Reqs.lifecycle_outside, Reqs.lifecycle_ondestroy,
      Reqs.lifecycle_ondestroy_order, Reqs.lifecycle_ondestroy_after_removal, Reqs.component_unmount,
      Reqs.bind_this_destroy_timing, Reqs.transition_outro_teardown_view, Reqs.renderer_construct_effects,
      Reqs.ce_lifecycle_destroy]),
  (("internal/client/context.js", "getContext"), [
    Reqs.context_get, Reqs.context_get_missing, Reqs.context_get_nearest, Reqs.context_set,
      Reqs.context_set_own_component, Reqs.context_set_no_effect_on_ancestors, Reqs.context_key,
      Reqs.context_parent_render_tree, Reqs.context_snippet_content, Reqs.context_in_reaction,
      Reqs.context_outside, Reqs.context_mount_option, Reqs.context_mount_isolation,
      Reqs.component_mount_context, Reqs.component_mount_context_parent, Reqs.derived_component_context,
      Reqs.async_script_context_restored, Reqs.decl_await_context,
      Reqs.ce_lifecycle_no_context]),
  (("internal/client/context.js", "setContext"), [
    Reqs.context_set, Reqs.context_set_returns, Reqs.context_set_own_component,
      Reqs.context_set_no_effect_on_ancestors, Reqs.context_set_after_init, Reqs.context_key,
      Reqs.context_outside, Reqs.context_mount_option, Reqs.async_script_set_context,
      Reqs.async_script_context_restored, Reqs.api_mount_context_copy]),
  (("internal/client/context.js", "hasContext"), [
    Reqs.context_has, Reqs.context_key, Reqs.context_parent_render_tree, Reqs.context_snippet_content,
      Reqs.context_in_reaction, Reqs.context_outside, Reqs.context_mount_option, Reqs.context_mount_isolation]),
  (("internal/client/context.js", "getAllContexts"), [
    Reqs.context_all, Reqs.context_key, Reqs.context_parent_render_tree, Reqs.context_snippet_content,
      Reqs.context_in_reaction, Reqs.context_outside, Reqs.context_mount_option, Reqs.context_mount_isolation]),
  (("internal/client/context.js", "createContext"), [
    Reqs.context_create, Reqs.context_create_key, Reqs.context_create_set, Reqs.context_create_get,
      Reqs.context_create_has, Reqs.context_create_missing]),
  (("internal/client/dom/blocks/snippet.js", "createRawSnippet"), [
    Reqs.snippet_raw_render, Reqs.snippet_raw_getters, Reqs.snippet_raw_setup, Reqs.snippet_raw_teardown,
      Reqs.snippet_raw_not_reactive, Reqs.snippet_raw_single_element, Reqs.snippet_raw_hydrate,
      Reqs.renderer_snippet_raw]),
  (("index-client.js", "getAbortSignal"), [
    Reqs.reactivity_abort_same_run, Reqs.reactivity_abort_rerun, Reqs.reactivity_abort_reason,
      Reqs.reactivity_abort_destroy, Reqs.reactivity_abort_derived_owned, Reqs.reactivity_abort_listener_writes,
      Reqs.reactivity_abort_disconnect, Reqs.async_abort_rerun, Reqs.async_abort_discard_outcome,
      Reqs.async_abort_fork_speculative, Reqs.async_abort_fork_discard, Reqs.async_abort_fork_commit,
      Reqs.async_abort_destroy, Reqs.async_abort_effect, Reqs.async_abort_reason,
      Reqs.async_abort_outside_reaction, Reqs.async_abort_after_await]),
  (("internal/client/render.js", "hydrate"), [
    Reqs.api_hydrate_adopt, Reqs.api_hydrate_interactive, Reqs.api_hydrate_returns, Reqs.api_hydrate_options,
      Reqs.api_hydrate_recover_intro, Reqs.api_hydrate_surrounding, Reqs.api_hydrate_no_output,
      Reqs.api_hydrate_no_output_no_recover, Reqs.api_hydrate_mismatch_recover,
      Reqs.api_hydrate_recover_cleanup, Reqs.api_hydrate_mismatch_no_recover, Reqs.api_hydrate_mismatch_async,
      Reqs.api_hydrate_user_exception, Reqs.api_hydrate_user_exception_no_recover,
      Reqs.api_hydrate_svelte_error, Reqs.component_mount_returns, Reqs.transition_intro_hydrate_option,
      Reqs.api_unmount_hydrated, Reqs.hydrate_effects, Reqs.hydrate_mismatch_warning,
      Reqs.svelte_boundary_hydrate_failed_onerror, Reqs.svelte_boundary_hydrate_mismatch,
      Reqs.renderer_server_hydrate, Reqs.async_hydrate_resolved, Reqs.async_hydrate_pending,
      Reqs.api_misuse_legacy_methods, Reqs.legacy_on_mount_events, Reqs.legacy_api_v4_mount,
      Reqs.legacy_api_v4_mount_on, Reqs.component_function_wrapper, Reqs.context_mount_option,
      Reqs.transition_intro_after_mount, Reqs.transition_intro_async, Reqs.host_not_custom_element,
      Reqs.async_script_exports, Reqs.effect_timing_mount, Reqs.event_special_failed_mount_teardown,
      Reqs.event_delegate_root_listener_order,
      Reqs.source_interface_default_export, Reqs.ce_compile_accessors, Reqs.ce_slot_regular_instance,
      Reqs.svelte_boundary_hydrate_pending, Reqs.svelte_head_title_client_several,
      Reqs.ce_compile_accessor_sync, Reqs.ce_compile_accessor_fallback,
      Reqs.ce_compile_accessor_legacy_undefined, Reqs.source_interface_module_exports_not_instance]),
  (("index-client.js", "createEventDispatcher"), [
    Reqs.legacy_dispatcher_dispatch, Reqs.legacy_dispatcher_result, Reqs.legacy_dispatcher_options,
      Reqs.legacy_dispatcher_outside, Reqs.ce_event_dispatcher]),
  (("index-client.js", "beforeUpdate"), [
    Reqs.legacy_lifecycle_before_update, Reqs.legacy_lifecycle_order, Reqs.legacy_lifecycle_reactive_before,
      Reqs.legacy_lifecycle_nesting, Reqs.legacy_lifecycle_triggers, Reqs.legacy_lifecycle_store,
      Reqs.legacy_lifecycle_update_signals, Reqs.legacy_lifecycle_immutable_props,
      Reqs.legacy_lifecycle_self_write, Reqs.lifecycle_outside, Reqs.lifecycle_legacy_only]),
  (("index-client.js", "afterUpdate"), [
    Reqs.legacy_lifecycle_after_update, Reqs.legacy_lifecycle_order, Reqs.legacy_lifecycle_reactive_before,
      Reqs.legacy_lifecycle_nesting, Reqs.legacy_lifecycle_triggers, Reqs.legacy_lifecycle_store,
      Reqs.legacy_lifecycle_update_signals, Reqs.legacy_lifecycle_immutable_props,
      Reqs.legacy_lifecycle_self_write, Reqs.lifecycle_outside, Reqs.lifecycle_legacy_only]),
  (("internal/client/reactivity/batch.js", "fork"), [
    Reqs.async_fork_speculative, Reqs.async_fork_reverted, Reqs.async_fork_commit,
      Reqs.async_fork_commit_promise, Reqs.async_fork_commit_order, Reqs.async_fork_commit_superseded,
      Reqs.async_fork_commit_again, Reqs.async_fork_discard, Reqs.async_fork_discard_after_commit,
      Reqs.async_fork_commit_discarded, Reqs.async_fork_timing, Reqs.async_fork_throws,
      Reqs.async_abort_fork_speculative, Reqs.async_abort_fork_discard, Reqs.async_abort_fork_commit,
      Reqs.async_eager_fork, Reqs.diag_experimental_async_required_fork]),
  (("internal/client/hydratable.js", "hydratable"), [
    Reqs.api_hydratable_client_transferred, Reqs.api_hydratable_client_not_hydrating,
      Reqs.api_hydratable_client_missing_dev, Reqs.api_hydratable_client_missing_prod,
      Reqs.diag_experimental_async_required_hydratable]),
  (("internal/server/index.js", "render"), [
    Reqs.api_render_props, Reqs.api_render_props_default, Reqs.api_render_context, Reqs.api_render_context_copy,
      Reqs.api_render_id_prefix, Reqs.api_render_id_prefix_invalid, Reqs.api_render_csp_invalid,
      Reqs.api_render_result, Reqs.api_render_html_alias, Reqs.api_render_thenable,
      Reqs.api_render_sync_mode_await, Reqs.api_render_html_deprecated, Reqs.api_render_hashes,
      Reqs.api_render_throw, Reqs.api_render_independent, Reqs.async_ssr_concurrent, Reqs.async_ssr_order,
      Reqs.async_ssr_await_render, Reqs.async_ssr_script, Reqs.async_ssr_pending, Reqs.async_ssr_sync_invalid,
      Reqs.async_ssr_sync_independent_step, Reqs.async_ssr_sync_pending, Reqs.async_ssr_effect_pending,
      Reqs.async_ssr_error_failed, Reqs.async_ssr_error_rejects, Reqs.ssr_render_ondestroy_before_abort,
      Reqs.ssr_render_ondestroy_throw, Reqs.ssr_render_ondestroy_throw_failed, Reqs.component_function_wrapper,
      Reqs.context_mount_option, Reqs.svelte_boundary_server_content, Reqs.svelte_boundary_server_no_failed,
      Reqs.svelte_boundary_server_nested, Reqs.svelte_boundary_server_default_rethrow,
      Reqs.svelte_boundary_server_failed, Reqs.svelte_boundary_server_failed_head,
      Reqs.svelte_boundary_server_failed_throws, Reqs.svelte_boundary_server_transform_throws,
      Reqs.svelte_boundary_server_transform_promise, Reqs.svelte_boundary_server_pending,
      Reqs.svelte_boundary_server_pending_nullish, Reqs.svelte_boundary_server_failed_serialization,
      Reqs.svelte_head_server, Reqs.renderer_server_renders_nothing, Reqs.renderer_server_no_script,
      Reqs.source_interface_default_export, Reqs.conformance_profile_ssr, Reqs.ce_slot_regular_instance]),
  (("legacy/legacy-client.js", "asClassComponent"), [
    Reqs.legacy_api_as_class_component, Reqs.legacy_api_create_class_component,
      Reqs.legacy_api_create_class_component_sync, Reqs.legacy_api_v4_set, Reqs.legacy_api_v4_on,
      Reqs.legacy_api_v4_destroy]),
  (("legacy/legacy-client.js", "createClassComponent"), [
    Reqs.legacy_api_create_class_component, Reqs.legacy_api_create_class_component_sync, Reqs.legacy_api_v4_set,
      Reqs.legacy_api_v4_on, Reqs.legacy_api_v4_destroy]),
  (("legacy/legacy-client.js", "run"), [
    Reqs.legacy_api_run, Reqs.legacy_api_run_recursive]),
  (("legacy/legacy-client.js", "handlers"), [
    Reqs.legacy_api_handlers]),
  (("legacy/legacy-client.js", "createBubbler"), [
    Reqs.legacy_api_create_bubbler]),
  (("internal/client/dom/legacy/event-modifiers.js", "preventDefault"), [
    Reqs.legacy_api_modifiers]),
  (("internal/client/dom/legacy/event-modifiers.js", "stopPropagation"), [
    Reqs.legacy_api_modifiers]),
  (("internal/client/dom/legacy/event-modifiers.js", "stopImmediatePropagation"), [
    Reqs.legacy_api_modifiers]),
  (("internal/client/dom/legacy/event-modifiers.js", "self"), [
    Reqs.legacy_api_modifiers]),
  (("internal/client/dom/legacy/event-modifiers.js", "trusted"), [
    Reqs.legacy_api_modifiers]),
  (("internal/client/dom/legacy/event-modifiers.js", "once"), [
    Reqs.legacy_api_modifiers]),
  (("internal/client/dom/legacy/event-modifiers.js", "passive"), [
    Reqs.legacy_api_passive]),
  (("internal/client/dom/legacy/event-modifiers.js", "nonpassive"), [
    Reqs.legacy_api_passive]),
  (("internal/client/custom-renderer/index.js", "createRenderer"), [
    Reqs.renderer_module_create_renderer, Reqs.renderer_interface_operations]),
  (("store/shared/index.js", "writable"), [
    Reqs.lib_store_exports, Reqs.lib_store_queue_reentrant, Reqs.lib_store_queue_snapshot,
      Reqs.lib_store_safe_not_equal, Reqs.lib_store_writable_shape, Reqs.lib_store_writable_initial,
      Reqs.lib_store_writable_set, Reqs.lib_store_writable_order, Reqs.lib_store_writable_invalidate,
      Reqs.lib_store_writable_idle_set, Reqs.lib_store_writable_update, Reqs.lib_store_writable_start,
      Reqs.lib_store_writable_start_set, Reqs.lib_store_writable_stop, Reqs.lib_store_writable_stop_result,
      Reqs.lib_store_writable_invalidate_unsubscribe, Reqs.lib_store_writable_invalidate_subscribe,
      Reqs.lib_store_writable_invalidate_set, Reqs.lib_store_writable_unsubscribe_idempotent]),
  (("store/shared/index.js", "readable"), [
    Reqs.lib_store_exports, Reqs.lib_store_readable, Reqs.lib_store_queue_reentrant,
      Reqs.lib_store_queue_snapshot, Reqs.lib_store_safe_not_equal, Reqs.lib_store_writable_shape,
      Reqs.lib_store_writable_initial, Reqs.lib_store_writable_set, Reqs.lib_store_writable_order,
      Reqs.lib_store_writable_invalidate, Reqs.lib_store_writable_idle_set, Reqs.lib_store_writable_update,
      Reqs.lib_store_writable_start, Reqs.lib_store_writable_start_set, Reqs.lib_store_writable_stop,
      Reqs.lib_store_writable_stop_result, Reqs.lib_store_writable_invalidate_unsubscribe,
      Reqs.lib_store_writable_invalidate_subscribe, Reqs.lib_store_writable_invalidate_set,
      Reqs.lib_store_writable_unsubscribe_idempotent]),
  (("store/shared/index.js", "derived"), [
    Reqs.lib_store_exports, Reqs.lib_store_queue_reentrant, Reqs.lib_store_queue_snapshot,
      Reqs.lib_store_safe_not_equal, Reqs.lib_store_subscribe_to_store, Reqs.lib_store_untracked_subscribe,
      Reqs.lib_store_derived_single, Reqs.lib_store_derived_array, Reqs.lib_store_derived_auto,
      Reqs.lib_store_derived_manual, Reqs.lib_store_derived_cleanup, Reqs.lib_store_derived_lazy,
      Reqs.lib_store_derived_stopped, Reqs.lib_store_derived_glitch_free,
      Reqs.lib_store_derived_reentrant_write, Reqs.lib_store_derived_unequal_paths,
      Reqs.lib_store_derived_restart, Reqs.lib_store_derived_falsy]),
  (("store/shared/index.js", "readonly"), [
    Reqs.lib_store_exports, Reqs.lib_store_readonly]),
  (("store/shared/index.js", "get"), [
    Reqs.lib_store_exports, Reqs.lib_store_get, Reqs.lib_store_subscribe_to_store,
      Reqs.lib_store_untracked_subscribe]),
  (("store/index-client.js", "toStore"), [
    Reqs.lib_store_exports, Reqs.lib_store_tostore_readable, Reqs.lib_store_tostore_initial,
      Reqs.lib_store_tostore_outlives_parent, Reqs.lib_store_tostore_update, Reqs.lib_store_tostore_writable]),
  (("store/index-client.js", "fromStore"), [
    Reqs.lib_store_exports, Reqs.lib_store_fromstore_untracked, Reqs.lib_store_fromstore_reactive,
      Reqs.lib_store_fromstore_setter]),
  (("reactivity/map.js", "SvelteMap"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_builtins_subclass, Reqs.lib_reactivity_builtins_untracked,
      Reqs.lib_reactivity_builtins_brand, Reqs.lib_reactivity_owned_derived, Reqs.lib_reactivity_owned_effect,
      Reqs.lib_reactivity_unsafe_mutation, Reqs.lib_reactivity_builtins_shallow,
      Reqs.lib_reactivity_builtins_iterators, Reqs.lib_reactivity_map_constructor,
      Reqs.lib_reactivity_map_constructor_invalid, Reqs.lib_reactivity_map_constructor_unvalidated,
      Reqs.lib_reactivity_map_get_present, Reqs.lib_reactivity_map_get_present_isolated,
      Reqs.lib_reactivity_map_get_absent, Reqs.lib_reactivity_map_keys, Reqs.lib_reactivity_map_values,
      Reqs.lib_reactivity_map_size, Reqs.lib_reactivity_map_set_same, Reqs.lib_reactivity_map_set_nan,
      Reqs.lib_reactivity_map_set_returns, Reqs.lib_reactivity_map_delete_absent,
      Reqs.lib_reactivity_map_write_one_change, Reqs.lib_reactivity_map_clear_empty,
      Reqs.lib_reactivity_map_getorinsert, Reqs.lib_reactivity_map_getorinsertcomputed,
      Reqs.lib_reactivity_map_getorinsertcomputed_callable, Reqs.lib_reactivity_map_getorinsert_tracks]),
  (("reactivity/set.js", "SvelteSet"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_builtins_subclass, Reqs.lib_reactivity_builtins_untracked,
      Reqs.lib_reactivity_builtins_brand, Reqs.lib_reactivity_owned_derived, Reqs.lib_reactivity_owned_effect,
      Reqs.lib_reactivity_unsafe_mutation, Reqs.lib_reactivity_builtins_shallow,
      Reqs.lib_reactivity_builtins_iterators, Reqs.lib_reactivity_set_constructor,
      Reqs.lib_reactivity_set_constructor_unvalidated, Reqs.lib_reactivity_set_has_present,
      Reqs.lib_reactivity_set_has_absent, Reqs.lib_reactivity_set_iterate, Reqs.lib_reactivity_set_size,
      Reqs.lib_reactivity_set_set_methods, Reqs.lib_reactivity_set_set_like_result,
      Reqs.lib_reactivity_set_add_present, Reqs.lib_reactivity_set_delete_absent,
      Reqs.lib_reactivity_set_methods_installed]),
  (("reactivity/date.js", "SvelteDate"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_builtins_subclass, Reqs.lib_reactivity_builtins_untracked,
      Reqs.lib_reactivity_builtins_brand, Reqs.lib_reactivity_owned_derived, Reqs.lib_reactivity_owned_effect,
      Reqs.lib_reactivity_unsafe_mutation, Reqs.lib_reactivity_date_constructor,
      Reqs.lib_reactivity_date_getter, Reqs.lib_reactivity_date_getter_isolated,
      Reqs.lib_reactivity_date_getter_read_between, Reqs.lib_reactivity_date_getter_args,
      Reqs.lib_reactivity_date_coercion, Reqs.lib_reactivity_date_shared,
      Reqs.lib_reactivity_date_setter_returns, Reqs.lib_reactivity_date_setter_same,
      Reqs.lib_reactivity_date_invalid, Reqs.lib_reactivity_date_methods_installed,
      Reqs.lib_reactivity_date_other_properties]),
  (("reactivity/url.js", "SvelteURL"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_builtins_subclass, Reqs.lib_reactivity_builtins_untracked,
      Reqs.lib_reactivity_builtins_brand, Reqs.lib_reactivity_owned_derived, Reqs.lib_reactivity_owned_effect,
      Reqs.lib_reactivity_unsafe_mutation, Reqs.lib_reactivity_url_constructor,
      Reqs.lib_reactivity_url_component, Reqs.lib_reactivity_url_composite,
      Reqs.lib_reactivity_url_search_params_identity, Reqs.lib_reactivity_url_set_same,
      Reqs.lib_reactivity_url_protocol_port, Reqs.lib_reactivity_url_url_to_params,
      Reqs.lib_reactivity_url_params_to_url]),
  (("reactivity/url-search-params.js", "SvelteURLSearchParams"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_builtins_subclass, Reqs.lib_reactivity_builtins_untracked,
      Reqs.lib_reactivity_builtins_brand, Reqs.lib_reactivity_owned_derived, Reqs.lib_reactivity_owned_effect,
      Reqs.lib_reactivity_unsafe_mutation, Reqs.lib_reactivity_params_constructor,
      Reqs.lib_reactivity_params_read, Reqs.lib_reactivity_params_no_change,
      Reqs.lib_reactivity_params_set_collapse, Reqs.lib_reactivity_params_write_no_read]),
  (("reactivity/media-query.js", "MediaQuery"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_mediaquery_normalize,
      Reqs.lib_reactivity_mediaquery_construct, Reqs.lib_reactivity_mediaquery_current,
      Reqs.lib_reactivity_mediaquery_reactive, Reqs.lib_reactivity_mediaquery_listener]),
  (("reactivity/create-subscriber.js", "createSubscriber"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_subscriber_untracked, Reqs.lib_reactivity_subscriber_start,
      Reqs.lib_reactivity_subscriber_shared, Reqs.lib_reactivity_subscriber_update,
      Reqs.lib_reactivity_subscriber_update_unsafe, Reqs.lib_reactivity_subscriber_start_untracked,
      Reqs.lib_reactivity_subscriber_stop, Reqs.lib_reactivity_subscriber_rerun,
      Reqs.lib_reactivity_subscriber_resubscribe_derived]),
  (("reactivity/window/index.js", "scrollX"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_scroll, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "scrollY"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_scroll, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "innerWidth"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_resize, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "innerHeight"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_resize, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "outerWidth"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_resize, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "outerHeight"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_resize, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "screenLeft"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_screen, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "screenTop"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_screen, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "online"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_online, Reqs.lib_window_server]),
  (("reactivity/window/index.js", "devicePixelRatio"), [
    Reqs.lib_window_exports, Reqs.lib_window_value, Reqs.lib_window_dpr, Reqs.lib_window_server]),
  (("motion/spring.js", "Spring"), [
    Reqs.lib_motion_exports, Reqs.lib_motion_unsafe_mutation, Reqs.lib_motion_unsafe_mutation_accessors,
      Reqs.lib_motion_unsafe_mutation_server, Reqs.lib_motion_spring_defaults, Reqs.lib_motion_spring_options,
      Reqs.lib_motion_spring_accessors, Reqs.lib_motion_spring_current_readonly,
      Reqs.lib_motion_spring_target_setter, Reqs.lib_motion_spring_reactive, Reqs.lib_motion_spring_set_options,
      Reqs.lib_motion_spring_set_target, Reqs.lib_motion_spring_instant,
      Reqs.lib_motion_spring_undefined_current, Reqs.lib_motion_spring_step, Reqs.lib_motion_spring_dt_clamp,
      Reqs.lib_motion_spring_dt_zero, Reqs.lib_motion_spring_settle, Reqs.lib_motion_spring_continue,
      Reqs.lib_motion_spring_live_params, Reqs.lib_motion_spring_compound, Reqs.lib_motion_spring_shape,
      Reqs.lib_motion_spring_date, Reqs.lib_motion_spring_invalid_type, Reqs.lib_motion_spring_promise,
      Reqs.lib_motion_spring_promise_reject, Reqs.lib_motion_spring_momentum,
      Reqs.lib_motion_spring_momentum_persist, Reqs.lib_motion_spring_of, Reqs.lib_motion_spring_of_options,
      Reqs.lib_motion_frame_next_frame, Reqs.lib_motion_frame_abort]),
  (("motion/tweened.js", "Tween"), [
    Reqs.lib_motion_exports, Reqs.lib_motion_unsafe_mutation, Reqs.lib_motion_unsafe_mutation_accessors,
      Reqs.lib_motion_unsafe_mutation_server, Reqs.lib_motion_tween_defaults,
      Reqs.lib_motion_tween_options_merge, Reqs.lib_motion_tween_set_target,
      Reqs.lib_motion_tween_nullish_current, Reqs.lib_motion_tween_frames, Reqs.lib_motion_tween_end,
      Reqs.lib_motion_tween_duration_zero, Reqs.lib_motion_tween_duration_fn, Reqs.lib_motion_tween_delay,
      Reqs.lib_motion_tween_supersede, Reqs.lib_motion_tween_interpolate_option,
      Reqs.lib_motion_tween_current_readonly, Reqs.lib_motion_tween_target_setter,
      Reqs.lib_motion_tween_reactive, Reqs.lib_motion_tween_of, Reqs.lib_motion_interpolate_number,
      Reqs.lib_motion_interpolate_same, Reqs.lib_motion_interpolate_date, Reqs.lib_motion_interpolate_array,
      Reqs.lib_motion_interpolate_object, Reqs.lib_motion_interpolate_snap,
      Reqs.lib_motion_interpolate_type_mismatch, Reqs.lib_motion_interpolate_null,
      Reqs.lib_motion_interpolate_new_entries, Reqs.lib_motion_frame_next_frame, Reqs.lib_motion_frame_abort]),
  (("motion/spring.js", "spring"), [
    Reqs.lib_motion_exports, Reqs.lib_motion_legacy_spring_set_options, Reqs.lib_motion_legacy_spring_store,
      Reqs.lib_motion_legacy_spring_params, Reqs.lib_motion_legacy_spring_step,
      Reqs.lib_motion_legacy_spring_immediate, Reqs.lib_motion_legacy_spring_soft,
      Reqs.lib_motion_legacy_spring_update, Reqs.lib_motion_legacy_spring_promise,
      Reqs.lib_motion_frame_next_frame, Reqs.lib_motion_frame_abort]),
  (("motion/tweened.js", "tweened"), [
    Reqs.lib_motion_exports, Reqs.lib_motion_legacy_tweened_store, Reqs.lib_motion_legacy_tweened_frames,
      Reqs.lib_motion_legacy_tweened_immediate, Reqs.lib_motion_legacy_tweened_update,
      Reqs.lib_motion_legacy_tweened_promise, Reqs.lib_motion_interpolate_number,
      Reqs.lib_motion_interpolate_same, Reqs.lib_motion_interpolate_date, Reqs.lib_motion_interpolate_array,
      Reqs.lib_motion_interpolate_object, Reqs.lib_motion_interpolate_snap,
      Reqs.lib_motion_interpolate_type_mismatch, Reqs.lib_motion_interpolate_null,
      Reqs.lib_motion_interpolate_new_entries, Reqs.lib_motion_frame_next_frame, Reqs.lib_motion_frame_abort]),
  (("motion/index.js", "prefersReducedMotion"), [
    Reqs.lib_motion_exports, Reqs.lib_motion_reduced_instance, Reqs.lib_motion_reduced_current,
      Reqs.lib_motion_reduced_reactive, Reqs.lib_motion_reduced_server]),
  (("transition/index.js", "fade"), [
    Reqs.lib_transition_exports, Reqs.lib_transition_params_default, Reqs.lib_transition_config_shape,
      Reqs.lib_transition_computed_at_call, Reqs.lib_transition_fade_config, Reqs.lib_transition_fade_css,
      Reqs.lib_transition_directive]),
  (("transition/index.js", "blur"), [
    Reqs.lib_transition_exports, Reqs.lib_transition_params_default, Reqs.lib_transition_config_shape,
      Reqs.lib_transition_computed_at_call, Reqs.lib_transition_css_unit, Reqs.lib_transition_blur_config,
      Reqs.lib_transition_blur_css, Reqs.lib_transition_directive]),
  (("transition/index.js", "fly"), [
    Reqs.lib_transition_exports, Reqs.lib_transition_params_default, Reqs.lib_transition_config_shape,
      Reqs.lib_transition_computed_at_call, Reqs.lib_transition_css_unit, Reqs.lib_transition_fly_config,
      Reqs.lib_transition_fly_css, Reqs.lib_transition_directive]),
  (("transition/index.js", "slide"), [
    Reqs.lib_transition_exports, Reqs.lib_transition_params_default, Reqs.lib_transition_config_shape,
      Reqs.lib_transition_computed_at_call, Reqs.lib_transition_slide_config, Reqs.lib_transition_slide_css,
      Reqs.lib_transition_slide_axis_x, Reqs.lib_transition_slide_unresolved, Reqs.lib_transition_slide_warning,
      Reqs.lib_transition_slide_warning_once, Reqs.lib_transition_directive]),
  (("transition/index.js", "scale"), [
    Reqs.lib_transition_exports, Reqs.lib_transition_params_default, Reqs.lib_transition_config_shape,
      Reqs.lib_transition_computed_at_call, Reqs.lib_transition_scale_config, Reqs.lib_transition_scale_css,
      Reqs.lib_transition_directive]),
  (("transition/index.js", "draw"), [
    Reqs.lib_transition_exports, Reqs.lib_transition_params_default, Reqs.lib_transition_config_shape,
      Reqs.lib_transition_computed_at_call, Reqs.lib_transition_draw_config, Reqs.lib_transition_draw_length,
      Reqs.lib_transition_draw_duration, Reqs.lib_transition_draw_css, Reqs.lib_transition_directive]),
  (("transition/index.js", "crossfade"), [
    Reqs.lib_transition_exports, Reqs.lib_transition_crossfade_pair, Reqs.lib_transition_crossfade_counterpart,
      Reqs.lib_transition_crossfade_css, Reqs.lib_transition_crossfade_params,
      Reqs.lib_transition_crossfade_fallback, Reqs.lib_transition_crossfade_no_fallback,
      Reqs.lib_transition_crossfade_directive, Reqs.lib_transition_directive]),
  (("animate/index.js", "flip"), [
    Reqs.lib_animate_exports, Reqs.lib_animate_flip_config, Reqs.lib_animate_flip_translate,
      Reqs.lib_animate_flip_scale, Reqs.lib_animate_flip_zoom, Reqs.lib_animate_flip_duration,
      Reqs.lib_animate_flip_css, Reqs.lib_animate_flip_directive]),
  (("easing/index.js", "linear"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_linear]),
  (("easing/index.js", "backIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_back]),
  (("easing/index.js", "backOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_back]),
  (("easing/index.js", "backInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_back]),
  (("easing/index.js", "bounceIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_bounce]),
  (("easing/index.js", "bounceOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_bounce]),
  (("easing/index.js", "bounceInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_bounce]),
  (("easing/index.js", "circIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_circ]),
  (("easing/index.js", "circOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_circ]),
  (("easing/index.js", "circInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_circ]),
  (("easing/index.js", "cubicIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_cubic]),
  (("easing/index.js", "cubicOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_cubic]),
  (("easing/index.js", "cubicInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_cubic]),
  (("easing/index.js", "elasticIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_elastic]),
  (("easing/index.js", "elasticOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_elastic]),
  (("easing/index.js", "elasticInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_elastic]),
  (("easing/index.js", "expoIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_expo]),
  (("easing/index.js", "expoOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_expo]),
  (("easing/index.js", "expoInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_expo]),
  (("easing/index.js", "quadIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quad]),
  (("easing/index.js", "quadOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quad]),
  (("easing/index.js", "quadInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quad]),
  (("easing/index.js", "quartIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quart]),
  (("easing/index.js", "quartOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quart]),
  (("easing/index.js", "quartInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quart]),
  (("easing/index.js", "quintIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quint]),
  (("easing/index.js", "quintOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quint]),
  (("easing/index.js", "quintInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_quint]),
  (("easing/index.js", "sineIn"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_sine]),
  (("easing/index.js", "sineOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_sine]),
  (("easing/index.js", "sineInOut"), [
    Reqs.lib_easing_exports, Reqs.lib_easing_sine]),
  (("internal/client/dom/elements/events.js", "on"), [
    Reqs.lib_events_exports, Reqs.lib_events_on_listener, Reqs.lib_events_on_remove, Reqs.lib_events_on_order,
      Reqs.lib_events_on_stop, Reqs.lib_events_on_options, Reqs.lib_events_on_capture,
      Reqs.lib_events_on_untracked]),
  (("attachments/index.js", "createAttachmentKey"), [
    Reqs.lib_attachments_exports, Reqs.lib_attachments_key_symbol, Reqs.lib_attachments_key_spread]),
  (("attachments/index.js", "fromAction"), [
    Reqs.lib_attachments_exports, Reqs.lib_attachments_from_action_call,
      Reqs.lib_attachments_from_action_untracked, Reqs.lib_attachments_from_action_update,
      Reqs.lib_attachments_from_action_update_after_blocks, Reqs.lib_attachments_from_action_no_update,
      Reqs.lib_attachments_from_action_destroy, Reqs.lib_attachments_from_action_not_method,
      Reqs.lib_attachments_from_action_result]),
  (("index-server.js", "mount"), [
    Reqs.component_mount_server]),
  (("index-server.js", "unmount"), [
    Reqs.component_mount_server]),
  (("internal/shared/utils.js", "noop"), [
    Reqs.reactivity_server_flushsync, Reqs.lifecycle_onmount_server, Reqs.legacy_lifecycle_server,
      Reqs.lifecycle_legacy_only]),
  (("index-server.js", "tick"), [
    Reqs.reactivity_server_tick]),
  (("index-server.js", "settled"), [
    Reqs.reactivity_server_settled]),
  (("internal/shared/utils.js", "run"), [
    Reqs.reactivity_server_untrack]),
  (("index-server.js", "onDestroy"), [
    Reqs.lifecycle_ondestroy_server, Reqs.ssr_render_ondestroy_before_abort, Reqs.ssr_render_ondestroy_throw,
      Reqs.ssr_render_ondestroy_throw_failed]),
  (("internal/server/context.js", "getContext"), [
    Reqs.server_context_get, Reqs.server_context_get_missing, Reqs.server_context_get_nearest,
      Reqs.server_context_set, Reqs.server_context_set_own_component,
      Reqs.server_context_set_no_effect_on_ancestors, Reqs.server_context_key,
      Reqs.server_context_parent_render_tree, Reqs.server_context_snippet_content,
      Reqs.server_context_in_reaction, Reqs.server_context_outside, Reqs.api_render_context]),
  (("internal/server/context.js", "setContext"), [
    Reqs.server_context_set, Reqs.server_context_set_returns, Reqs.server_context_set_own_component,
      Reqs.server_context_set_no_effect_on_ancestors, Reqs.context_set_after_init, Reqs.server_context_key,
      Reqs.server_context_outside, Reqs.async_script_set_context, Reqs.api_render_context_copy]),
  (("internal/server/context.js", "hasContext"), [
    Reqs.server_context_has, Reqs.server_context_key, Reqs.server_context_parent_render_tree,
      Reqs.server_context_snippet_content, Reqs.server_context_in_reaction, Reqs.server_context_outside,
      Reqs.api_render_context]),
  (("internal/server/context.js", "getAllContexts"), [
    Reqs.server_context_all, Reqs.server_context_key, Reqs.server_context_parent_render_tree,
      Reqs.server_context_snippet_content, Reqs.server_context_in_reaction, Reqs.server_context_outside,
      Reqs.api_render_context]),
  (("internal/server/context.js", "createContext"), [
    Reqs.server_context_create, Reqs.server_context_create_key, Reqs.server_context_create_set,
      Reqs.server_context_create_get, Reqs.server_context_create_has, Reqs.server_context_create_missing]),
  (("internal/server/blocks/snippet.js", "createRawSnippet"), [
    Reqs.snippet_raw_server]),
  (("internal/server/abort-signal.js", "getAbortSignal"), [
    Reqs.reactivity_server_abort_signal, Reqs.async_ssr_abort_signal, Reqs.async_ssr_abort_signal_outside_render]),
  (("index-server.js", "hydrate"), [
    Reqs.component_mount_server]),
  (("index-server.js", "createEventDispatcher"), [
    Reqs.legacy_dispatcher_server]),
  (("index-server.js", "fork"), [
    Reqs.async_fork_server]),
  (("internal/server/hydratable.js", "hydratable"), [
    Reqs.api_hydratable_server_value, Reqs.api_hydratable_server_same_key,
      Reqs.api_hydratable_server_same_key_throws, Reqs.api_hydratable_server_clobbering,
      Reqs.api_hydratable_server_clobbering_equal, Reqs.api_hydratable_server_context,
      Reqs.api_hydratable_server_async_context, Reqs.api_hydratable_server_isolation,
      Reqs.api_hydratable_server_script, Reqs.api_hydratable_server_promise,
      Reqs.api_hydratable_server_rejected, Reqs.api_hydratable_server_unserializable,
      Reqs.api_hydratable_server_unserializable_promise, Reqs.api_hydratable_server_unresolved,
      Reqs.api_hydratable_server_escape, Reqs.api_hydratable_csp_nonce, Reqs.api_hydratable_csp_nonce_empty,
      Reqs.api_hydratable_csp_hash, Reqs.api_hydratable_csp_none,
      Reqs.diag_experimental_async_required_hydratable]),
  (("legacy/legacy-server.js", "asClassComponent"), [
    Reqs.legacy_api_render, Reqs.legacy_api_render_options, Reqs.legacy_api_render_async]),
  (("legacy/legacy-server.js", "run"), [
    Reqs.legacy_api_run]),
  (("legacy/legacy-server.js", "noop"), [
    Reqs.legacy_api_server_stubs]),
  (("renderer/index-server.js", "createRenderer"), [
    Reqs.renderer_server_module_stub]),
  (("store/index-server.js", "toStore"), [
    Reqs.lib_store_exports, Reqs.lib_store_tostore_readable, Reqs.lib_store_tostore_writable,
      Reqs.lib_store_tostore_server]),
  (("store/index-server.js", "fromStore"), [
    Reqs.lib_store_exports, Reqs.lib_store_fromstore_setter, Reqs.lib_store_fromstore_server]),
  (("reactivity/index-server.js", "SvelteMap"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_variants_server_builtins]),
  (("reactivity/index-server.js", "SvelteSet"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_variants_server_builtins]),
  (("reactivity/index-server.js", "SvelteDate"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_variants_server_builtins]),
  (("reactivity/index-server.js", "SvelteURL"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_variants_server_builtins]),
  (("reactivity/index-server.js", "SvelteURLSearchParams"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_variants_server_builtins]),
  (("reactivity/index-server.js", "MediaQuery"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_mediaquery_server]),
  (("reactivity/index-server.js", "createSubscriber"), [
    Reqs.lib_reactivity_exports, Reqs.lib_reactivity_subscriber_server])]

/-- What the specification requires of each export in the client runtime (conformance.runtime.exports): the
    module, the name, `typeof` of the value, and the ids of the requirements of the clauses that specify its behavior. -/
def clientRequired : List Export := [
  ⟨"svelte", "mount", "function", [
    "component.mount.target", "component.mount.anchor", "component.mount.props", "component.mount.context",
      "component.mount.context-parent", "component.mount.intro", "component.mount.returns",
      "component.mount.effects-deferred", "api.mount.other-document", "api.mount.throw",
      "api.mount.throw-cleanup", "api.mount.context-copy", "api.mount.multiple", "context.mount-isolation",
      "transition.intro.mount-option", "async.initial.root-waits", "props.bound.own-setter",
      "props.bound.state-proxy", "reactivity.error.creation", "svelte-boundary.no-handler",
      "renderer.mount.target", "renderer.mount.anchor", "renderer.mount.unmount",
      "renderer.mount.props-exports", "renderer.mount.context", "renderer.mount.identity",
      "renderer.mount.class-component", "renderer.cross.connection-error", "renderer.cross.mount-dom-target",
      "renderer.cross.mount-dom-component", "api.misuse.legacy-methods", "legacy.on.mount-events",
      "legacy.api.v4.mount", "legacy.api.v4.mount-on", "component.function.wrapper", "context.mount-option",
      "transition.intro.after-mount", "transition.intro.async", "host.not-custom-element",
      "async.script.exports", "effect.timing.mount", "event.special.failed-mount-teardown",
      "event.delegate.root-listener-order",
      "source.interface.default-export", "ce.compile.accessors", "ce.slot.regular-instance",
      "svelte-boundary.catch.render", "svelte-head.title.client-several", "event.delegate.late-registration",
      "ce.compile.accessor-sync", "ce.compile.accessor-fallback", "ce.compile.accessor-legacy-undefined",
      "source.interface.module-exports-not-instance"]⟩,
  ⟨"svelte", "unmount", "function", [
    "component.unmount", "component.unmount.no-residue", "component.unmount.promise", "component.unmount.outro",
      "component.unmount.outro-none", "component.unmount.not-mounted", "api.unmount.hydrated",
      "api.mount.multiple", "effect.teardown.destroy", "reactivity.error.teardown-no-boundary",
      "renderer.mount.unmount"]⟩,
  ⟨"svelte", "flushSync", "function", [
    "batch.flushsync.applies", "batch.flushsync.idle", "batch.flushsync.callback",
      "batch.flushsync.falsy-callback", "batch.flushsync.callback-throws", "batch.flushsync.nested",
      "batch.inv.flush-completeness", "reactivity.inv.no-lost-updates", "reactivity.inv.termination",
      "reactivity.inv.batching", "reactivity.error.effect-no-boundary",
      "reactivity.error.effect-no-boundary-ends-flush", "batch.depth-exceeded",
      "svelte-boundary.timing", "svelte-boundary.no-handler-update", "svelte-boundary.hydrate.pending",
      "effect.order.rounds", "effect.timing.microtask", "batch.microtask", "transition.fn.deferred",
      "animate.run", "event.managed.pointer-timing", "reactivity.effect.teardown-previous-values",
      "reactivity.effect.teardown-own-writes", "reactivity.inv.teardown-view"]⟩,
  ⟨"svelte", "tick", "function", [
    "tick.applies-pending", "tick.idle", "batch.inv.flush-completeness", "reactivity.error.effect-no-boundary",
      "batch.depth-exceeded"]⟩,
  ⟨"svelte", "settled", "function", [
    "batch.settled", "batch.settled-idle", "async.settled.resolves", "async.settled.merged",
      "async.settled.idle", "batch.inv.flush-completeness"]⟩,
  ⟨"svelte", "untrack", "function", [
    "untrack.reads", "untrack.returns", "untrack.nested", "untrack.throws", "untrack.inv.untracked",
      "derived.deps.untrack", "state.unsafe-mutation.untrack", "reactivity.set.unsafe-mutation.untracked",
      "reactivity.get.tracks",
      "state.unsafe-mutation.derived", "state.unsafe-mutation.proxy", "state.unsafe-mutation.template",
      "state.unsafe-mutation.eager", "reactivity.set.unsafe-mutation.derived",
      "reactivity.set.unsafe-mutation.block", "reactivity.set.unsafe-mutation.eager", "effect.tracking",
      "reactivity.inv.no-spurious-reruns", "if.test-reevaluation"]⟩,
  ⟨"svelte", "onMount", "function", [
    "lifecycle.during-init", "lifecycle.outside", "lifecycle.onmount.timing", "lifecycle.onmount.order",
      "lifecycle.onmount.effect", "lifecycle.onmount.untracked", "lifecycle.onmount.cleanup",
      "component.instance.effects-order", "component.mount.effects-deferred", "component.mount.context-parent",
      "hydrate.effects", "legacy.lifecycle.order", "legacy.lifecycle.nesting", "renderer.construct.effects",
      "ce.lifecycle.no-flush", "ce.compile.css-before-effects"]⟩,
  ⟨"svelte", "onDestroy", "function", [
    "lifecycle.during-init", "lifecycle.outside", "lifecycle.ondestroy", "lifecycle.ondestroy.order",
      "lifecycle.ondestroy.after-removal", "component.unmount", "bind.this.destroy-timing",
      "transition.outro.teardown-view", "renderer.construct.effects",
      "ce.lifecycle.destroy"]⟩,
  ⟨"svelte", "getContext", "function", [
    "context.get", "context.get.missing", "context.get.nearest", "context.set", "context.set.own-component",
      "context.set.no-effect-on-ancestors", "context.key", "context.parent.render-tree",
      "context.snippet-content", "context.in-reaction", "context.outside", "context.mount-option",
      "context.mount-isolation", "component.mount.context", "component.mount.context-parent",
      "derived.component-context", "async.script.context-restored", "decl.await.context",
      "ce.lifecycle.no-context"]⟩,
  ⟨"svelte", "setContext", "function", [
    "context.set", "context.set.returns", "context.set.own-component", "context.set.no-effect-on-ancestors",
      "context.set.after-init", "context.key", "context.outside", "context.mount-option",
      "async.script.set-context", "async.script.context-restored", "api.mount.context-copy"]⟩,
  ⟨"svelte", "hasContext", "function", [
    "context.has", "context.key", "context.parent.render-tree", "context.snippet-content",
      "context.in-reaction", "context.outside", "context.mount-option", "context.mount-isolation"]⟩,
  ⟨"svelte", "getAllContexts", "function", [
    "context.all", "context.key", "context.parent.render-tree", "context.snippet-content",
      "context.in-reaction", "context.outside", "context.mount-option", "context.mount-isolation"]⟩,
  ⟨"svelte", "createContext", "function", [
    "context.create", "context.create.key", "context.create.set", "context.create.get", "context.create.has",
      "context.create.missing"]⟩,
  ⟨"svelte", "createRawSnippet", "function", [
    "snippet.raw.render", "snippet.raw.getters", "snippet.raw.setup", "snippet.raw.teardown",
      "snippet.raw.not-reactive", "snippet.raw.single-element", "snippet.raw.hydrate", "renderer.snippet.raw"]⟩,
  ⟨"svelte", "getAbortSignal", "function", [
    "reactivity.abort.same-run", "reactivity.abort.rerun", "reactivity.abort.reason",
      "reactivity.abort.destroy", "reactivity.abort.derived-owned", "reactivity.abort.listener-writes",
      "reactivity.abort.disconnect", "async.abort.rerun", "async.abort.discard-outcome",
      "async.abort.fork-speculative", "async.abort.fork-discard", "async.abort.fork-commit",
      "async.abort.destroy", "async.abort.effect", "async.abort.reason", "async.abort.outside-reaction",
      "async.abort.after-await"]⟩,
  ⟨"svelte", "hydrate", "function", [
    "api.hydrate.adopt", "api.hydrate.interactive", "api.hydrate.returns", "api.hydrate.options",
      "api.hydrate.recover-intro", "api.hydrate.surrounding", "api.hydrate.no-output",
      "api.hydrate.no-output-no-recover", "api.hydrate.mismatch-recover", "api.hydrate.recover-cleanup",
      "api.hydrate.mismatch-no-recover", "api.hydrate.mismatch-async", "api.hydrate.user-exception",
      "api.hydrate.user-exception-no-recover", "api.hydrate.svelte-error", "component.mount.returns",
      "transition.intro.hydrate-option", "api.unmount.hydrated", "hydrate.effects", "hydrate.mismatch.warning",
      "svelte-boundary.hydrate.failed-onerror", "svelte-boundary.hydrate.mismatch", "renderer.server.hydrate",
      "async.hydrate.resolved", "async.hydrate.pending", "api.misuse.legacy-methods", "legacy.on.mount-events",
      "legacy.api.v4.mount", "legacy.api.v4.mount-on", "component.function.wrapper", "context.mount-option",
      "transition.intro.after-mount", "transition.intro.async", "host.not-custom-element",
      "async.script.exports", "effect.timing.mount", "event.special.failed-mount-teardown",
      "event.delegate.root-listener-order",
      "source.interface.default-export", "ce.compile.accessors", "ce.slot.regular-instance",
      "svelte-boundary.hydrate.pending", "svelte-head.title.client-several",
      "ce.compile.accessor-sync", "ce.compile.accessor-fallback", "ce.compile.accessor-legacy-undefined",
      "source.interface.module-exports-not-instance"]⟩,
  ⟨"svelte", "createEventDispatcher", "function", [
    "legacy.dispatcher.dispatch", "legacy.dispatcher.result", "legacy.dispatcher.options",
      "legacy.dispatcher.outside", "ce.event.dispatcher"]⟩,
  ⟨"svelte", "beforeUpdate", "function", [
    "legacy.lifecycle.before-update", "legacy.lifecycle.order", "legacy.lifecycle.reactive-before",
      "legacy.lifecycle.nesting", "legacy.lifecycle.triggers", "legacy.lifecycle.store",
      "legacy.lifecycle.update-signals", "legacy.lifecycle.immutable-props", "legacy.lifecycle.self-write",
      "lifecycle.outside", "lifecycle.legacy-only"]⟩,
  ⟨"svelte", "afterUpdate", "function", [
    "legacy.lifecycle.after-update", "legacy.lifecycle.order", "legacy.lifecycle.reactive-before",
      "legacy.lifecycle.nesting", "legacy.lifecycle.triggers", "legacy.lifecycle.store",
      "legacy.lifecycle.update-signals", "legacy.lifecycle.immutable-props", "legacy.lifecycle.self-write",
      "lifecycle.outside", "lifecycle.legacy-only"]⟩,
  ⟨"svelte", "fork", "function", [
    "async.fork.speculative", "async.fork.reverted", "async.fork.commit", "async.fork.commit-promise",
      "async.fork.commit-order", "async.fork.commit-superseded", "async.fork.commit-again",
      "async.fork.discard", "async.fork.discard-after-commit", "async.fork.commit-discarded",
      "async.fork.timing", "async.fork.throws", "async.abort.fork-speculative", "async.abort.fork-discard",
      "async.abort.fork-commit", "async.eager.fork", "diag.experimental_async_required.fork"]⟩,
  ⟨"svelte", "hydratable", "function", [
    "api.hydratable.client.transferred", "api.hydratable.client.not-hydrating",
      "api.hydratable.client.missing-dev", "api.hydratable.client.missing-prod",
      "diag.experimental_async_required.hydratable"]⟩,
  ⟨"svelte/server", "render", "function", [
    "api.render.props", "api.render.props-default", "api.render.context", "api.render.context-copy",
      "api.render.id-prefix", "api.render.id-prefix-invalid", "api.render.csp-invalid", "api.render.result",
      "api.render.html-alias", "api.render.thenable", "api.render.sync-mode-await",
      "api.render.html-deprecated", "api.render.hashes", "api.render.throw", "api.render.independent",
      "async.ssr.concurrent", "async.ssr.order", "async.ssr.await-render", "async.ssr.script",
      "async.ssr.pending", "async.ssr.sync-invalid", "async.ssr.sync-independent-step",
      "async.ssr.sync-pending", "async.ssr.effect-pending", "async.ssr.error-failed", "async.ssr.error-rejects",
      "ssr.render.ondestroy-before-abort", "ssr.render.ondestroy-throw", "ssr.render.ondestroy-throw-failed",
      "component.function.wrapper", "context.mount-option", "svelte-boundary.server.content",
      "svelte-boundary.server.no-failed", "svelte-boundary.server.nested",
      "svelte-boundary.server.default-rethrow", "svelte-boundary.server.failed",
      "svelte-boundary.server.failed-head", "svelte-boundary.server.failed-throws",
      "svelte-boundary.server.transform-throws", "svelte-boundary.server.transform-promise",
      "svelte-boundary.server.pending", "svelte-boundary.server.pending-nullish",
      "svelte-boundary.server.failed-serialization", "svelte-head.server", "renderer.server.renders-nothing",
      "renderer.server.no-script"]⟩,
  ⟨"svelte/legacy", "asClassComponent", "function", [
    "legacy.api.as-class-component", "legacy.api.create-class-component",
      "legacy.api.create-class-component-sync", "legacy.api.v4.set", "legacy.api.v4.on", "legacy.api.v4.destroy"]⟩,
  ⟨"svelte/legacy", "createClassComponent", "function", [
    "legacy.api.create-class-component", "legacy.api.create-class-component-sync", "legacy.api.v4.set",
      "legacy.api.v4.on", "legacy.api.v4.destroy"]⟩,
  ⟨"svelte/legacy", "run", "function", [
    "legacy.api.run", "legacy.api.run-recursive"]⟩,
  ⟨"svelte/legacy", "handlers", "function", [
    "legacy.api.handlers"]⟩,
  ⟨"svelte/legacy", "createBubbler", "function", [
    "legacy.api.create-bubbler"]⟩,
  ⟨"svelte/legacy", "preventDefault", "function", [
    "legacy.api.modifiers"]⟩,
  ⟨"svelte/legacy", "stopPropagation", "function", [
    "legacy.api.modifiers"]⟩,
  ⟨"svelte/legacy", "stopImmediatePropagation", "function", [
    "legacy.api.modifiers"]⟩,
  ⟨"svelte/legacy", "self", "function", [
    "legacy.api.modifiers"]⟩,
  ⟨"svelte/legacy", "trusted", "function", [
    "legacy.api.modifiers"]⟩,
  ⟨"svelte/legacy", "once", "function", [
    "legacy.api.modifiers"]⟩,
  ⟨"svelte/legacy", "passive", "function", [
    "legacy.api.passive"]⟩,
  ⟨"svelte/legacy", "nonpassive", "function", [
    "legacy.api.passive"]⟩,
  ⟨"svelte/renderer", "createRenderer", "function", [
    "renderer.module.create-renderer", "renderer.interface.operations"]⟩,
  ⟨"svelte/store", "writable", "function", [
    "lib.store.exports", "lib.store.queue.reentrant", "lib.store.queue.snapshot", "lib.store.safe-not-equal",
      "lib.store.writable.shape", "lib.store.writable.initial", "lib.store.writable.set",
      "lib.store.writable.order", "lib.store.writable.invalidate", "lib.store.writable.idle-set",
      "lib.store.writable.update", "lib.store.writable.start", "lib.store.writable.start-set",
      "lib.store.writable.stop", "lib.store.writable.stop-result", "lib.store.writable.invalidate-unsubscribe",
      "lib.store.writable.invalidate-subscribe", "lib.store.writable.invalidate-set",
      "lib.store.writable.unsubscribe-idempotent"]⟩,
  ⟨"svelte/store", "readable", "function", [
    "lib.store.exports", "lib.store.readable", "lib.store.queue.reentrant", "lib.store.queue.snapshot",
      "lib.store.safe-not-equal", "lib.store.writable.shape", "lib.store.writable.initial",
      "lib.store.writable.set", "lib.store.writable.order", "lib.store.writable.invalidate",
      "lib.store.writable.idle-set", "lib.store.writable.update", "lib.store.writable.start",
      "lib.store.writable.start-set", "lib.store.writable.stop", "lib.store.writable.stop-result",
      "lib.store.writable.invalidate-unsubscribe", "lib.store.writable.invalidate-subscribe",
      "lib.store.writable.invalidate-set", "lib.store.writable.unsubscribe-idempotent"]⟩,
  ⟨"svelte/store", "derived", "function", [
    "lib.store.exports", "lib.store.queue.reentrant", "lib.store.queue.snapshot", "lib.store.safe-not-equal",
      "lib.store.subscribe-to-store", "lib.store.untracked-subscribe", "lib.store.derived.single",
      "lib.store.derived.array", "lib.store.derived.auto", "lib.store.derived.manual",
      "lib.store.derived.cleanup", "lib.store.derived.lazy", "lib.store.derived.stopped",
      "lib.store.derived.glitch-free", "lib.store.derived.reentrant-write", "lib.store.derived.unequal-paths",
      "lib.store.derived.restart", "lib.store.derived.falsy"]⟩,
  ⟨"svelte/store", "readonly", "function", [
    "lib.store.exports", "lib.store.readonly"]⟩,
  ⟨"svelte/store", "get", "function", [
    "lib.store.exports", "lib.store.get", "lib.store.subscribe-to-store", "lib.store.untracked-subscribe"]⟩,
  ⟨"svelte/store", "toStore", "function", [
    "lib.store.exports", "lib.store.tostore.readable", "lib.store.tostore.initial",
      "lib.store.tostore.outlives-parent", "lib.store.tostore.update", "lib.store.tostore.writable"]⟩,
  ⟨"svelte/store", "fromStore", "function", [
    "lib.store.exports", "lib.store.fromstore.untracked", "lib.store.fromstore.reactive",
      "lib.store.fromstore.setter"]⟩,
  ⟨"svelte/reactivity", "SvelteMap", "function", [
    "lib.reactivity.exports", "lib.reactivity.builtins.subclass", "lib.reactivity.builtins.untracked",
      "lib.reactivity.builtins.brand", "lib.reactivity.owned.derived", "lib.reactivity.owned.effect",
      "lib.reactivity.unsafe-mutation", "lib.reactivity.builtins.shallow", "lib.reactivity.builtins.iterators",
      "lib.reactivity.map.constructor", "lib.reactivity.map.constructor-invalid",
      "lib.reactivity.map.constructor-unvalidated", "lib.reactivity.map.get-present",
      "lib.reactivity.map.get-present-isolated", "lib.reactivity.map.get-absent", "lib.reactivity.map.keys",
      "lib.reactivity.map.values", "lib.reactivity.map.size", "lib.reactivity.map.set-same",
      "lib.reactivity.map.set-nan", "lib.reactivity.map.set-returns", "lib.reactivity.map.delete-absent",
      "lib.reactivity.map.write-one-change", "lib.reactivity.map.clear-empty", "lib.reactivity.map.getorinsert",
      "lib.reactivity.map.getorinsertcomputed", "lib.reactivity.map.getorinsertcomputed-callable",
      "lib.reactivity.map.getorinsert-tracks"]⟩,
  ⟨"svelte/reactivity", "SvelteSet", "function", [
    "lib.reactivity.exports", "lib.reactivity.builtins.subclass", "lib.reactivity.builtins.untracked",
      "lib.reactivity.builtins.brand", "lib.reactivity.owned.derived", "lib.reactivity.owned.effect",
      "lib.reactivity.unsafe-mutation", "lib.reactivity.builtins.shallow", "lib.reactivity.builtins.iterators",
      "lib.reactivity.set.constructor", "lib.reactivity.set.constructor-unvalidated",
      "lib.reactivity.set.has-present", "lib.reactivity.set.has-absent", "lib.reactivity.set.iterate",
      "lib.reactivity.set.size", "lib.reactivity.set.set-methods", "lib.reactivity.set.set-like-result",
      "lib.reactivity.set.add-present", "lib.reactivity.set.delete-absent",
      "lib.reactivity.set.methods-installed"]⟩,
  ⟨"svelte/reactivity", "SvelteDate", "function", [
    "lib.reactivity.exports", "lib.reactivity.builtins.subclass", "lib.reactivity.builtins.untracked",
      "lib.reactivity.builtins.brand", "lib.reactivity.owned.derived", "lib.reactivity.owned.effect",
      "lib.reactivity.unsafe-mutation", "lib.reactivity.date.constructor", "lib.reactivity.date.getter",
      "lib.reactivity.date.getter-isolated", "lib.reactivity.date.getter-read-between",
      "lib.reactivity.date.getter-args", "lib.reactivity.date.coercion", "lib.reactivity.date.shared",
      "lib.reactivity.date.setter-returns", "lib.reactivity.date.setter-same", "lib.reactivity.date.invalid",
      "lib.reactivity.date.methods-installed", "lib.reactivity.date.other-properties"]⟩,
  ⟨"svelte/reactivity", "SvelteURL", "function", [
    "lib.reactivity.exports", "lib.reactivity.builtins.subclass", "lib.reactivity.builtins.untracked",
      "lib.reactivity.builtins.brand", "lib.reactivity.owned.derived", "lib.reactivity.owned.effect",
      "lib.reactivity.unsafe-mutation", "lib.reactivity.url.constructor", "lib.reactivity.url.component",
      "lib.reactivity.url.composite", "lib.reactivity.url.search-params-identity",
      "lib.reactivity.url.set-same", "lib.reactivity.url.protocol-port", "lib.reactivity.url.url-to-params",
      "lib.reactivity.url.params-to-url"]⟩,
  ⟨"svelte/reactivity", "SvelteURLSearchParams", "function", [
    "lib.reactivity.exports", "lib.reactivity.builtins.subclass", "lib.reactivity.builtins.untracked",
      "lib.reactivity.builtins.brand", "lib.reactivity.owned.derived", "lib.reactivity.owned.effect",
      "lib.reactivity.unsafe-mutation", "lib.reactivity.params.constructor", "lib.reactivity.params.read",
      "lib.reactivity.params.no-change", "lib.reactivity.params.set-collapse",
      "lib.reactivity.params.write-no-read"]⟩,
  ⟨"svelte/reactivity", "MediaQuery", "function", [
    "lib.reactivity.exports", "lib.reactivity.mediaquery.normalize", "lib.reactivity.mediaquery.construct",
      "lib.reactivity.mediaquery.current", "lib.reactivity.mediaquery.reactive",
      "lib.reactivity.mediaquery.listener"]⟩,
  ⟨"svelte/reactivity", "createSubscriber", "function", [
    "lib.reactivity.exports", "lib.reactivity.subscriber.untracked", "lib.reactivity.subscriber.start",
      "lib.reactivity.subscriber.shared", "lib.reactivity.subscriber.update",
      "lib.reactivity.subscriber.update-unsafe", "lib.reactivity.subscriber.start-untracked",
      "lib.reactivity.subscriber.stop", "lib.reactivity.subscriber.rerun",
      "lib.reactivity.subscriber.resubscribe-derived"]⟩,
  ⟨"svelte/reactivity/window", "scrollX", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.scroll", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "scrollY", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.scroll", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "innerWidth", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.resize", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "innerHeight", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.resize", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "outerWidth", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.resize", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "outerHeight", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.resize", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "screenLeft", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.screen", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "screenTop", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.screen", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "online", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.online", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "devicePixelRatio", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.dpr", "lib.window.server"]⟩,
  ⟨"svelte/motion", "Spring", "function", [
    "lib.motion.exports", "lib.motion.unsafe-mutation", "lib.motion.unsafe-mutation.accessors",
      "lib.motion.unsafe-mutation.server", "lib.motion.spring.defaults", "lib.motion.spring.options",
      "lib.motion.spring.accessors", "lib.motion.spring.current-readonly", "lib.motion.spring.target-setter",
      "lib.motion.spring.reactive", "lib.motion.spring.set-options", "lib.motion.spring.set-target",
      "lib.motion.spring.instant", "lib.motion.spring.undefined-current", "lib.motion.spring.step",
      "lib.motion.spring.dt-clamp", "lib.motion.spring.dt-zero", "lib.motion.spring.settle",
      "lib.motion.spring.continue", "lib.motion.spring.live-params", "lib.motion.spring.compound",
      "lib.motion.spring.shape", "lib.motion.spring.date", "lib.motion.spring.invalid-type",
      "lib.motion.spring.promise", "lib.motion.spring.promise-reject", "lib.motion.spring.momentum",
      "lib.motion.spring.momentum-persist", "lib.motion.spring.of", "lib.motion.spring.of-options",
      "lib.motion.frame.next-frame", "lib.motion.frame.abort"]⟩,
  ⟨"svelte/motion", "Tween", "function", [
    "lib.motion.exports", "lib.motion.unsafe-mutation", "lib.motion.unsafe-mutation.accessors",
      "lib.motion.unsafe-mutation.server", "lib.motion.tween.defaults", "lib.motion.tween.options-merge",
      "lib.motion.tween.set-target", "lib.motion.tween.nullish-current", "lib.motion.tween.frames",
      "lib.motion.tween.end", "lib.motion.tween.duration-zero", "lib.motion.tween.duration-fn",
      "lib.motion.tween.delay", "lib.motion.tween.supersede", "lib.motion.tween.interpolate-option",
      "lib.motion.tween.current-readonly", "lib.motion.tween.target-setter", "lib.motion.tween.reactive",
      "lib.motion.tween.of", "lib.motion.interpolate.number", "lib.motion.interpolate.same",
      "lib.motion.interpolate.date", "lib.motion.interpolate.array", "lib.motion.interpolate.object",
      "lib.motion.interpolate.snap", "lib.motion.interpolate.type-mismatch", "lib.motion.interpolate.null",
      "lib.motion.interpolate.new-entries", "lib.motion.frame.next-frame", "lib.motion.frame.abort"]⟩,
  ⟨"svelte/motion", "spring", "function", [
    "lib.motion.exports", "lib.motion.legacy.spring.set-options", "lib.motion.legacy.spring.store",
      "lib.motion.legacy.spring.params", "lib.motion.legacy.spring.step", "lib.motion.legacy.spring.immediate",
      "lib.motion.legacy.spring.soft", "lib.motion.legacy.spring.update", "lib.motion.legacy.spring.promise",
      "lib.motion.frame.next-frame", "lib.motion.frame.abort"]⟩,
  ⟨"svelte/motion", "tweened", "function", [
    "lib.motion.exports", "lib.motion.legacy.tweened.store", "lib.motion.legacy.tweened.frames",
      "lib.motion.legacy.tweened.immediate", "lib.motion.legacy.tweened.update",
      "lib.motion.legacy.tweened.promise", "lib.motion.interpolate.number", "lib.motion.interpolate.same",
      "lib.motion.interpolate.date", "lib.motion.interpolate.array", "lib.motion.interpolate.object",
      "lib.motion.interpolate.snap", "lib.motion.interpolate.type-mismatch", "lib.motion.interpolate.null",
      "lib.motion.interpolate.new-entries", "lib.motion.frame.next-frame", "lib.motion.frame.abort"]⟩,
  ⟨"svelte/motion", "prefersReducedMotion", "object", [
    "lib.motion.exports", "lib.motion.reduced.instance", "lib.motion.reduced.current",
      "lib.motion.reduced.reactive", "lib.motion.reduced.server"]⟩,
  ⟨"svelte/transition", "fade", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.fade.config", "lib.transition.fade.css",
      "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "blur", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.css-unit", "lib.transition.blur.config",
      "lib.transition.blur.css", "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "fly", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.css-unit", "lib.transition.fly.config",
      "lib.transition.fly.css", "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "slide", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.slide.config", "lib.transition.slide.css",
      "lib.transition.slide.axis-x", "lib.transition.slide.unresolved", "lib.transition.slide.warning",
      "lib.transition.slide.warning-once", "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "scale", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.scale.config", "lib.transition.scale.css",
      "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "draw", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.draw.config", "lib.transition.draw.length",
      "lib.transition.draw.duration", "lib.transition.draw.css", "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "crossfade", "function", [
    "lib.transition.exports", "lib.transition.crossfade.pair", "lib.transition.crossfade.counterpart",
      "lib.transition.crossfade.css", "lib.transition.crossfade.params", "lib.transition.crossfade.fallback",
      "lib.transition.crossfade.no-fallback", "lib.transition.crossfade.directive", "lib.transition.directive"]⟩,
  ⟨"svelte/animate", "flip", "function", [
    "lib.animate.exports", "lib.animate.flip.config", "lib.animate.flip.translate", "lib.animate.flip.scale",
      "lib.animate.flip.zoom", "lib.animate.flip.duration", "lib.animate.flip.css", "lib.animate.flip.directive"]⟩,
  ⟨"svelte/easing", "linear", "function", [
    "lib.easing.exports", "lib.easing.linear"]⟩,
  ⟨"svelte/easing", "backIn", "function", [
    "lib.easing.exports", "lib.easing.back"]⟩,
  ⟨"svelte/easing", "backOut", "function", [
    "lib.easing.exports", "lib.easing.back"]⟩,
  ⟨"svelte/easing", "backInOut", "function", [
    "lib.easing.exports", "lib.easing.back"]⟩,
  ⟨"svelte/easing", "bounceIn", "function", [
    "lib.easing.exports", "lib.easing.bounce"]⟩,
  ⟨"svelte/easing", "bounceOut", "function", [
    "lib.easing.exports", "lib.easing.bounce"]⟩,
  ⟨"svelte/easing", "bounceInOut", "function", [
    "lib.easing.exports", "lib.easing.bounce"]⟩,
  ⟨"svelte/easing", "circIn", "function", [
    "lib.easing.exports", "lib.easing.circ"]⟩,
  ⟨"svelte/easing", "circOut", "function", [
    "lib.easing.exports", "lib.easing.circ"]⟩,
  ⟨"svelte/easing", "circInOut", "function", [
    "lib.easing.exports", "lib.easing.circ"]⟩,
  ⟨"svelte/easing", "cubicIn", "function", [
    "lib.easing.exports", "lib.easing.cubic"]⟩,
  ⟨"svelte/easing", "cubicOut", "function", [
    "lib.easing.exports", "lib.easing.cubic"]⟩,
  ⟨"svelte/easing", "cubicInOut", "function", [
    "lib.easing.exports", "lib.easing.cubic"]⟩,
  ⟨"svelte/easing", "elasticIn", "function", [
    "lib.easing.exports", "lib.easing.elastic"]⟩,
  ⟨"svelte/easing", "elasticOut", "function", [
    "lib.easing.exports", "lib.easing.elastic"]⟩,
  ⟨"svelte/easing", "elasticInOut", "function", [
    "lib.easing.exports", "lib.easing.elastic"]⟩,
  ⟨"svelte/easing", "expoIn", "function", [
    "lib.easing.exports", "lib.easing.expo"]⟩,
  ⟨"svelte/easing", "expoOut", "function", [
    "lib.easing.exports", "lib.easing.expo"]⟩,
  ⟨"svelte/easing", "expoInOut", "function", [
    "lib.easing.exports", "lib.easing.expo"]⟩,
  ⟨"svelte/easing", "quadIn", "function", [
    "lib.easing.exports", "lib.easing.quad"]⟩,
  ⟨"svelte/easing", "quadOut", "function", [
    "lib.easing.exports", "lib.easing.quad"]⟩,
  ⟨"svelte/easing", "quadInOut", "function", [
    "lib.easing.exports", "lib.easing.quad"]⟩,
  ⟨"svelte/easing", "quartIn", "function", [
    "lib.easing.exports", "lib.easing.quart"]⟩,
  ⟨"svelte/easing", "quartOut", "function", [
    "lib.easing.exports", "lib.easing.quart"]⟩,
  ⟨"svelte/easing", "quartInOut", "function", [
    "lib.easing.exports", "lib.easing.quart"]⟩,
  ⟨"svelte/easing", "quintIn", "function", [
    "lib.easing.exports", "lib.easing.quint"]⟩,
  ⟨"svelte/easing", "quintOut", "function", [
    "lib.easing.exports", "lib.easing.quint"]⟩,
  ⟨"svelte/easing", "quintInOut", "function", [
    "lib.easing.exports", "lib.easing.quint"]⟩,
  ⟨"svelte/easing", "sineIn", "function", [
    "lib.easing.exports", "lib.easing.sine"]⟩,
  ⟨"svelte/easing", "sineOut", "function", [
    "lib.easing.exports", "lib.easing.sine"]⟩,
  ⟨"svelte/easing", "sineInOut", "function", [
    "lib.easing.exports", "lib.easing.sine"]⟩,
  ⟨"svelte/events", "on", "function", [
    "lib.events.exports", "lib.events.on.listener", "lib.events.on.remove", "lib.events.on.order",
      "lib.events.on.stop", "lib.events.on.options", "lib.events.on.capture", "lib.events.on.untracked"]⟩,
  ⟨"svelte/attachments", "createAttachmentKey", "function", [
    "lib.attachments.exports", "lib.attachments.key.symbol", "lib.attachments.key.spread"]⟩,
  ⟨"svelte/attachments", "fromAction", "function", [
    "lib.attachments.exports", "lib.attachments.from-action.call", "lib.attachments.from-action.untracked",
      "lib.attachments.from-action.update", "lib.attachments.from-action.update-after-blocks",
      "lib.attachments.from-action.no-update", "lib.attachments.from-action.destroy",
      "lib.attachments.from-action.not-method", "lib.attachments.from-action.result"]⟩]

/-- What the specification requires of each export in the server runtime (conformance.runtime.exports): the
    module, the name, `typeof` of the value, and the ids of the requirements of the clauses that specify its behavior. -/
def serverRequired : List Export := [
  ⟨"svelte", "mount", "function", [
    "component.mount.server"]⟩,
  ⟨"svelte", "unmount", "function", [
    "component.mount.server"]⟩,
  ⟨"svelte", "flushSync", "function", [
    "reactivity.server.flushsync"]⟩,
  ⟨"svelte", "tick", "function", [
    "reactivity.server.tick"]⟩,
  ⟨"svelte", "settled", "function", [
    "reactivity.server.settled"]⟩,
  ⟨"svelte", "untrack", "function", [
    "reactivity.server.untrack"]⟩,
  ⟨"svelte", "onMount", "function", [
    "lifecycle.onmount.server"]⟩,
  ⟨"svelte", "onDestroy", "function", [
    "lifecycle.ondestroy.server", "ssr.render.ondestroy-before-abort", "ssr.render.ondestroy-throw",
      "ssr.render.ondestroy-throw-failed"]⟩,
  ⟨"svelte", "getContext", "function", [
    "context.get", "context.get.missing", "context.get.nearest", "context.set", "context.set.own-component",
      "context.set.no-effect-on-ancestors", "context.key", "context.parent.render-tree",
      "context.snippet-content", "context.in-reaction", "context.outside", "api.render.context"]⟩,
  ⟨"svelte", "setContext", "function", [
    "context.set", "context.set.returns", "context.set.own-component", "context.set.no-effect-on-ancestors",
      "context.set.after-init", "context.key", "context.outside", "async.script.set-context",
      "api.render.context-copy"]⟩,
  ⟨"svelte", "hasContext", "function", [
    "context.has", "context.key", "context.parent.render-tree", "context.snippet-content",
      "context.in-reaction", "context.outside", "api.render.context"]⟩,
  ⟨"svelte", "getAllContexts", "function", [
    "context.all", "context.key", "context.parent.render-tree", "context.snippet-content",
      "context.in-reaction", "context.outside", "api.render.context"]⟩,
  ⟨"svelte", "createContext", "function", [
    "context.create", "context.create.key", "context.create.set", "context.create.get", "context.create.has",
      "context.create.missing"]⟩,
  ⟨"svelte", "createRawSnippet", "function", [
    "snippet.raw.server"]⟩,
  ⟨"svelte", "getAbortSignal", "function", [
    "reactivity.server.abort-signal", "async.ssr.abort-signal", "async.ssr.abort-signal-outside-render"]⟩,
  ⟨"svelte", "hydrate", "function", [
    "component.mount.server"]⟩,
  ⟨"svelte", "createEventDispatcher", "function", [
    "legacy.dispatcher.server"]⟩,
  ⟨"svelte", "beforeUpdate", "function", [
    "legacy.lifecycle.server", "lifecycle.legacy-only"]⟩,
  ⟨"svelte", "afterUpdate", "function", [
    "legacy.lifecycle.server", "lifecycle.legacy-only"]⟩,
  ⟨"svelte", "fork", "function", [
    "async.fork.server"]⟩,
  ⟨"svelte", "hydratable", "function", [
    "api.hydratable.server.value", "api.hydratable.server.same-key", "api.hydratable.server.same-key-throws",
      "api.hydratable.server.clobbering", "api.hydratable.server.clobbering-equal",
      "api.hydratable.server.context", "api.hydratable.server.async-context", "api.hydratable.server.isolation",
      "api.hydratable.server.script", "api.hydratable.server.promise", "api.hydratable.server.rejected",
      "api.hydratable.server.unserializable", "api.hydratable.server.unserializable-promise",
      "api.hydratable.server.unresolved", "api.hydratable.server.escape", "api.hydratable.csp.nonce",
      "api.hydratable.csp.nonce-empty", "api.hydratable.csp.hash", "api.hydratable.csp.none",
      "diag.experimental_async_required.hydratable"]⟩,
  ⟨"svelte/server", "render", "function", [
    "api.render.props", "api.render.props-default", "api.render.context", "api.render.context-copy",
      "api.render.id-prefix", "api.render.id-prefix-invalid", "api.render.csp-invalid", "api.render.result",
      "api.render.html-alias", "api.render.thenable", "api.render.sync-mode-await",
      "api.render.html-deprecated", "api.render.hashes", "api.render.throw", "api.render.independent",
      "async.ssr.concurrent", "async.ssr.order", "async.ssr.await-render", "async.ssr.script",
      "async.ssr.pending", "async.ssr.sync-invalid", "async.ssr.sync-independent-step",
      "async.ssr.sync-pending", "async.ssr.effect-pending", "async.ssr.error-failed", "async.ssr.error-rejects",
      "ssr.render.ondestroy-before-abort", "ssr.render.ondestroy-throw", "ssr.render.ondestroy-throw-failed",
      "component.function.wrapper", "context.mount-option", "svelte-boundary.server.content",
      "svelte-boundary.server.no-failed", "svelte-boundary.server.nested",
      "svelte-boundary.server.default-rethrow", "svelte-boundary.server.failed",
      "svelte-boundary.server.failed-head", "svelte-boundary.server.failed-throws",
      "svelte-boundary.server.transform-throws", "svelte-boundary.server.transform-promise",
      "svelte-boundary.server.pending", "svelte-boundary.server.pending-nullish",
      "svelte-boundary.server.failed-serialization", "svelte-head.server", "renderer.server.renders-nothing",
      "renderer.server.no-script",
      "source.interface.default-export", "conformance.profile.ssr", "ce.slot.regular-instance"]⟩,
  ⟨"svelte/legacy", "asClassComponent", "function", [
    "legacy.api.render", "legacy.api.render.options", "legacy.api.render.async"]⟩,
  ⟨"svelte/legacy", "createClassComponent", "function", []⟩,
  ⟨"svelte/legacy", "run", "function", [
    "legacy.api.run"]⟩,
  ⟨"svelte/legacy", "handlers", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "createBubbler", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "preventDefault", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "stopPropagation", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "stopImmediatePropagation", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "self", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "trusted", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "once", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "passive", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/legacy", "nonpassive", "function", [
    "legacy.api.server-stubs"]⟩,
  ⟨"svelte/renderer", "createRenderer", "function", [
    "renderer.server.module-stub"]⟩,
  ⟨"svelte/store", "writable", "function", [
    "lib.store.exports", "lib.store.queue.reentrant", "lib.store.queue.snapshot", "lib.store.safe-not-equal",
      "lib.store.writable.shape", "lib.store.writable.initial", "lib.store.writable.set",
      "lib.store.writable.order", "lib.store.writable.invalidate", "lib.store.writable.idle-set",
      "lib.store.writable.update", "lib.store.writable.start", "lib.store.writable.start-set",
      "lib.store.writable.stop", "lib.store.writable.stop-result", "lib.store.writable.invalidate-unsubscribe",
      "lib.store.writable.invalidate-subscribe", "lib.store.writable.invalidate-set",
      "lib.store.writable.unsubscribe-idempotent"]⟩,
  ⟨"svelte/store", "readable", "function", [
    "lib.store.exports", "lib.store.readable", "lib.store.queue.reentrant", "lib.store.queue.snapshot",
      "lib.store.safe-not-equal", "lib.store.writable.shape", "lib.store.writable.initial",
      "lib.store.writable.set", "lib.store.writable.order", "lib.store.writable.invalidate",
      "lib.store.writable.idle-set", "lib.store.writable.update", "lib.store.writable.start",
      "lib.store.writable.start-set", "lib.store.writable.stop", "lib.store.writable.stop-result",
      "lib.store.writable.invalidate-unsubscribe", "lib.store.writable.invalidate-subscribe",
      "lib.store.writable.invalidate-set", "lib.store.writable.unsubscribe-idempotent"]⟩,
  ⟨"svelte/store", "derived", "function", [
    "lib.store.exports", "lib.store.queue.reentrant", "lib.store.queue.snapshot", "lib.store.safe-not-equal",
      "lib.store.subscribe-to-store", "lib.store.untracked-subscribe", "lib.store.derived.single",
      "lib.store.derived.array", "lib.store.derived.auto", "lib.store.derived.manual",
      "lib.store.derived.cleanup", "lib.store.derived.lazy", "lib.store.derived.stopped",
      "lib.store.derived.glitch-free", "lib.store.derived.reentrant-write", "lib.store.derived.unequal-paths",
      "lib.store.derived.restart", "lib.store.derived.falsy"]⟩,
  ⟨"svelte/store", "readonly", "function", [
    "lib.store.exports", "lib.store.readonly"]⟩,
  ⟨"svelte/store", "get", "function", [
    "lib.store.exports", "lib.store.get", "lib.store.subscribe-to-store", "lib.store.untracked-subscribe"]⟩,
  ⟨"svelte/store", "toStore", "function", [
    "lib.store.exports", "lib.store.tostore.readable", "lib.store.tostore.writable", "lib.store.tostore.server"]⟩,
  ⟨"svelte/store", "fromStore", "function", [
    "lib.store.exports", "lib.store.fromstore.setter", "lib.store.fromstore.server"]⟩,
  ⟨"svelte/reactivity", "SvelteMap", "function", [
    "lib.reactivity.exports", "lib.reactivity.variants.server-builtins"]⟩,
  ⟨"svelte/reactivity", "SvelteSet", "function", [
    "lib.reactivity.exports", "lib.reactivity.variants.server-builtins"]⟩,
  ⟨"svelte/reactivity", "SvelteDate", "function", [
    "lib.reactivity.exports", "lib.reactivity.variants.server-builtins"]⟩,
  ⟨"svelte/reactivity", "SvelteURL", "function", [
    "lib.reactivity.exports", "lib.reactivity.variants.server-builtins"]⟩,
  ⟨"svelte/reactivity", "SvelteURLSearchParams", "function", [
    "lib.reactivity.exports", "lib.reactivity.variants.server-builtins"]⟩,
  ⟨"svelte/reactivity", "MediaQuery", "function", [
    "lib.reactivity.exports", "lib.reactivity.mediaquery.server"]⟩,
  ⟨"svelte/reactivity", "createSubscriber", "function", [
    "lib.reactivity.exports", "lib.reactivity.subscriber.server"]⟩,
  ⟨"svelte/reactivity/window", "scrollX", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.scroll", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "scrollY", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.scroll", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "innerWidth", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.resize", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "innerHeight", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.resize", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "outerWidth", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.resize", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "outerHeight", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.resize", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "screenLeft", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.screen", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "screenTop", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.screen", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "online", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.online", "lib.window.server"]⟩,
  ⟨"svelte/reactivity/window", "devicePixelRatio", "object", [
    "lib.window.exports", "lib.window.value", "lib.window.dpr", "lib.window.server"]⟩,
  ⟨"svelte/motion", "Spring", "function", [
    "lib.motion.exports", "lib.motion.unsafe-mutation", "lib.motion.unsafe-mutation.accessors",
      "lib.motion.unsafe-mutation.server", "lib.motion.spring.defaults", "lib.motion.spring.options",
      "lib.motion.spring.accessors", "lib.motion.spring.current-readonly", "lib.motion.spring.target-setter",
      "lib.motion.spring.reactive", "lib.motion.spring.set-options", "lib.motion.spring.set-target",
      "lib.motion.spring.instant", "lib.motion.spring.undefined-current", "lib.motion.spring.step",
      "lib.motion.spring.dt-clamp", "lib.motion.spring.dt-zero", "lib.motion.spring.settle",
      "lib.motion.spring.continue", "lib.motion.spring.live-params", "lib.motion.spring.compound",
      "lib.motion.spring.shape", "lib.motion.spring.date", "lib.motion.spring.invalid-type",
      "lib.motion.spring.promise", "lib.motion.spring.promise-reject", "lib.motion.spring.momentum",
      "lib.motion.spring.momentum-persist", "lib.motion.spring.of", "lib.motion.spring.of-options",
      "lib.motion.frame.next-frame", "lib.motion.frame.abort"]⟩,
  ⟨"svelte/motion", "Tween", "function", [
    "lib.motion.exports", "lib.motion.unsafe-mutation", "lib.motion.unsafe-mutation.accessors",
      "lib.motion.unsafe-mutation.server", "lib.motion.tween.defaults", "lib.motion.tween.options-merge",
      "lib.motion.tween.set-target", "lib.motion.tween.nullish-current", "lib.motion.tween.frames",
      "lib.motion.tween.end", "lib.motion.tween.duration-zero", "lib.motion.tween.duration-fn",
      "lib.motion.tween.delay", "lib.motion.tween.supersede", "lib.motion.tween.interpolate-option",
      "lib.motion.tween.current-readonly", "lib.motion.tween.target-setter", "lib.motion.tween.reactive",
      "lib.motion.tween.of", "lib.motion.interpolate.number", "lib.motion.interpolate.same",
      "lib.motion.interpolate.date", "lib.motion.interpolate.array", "lib.motion.interpolate.object",
      "lib.motion.interpolate.snap", "lib.motion.interpolate.type-mismatch", "lib.motion.interpolate.null",
      "lib.motion.interpolate.new-entries", "lib.motion.frame.next-frame", "lib.motion.frame.abort"]⟩,
  ⟨"svelte/motion", "spring", "function", [
    "lib.motion.exports", "lib.motion.legacy.spring.set-options", "lib.motion.legacy.spring.store",
      "lib.motion.legacy.spring.params", "lib.motion.legacy.spring.step", "lib.motion.legacy.spring.immediate",
      "lib.motion.legacy.spring.soft", "lib.motion.legacy.spring.update", "lib.motion.legacy.spring.promise",
      "lib.motion.frame.next-frame", "lib.motion.frame.abort"]⟩,
  ⟨"svelte/motion", "tweened", "function", [
    "lib.motion.exports", "lib.motion.legacy.tweened.store", "lib.motion.legacy.tweened.frames",
      "lib.motion.legacy.tweened.immediate", "lib.motion.legacy.tweened.update",
      "lib.motion.legacy.tweened.promise", "lib.motion.interpolate.number", "lib.motion.interpolate.same",
      "lib.motion.interpolate.date", "lib.motion.interpolate.array", "lib.motion.interpolate.object",
      "lib.motion.interpolate.snap", "lib.motion.interpolate.type-mismatch", "lib.motion.interpolate.null",
      "lib.motion.interpolate.new-entries", "lib.motion.frame.next-frame", "lib.motion.frame.abort"]⟩,
  ⟨"svelte/motion", "prefersReducedMotion", "object", [
    "lib.motion.exports", "lib.motion.reduced.instance", "lib.motion.reduced.current",
      "lib.motion.reduced.reactive", "lib.motion.reduced.server"]⟩,
  ⟨"svelte/transition", "fade", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.fade.config", "lib.transition.fade.css",
      "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "blur", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.css-unit", "lib.transition.blur.config",
      "lib.transition.blur.css", "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "fly", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.css-unit", "lib.transition.fly.config",
      "lib.transition.fly.css", "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "slide", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.slide.config", "lib.transition.slide.css",
      "lib.transition.slide.axis-x", "lib.transition.slide.unresolved", "lib.transition.slide.warning",
      "lib.transition.slide.warning-once", "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "scale", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.scale.config", "lib.transition.scale.css",
      "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "draw", "function", [
    "lib.transition.exports", "lib.transition.params-default", "lib.transition.config-shape",
      "lib.transition.computed-at-call", "lib.transition.draw.config", "lib.transition.draw.length",
      "lib.transition.draw.duration", "lib.transition.draw.css", "lib.transition.directive"]⟩,
  ⟨"svelte/transition", "crossfade", "function", [
    "lib.transition.exports", "lib.transition.crossfade.pair", "lib.transition.crossfade.counterpart",
      "lib.transition.crossfade.css", "lib.transition.crossfade.params", "lib.transition.crossfade.fallback",
      "lib.transition.crossfade.no-fallback", "lib.transition.crossfade.directive", "lib.transition.directive"]⟩,
  ⟨"svelte/animate", "flip", "function", [
    "lib.animate.exports", "lib.animate.flip.config", "lib.animate.flip.translate", "lib.animate.flip.scale",
      "lib.animate.flip.zoom", "lib.animate.flip.duration", "lib.animate.flip.css", "lib.animate.flip.directive"]⟩,
  ⟨"svelte/easing", "linear", "function", [
    "lib.easing.exports", "lib.easing.linear"]⟩,
  ⟨"svelte/easing", "backIn", "function", [
    "lib.easing.exports", "lib.easing.back"]⟩,
  ⟨"svelte/easing", "backOut", "function", [
    "lib.easing.exports", "lib.easing.back"]⟩,
  ⟨"svelte/easing", "backInOut", "function", [
    "lib.easing.exports", "lib.easing.back"]⟩,
  ⟨"svelte/easing", "bounceIn", "function", [
    "lib.easing.exports", "lib.easing.bounce"]⟩,
  ⟨"svelte/easing", "bounceOut", "function", [
    "lib.easing.exports", "lib.easing.bounce"]⟩,
  ⟨"svelte/easing", "bounceInOut", "function", [
    "lib.easing.exports", "lib.easing.bounce"]⟩,
  ⟨"svelte/easing", "circIn", "function", [
    "lib.easing.exports", "lib.easing.circ"]⟩,
  ⟨"svelte/easing", "circOut", "function", [
    "lib.easing.exports", "lib.easing.circ"]⟩,
  ⟨"svelte/easing", "circInOut", "function", [
    "lib.easing.exports", "lib.easing.circ"]⟩,
  ⟨"svelte/easing", "cubicIn", "function", [
    "lib.easing.exports", "lib.easing.cubic"]⟩,
  ⟨"svelte/easing", "cubicOut", "function", [
    "lib.easing.exports", "lib.easing.cubic"]⟩,
  ⟨"svelte/easing", "cubicInOut", "function", [
    "lib.easing.exports", "lib.easing.cubic"]⟩,
  ⟨"svelte/easing", "elasticIn", "function", [
    "lib.easing.exports", "lib.easing.elastic"]⟩,
  ⟨"svelte/easing", "elasticOut", "function", [
    "lib.easing.exports", "lib.easing.elastic"]⟩,
  ⟨"svelte/easing", "elasticInOut", "function", [
    "lib.easing.exports", "lib.easing.elastic"]⟩,
  ⟨"svelte/easing", "expoIn", "function", [
    "lib.easing.exports", "lib.easing.expo"]⟩,
  ⟨"svelte/easing", "expoOut", "function", [
    "lib.easing.exports", "lib.easing.expo"]⟩,
  ⟨"svelte/easing", "expoInOut", "function", [
    "lib.easing.exports", "lib.easing.expo"]⟩,
  ⟨"svelte/easing", "quadIn", "function", [
    "lib.easing.exports", "lib.easing.quad"]⟩,
  ⟨"svelte/easing", "quadOut", "function", [
    "lib.easing.exports", "lib.easing.quad"]⟩,
  ⟨"svelte/easing", "quadInOut", "function", [
    "lib.easing.exports", "lib.easing.quad"]⟩,
  ⟨"svelte/easing", "quartIn", "function", [
    "lib.easing.exports", "lib.easing.quart"]⟩,
  ⟨"svelte/easing", "quartOut", "function", [
    "lib.easing.exports", "lib.easing.quart"]⟩,
  ⟨"svelte/easing", "quartInOut", "function", [
    "lib.easing.exports", "lib.easing.quart"]⟩,
  ⟨"svelte/easing", "quintIn", "function", [
    "lib.easing.exports", "lib.easing.quint"]⟩,
  ⟨"svelte/easing", "quintOut", "function", [
    "lib.easing.exports", "lib.easing.quint"]⟩,
  ⟨"svelte/easing", "quintInOut", "function", [
    "lib.easing.exports", "lib.easing.quint"]⟩,
  ⟨"svelte/easing", "sineIn", "function", [
    "lib.easing.exports", "lib.easing.sine"]⟩,
  ⟨"svelte/easing", "sineOut", "function", [
    "lib.easing.exports", "lib.easing.sine"]⟩,
  ⟨"svelte/easing", "sineInOut", "function", [
    "lib.easing.exports", "lib.easing.sine"]⟩,
  ⟨"svelte/events", "on", "function", [
    "lib.events.exports", "lib.events.on.listener", "lib.events.on.remove", "lib.events.on.order",
      "lib.events.on.stop", "lib.events.on.options", "lib.events.on.capture", "lib.events.on.untracked"]⟩,
  ⟨"svelte/attachments", "createAttachmentKey", "function", [
    "lib.attachments.exports", "lib.attachments.key.symbol", "lib.attachments.key.spread"]⟩,
  ⟨"svelte/attachments", "fromAction", "function", [
    "lib.attachments.exports", "lib.attachments.from-action.call", "lib.attachments.from-action.untracked",
      "lib.attachments.from-action.update", "lib.attachments.from-action.update-after-blocks",
      "lib.attachments.from-action.no-update", "lib.attachments.from-action.destroy",
      "lib.attachments.from-action.not-method", "lib.attachments.from-action.result"]⟩]

/-- What the specification requires of the exports in each runtime (conformance.runtime.exports). -/
def required : Side → List Export
  | .client => clientRequired
  | .server => serverRequired

/-- The requirements that the function of a binding is proved to satisfy (conformance.runtime.exports). -/
def behaviour (b : Binding) : List Req := (behaviours.lookup (b.mod, b.name)).getD []

/-! ## The exports are all there -/

/-- The exports that the table of sec-conformance-runtime-exports and the clauses of the other public
    modules list, with their types (conformance.runtime.exports). -/
def listedExports : List (String × String × String) :=
  (table.flatMap fun r => r.names.map (r.spec, ·, "function")) ++ otherModules.flatMap fun m => m.2.map (m.1, ·)

/-- **No export is left out** (conformance.runtime.exports): on both sides `required` has exactly the listed exports, in
    their order. -/
theorem required_exports (s : Side) : (required s).map (fun e => (e.spec, e.name, e.type)) = listedExports := by
  cases s <;> decide +kernel

/-- **The only export without a specified behavior is `createClassComponent` in the server runtime**
    (conformance.runtime.exports): a call of it there is undefined behavior (sec-createclasscomponent), so only
    its presence is required. -/
theorem unspecified (s : Side) : ((required s).filter (·.ids.isEmpty)).map (fun e => (e.spec, e.name)) =
    match s with
    | .client => []
    | .server => [("svelte/legacy", "createClassComponent")] := by
  cases s <;> decide +kernel

/-! ## The binding of an import -/

/-- The smallest list of conditions of each runtime (conformance.runtime.exports). -/
def Side.least : Side → List String
  | .client => ["browser"]
  | .server => []

/-- **All conditions of a runtime select the same modules** (conformance.runtime.exports): what an import of
    any public module gives does not depend on the other conditions that a bundler or a server sets. -/
theorem same_modules (s : Side) (cs : List String) (hc : s.Conditions cs) :
    ∀ e ∈ referenceExports, namespaceOf reference cs e.1 = namespaceOf reference (Side.least s) e.1 := by
  intro e he
  have key : entry referenceExports cs e.1 = entry referenceExports (Side.least s) e.1 := by
    cases s <;> obtain ⟨h1, h2, h3⟩ := hc <;>
      simp only [referenceExports, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [entry, referenceExports, List.lookup, target, Side.least, h1, h2, h3]
  simp only [namespaceOf, reference, key]

/-- An export behaves as required in a runtime with the conditions `cs` (conformance.runtime.exports): the import gives a
    binding, its value has the type, and for every required id the model of the function is proved to
    satisfy the requirement. -/
def Behaves (cs : List String) (e : Export) : Prop :=
  ∃ b, importOf reference cs e.spec e.name = some b ∧ typeofExport reference cs e.spec e.name = some e.type ∧
    ∀ i ∈ e.ids, ∃ r ∈ behaviour b, r.id = i ∧ r.holds

/-- The part of `Behaves` that is computed (conformance.runtime.exports). -/
def check (cs : List String) (e : Export) : Bool :=
  match importOf reference cs e.spec e.name with
  | none => false
  | some b => typeofExport reference cs e.spec e.name == some e.type &&
      e.ids.all fun i => ((behaviour b).map (·.id)).contains i

theorem behaves_of_check {cs : List String} {e : Export} (h : check cs e = true) : Behaves cs e := by
  unfold check at h
  split at h
  · cases h
  · next b hb =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, List.mem_map] at h
    refine ⟨b, hb, h.1, fun i hi => ?_⟩
    obtain ⟨r, h1, h2⟩ := h.2 i hi
    exact ⟨r, h1, h2, r.proof⟩

/-! ## The requirement -/

/-- **conformance.runtime.exports**: in the client and in the server runtime, under every list of conditions
    that selects it, every export of every public module is provided, has its type, and the function that
    it is bound to satisfies every requirement of the clauses that specify the export in this runtime. -/
theorem exports_behave (s : Side) (cs : List String) (hc : s.Conditions cs) : ∀ e ∈ required s, Behaves cs e := by
  intro e he
  have all : ∀ s : Side, ∀ e ∈ required s, check (Side.least s) e = true ∧ e.spec ∈ referenceExports.map (·.1) := by
    intro s; cases s <;> decide +kernel
  obtain ⟨h1, h2⟩ := all s e he
  obtain ⟨p, hp, hp'⟩ := List.mem_map.1 h2
  have hn := same_modules s cs hc p hp
  rw [hp'] at hn
  obtain ⟨b, h3, h4, h5⟩ := behaves_of_check h1
  exact ⟨b, by rw [importOf, hn]; exact h3, by rw [typeofExport, hn]; exact h4, h5⟩

/-- **The exports of the profiles that a runtime claims** (conformance.runtime.exports): for every set of claims,
    each export that the table gives to a claimed profile, or to one that it depends on, and each export of the
    other public modules, is one of `required s`, and behaves as required. -/
theorem claimed_exports (claims : List Profile) (s : Side) (cs : List String) (hc : s.Conditions cs) :
    (∀ p ∈ claims.flatMap Profile.closure, ∀ x ∈ listed p, ∃ e ∈ required s, (e.spec, e.name) = x ∧ Behaves cs e) ∧
    ∀ m ∈ otherModules, ∀ x ∈ m.2, ∃ e ∈ required s, (e.spec, e.name, e.type) = (m.1, x) ∧ Behaves cs e := by
  have find : ∀ x ∈ listedExports, ∃ e ∈ required s, (e.spec, e.name, e.type) = x := fun x hx => by
    rw [← required_exports s] at hx
    exact List.mem_map.1 hx
  constructor
  · intro p _ x hx
    have hall : ∀ p : Profile, ∀ x ∈ listed p, (x.1, x.2, "function") ∈ listedExports := by
      intro p; cases p <;> decide
    obtain ⟨e, he, h⟩ := find _ (hall p x hx)
    simp only [Prod.mk.injEq] at h
    exact ⟨e, he, Prod.ext h.1 h.2.1, exports_behave s cs hc e he⟩
  · intro m hm x hx
    obtain ⟨e, he, h⟩ := find (m.1, x) (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, hm, List.mem_map.2 ⟨x, hx, rfl⟩⟩))
    exact ⟨e, he, h, exports_behave s cs hc e he⟩

/-- The profiles together own every name of the table (conformance.runtime.exports), so that a runtime that claims all of them
    provides all exports. -/
theorem listed_all : ∀ r ∈ table, ∀ x ∈ r.names, (r.spec, x) ∈ listed r.profile := by decide +kernel

/-! ## The hypotheses can be satisfied -/

/-- A browser bundler that sets four conditions, and Node.js. -/
example : Side.client.Conditions ["svelte", "browser", "import", "development"] ∧ Side.server.Conditions ["node", "import"] := by
  simp [Side.Conditions, ClientConditions, ServerConditions]

end SvelteElements.Pkg00Front18
