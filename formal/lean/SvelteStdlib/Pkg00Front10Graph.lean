/-
  Annex D.10 (SvelteStdlib), work package 00-front-10: the exports of the public modules
  (sec-conformance-runtime-exports): the graph of the source modules of the reference and the
  `exports` of its package. Data; the generator tools/lean-packages/00-front-10.js compares both
  with the files of the reference (tools/lean-packages/lib/runtime-graph.js), so they cannot drift.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-runtime-exports).
-/

namespace SvelteStdlib
namespace Pkg00Front10

/-- What a top-level binding of a module holds: a function (declared, or a constant that is a function
    expression), a class, an object made by `new C(...)`, the property `x` of the global object, or
    any other value (sec-conformance-runtime-exports). -/
inductive Kind where
  | fn
  | cls
  | obj
  | host (x : String)
  | val
deriving DecidableEq, Repr

/-- An export of a module (ECMA-262, ExportEntry Records): of the local binding `loc` under the name
    `name`; `export { imported as name } from mod`, written so or through an import; `export * from
    mod` (sec-conformance-runtime-exports). -/
inductive Decl where
  | loc (name loc : String) (kind : Kind)
  | from_ (name mod imported : String)
  | star (mod : String)
deriving DecidableEq, Repr

/-- Source modules by their path, with their exports (sec-conformance-runtime-exports). -/
abbrev Graph := List (String × List Decl)

/-- The `exports` of a package: for each specifier the conditions in order, with the module that each
    selects (sec-conformance-runtime-exports). -/
abbrev Exports := List (String × List (String × String))

/-- The modules that the public modules of svelte 5.59.2 consist of, by path below `src`
    (sec-conformance-runtime-exports). -/
def referenceGraph : Graph := [
  ("index-client.js", [
    .loc "getAbortSignal" "getAbortSignal" .fn, .loc "onMount" "onMount" .fn, .loc "onDestroy" "onDestroy" .fn,
    .loc "createEventDispatcher" "createEventDispatcher" .fn, .loc "beforeUpdate" "beforeUpdate" .fn,
    .loc "afterUpdate" "afterUpdate" .fn, .from_ "flushSync" "internal/client/reactivity/batch.js" "flushSync",
    .from_ "fork" "internal/client/reactivity/batch.js" "fork",
    .from_ "createContext" "internal/client/context.js" "createContext",
    .from_ "getContext" "internal/client/context.js" "getContext",
    .from_ "getAllContexts" "internal/client/context.js" "getAllContexts",
    .from_ "hasContext" "internal/client/context.js" "hasContext",
    .from_ "setContext" "internal/client/context.js" "setContext",
    .from_ "hydratable" "internal/client/hydratable.js" "hydratable",
    .from_ "hydrate" "internal/client/render.js" "hydrate", .from_ "mount" "internal/client/render.js" "mount",
    .from_ "unmount" "internal/client/render.js" "unmount", .from_ "tick" "internal/client/runtime.js" "tick",
    .from_ "untrack" "internal/client/runtime.js" "untrack",
    .from_ "settled" "internal/client/runtime.js" "settled",
    .from_ "createRawSnippet" "internal/client/dom/blocks/snippet.js" "createRawSnippet"]),
  ("index-server.js", [
    .loc "onDestroy" "onDestroy" .fn, .from_ "beforeUpdate" "internal/shared/utils.js" "noop",
    .from_ "afterUpdate" "internal/shared/utils.js" "noop", .from_ "onMount" "internal/shared/utils.js" "noop",
    .from_ "flushSync" "internal/shared/utils.js" "noop", .from_ "untrack" "internal/shared/utils.js" "run",
    .loc "createEventDispatcher" "createEventDispatcher" .fn, .loc "mount" "mount" .fn,
    .loc "hydrate" "hydrate" .fn, .loc "unmount" "unmount" .fn, .loc "fork" "fork" .fn, .loc "tick" "tick" .fn,
    .loc "settled" "settled" .fn, .from_ "getAbortSignal" "internal/server/abort-signal.js" "getAbortSignal",
    .from_ "createContext" "internal/server/context.js" "createContext",
    .from_ "getAllContexts" "internal/server/context.js" "getAllContexts",
    .from_ "getContext" "internal/server/context.js" "getContext",
    .from_ "hasContext" "internal/server/context.js" "hasContext",
    .from_ "setContext" "internal/server/context.js" "setContext",
    .from_ "hydratable" "internal/server/hydratable.js" "hydratable",
    .from_ "createRawSnippet" "internal/server/blocks/snippet.js" "createRawSnippet"]),
  ("server/index.js", [
    .from_ "render" "internal/server/index.js" "render"]),
  ("legacy/legacy-client.js", [
    .loc "createClassComponent" "createClassComponent" .fn, .loc "asClassComponent" "asClassComponent" .fn,
    .loc "run" "run" .fn, .loc "handlers" "handlers" .fn, .loc "createBubbler" "createBubbler" .fn,
    .from_ "once" "internal/client/dom/legacy/event-modifiers.js" "once",
    .from_ "preventDefault" "internal/client/dom/legacy/event-modifiers.js" "preventDefault",
    .from_ "self" "internal/client/dom/legacy/event-modifiers.js" "self",
    .from_ "stopImmediatePropagation" "internal/client/dom/legacy/event-modifiers.js" "stopImmediatePropagation",
    .from_ "stopPropagation" "internal/client/dom/legacy/event-modifiers.js" "stopPropagation",
    .from_ "trusted" "internal/client/dom/legacy/event-modifiers.js" "trusted",
    .from_ "passive" "internal/client/dom/legacy/event-modifiers.js" "passive",
    .from_ "nonpassive" "internal/client/dom/legacy/event-modifiers.js" "nonpassive"]),
  ("legacy/legacy-server.js", [
    .from_ "createClassComponent" "legacy/legacy-client.js" "createClassComponent",
    .loc "asClassComponent" "asClassComponent" .fn, .loc "run" "run" .fn, .loc "handlers" "noop" .fn,
    .loc "createBubbler" "noop" .fn, .loc "once" "noop" .fn, .loc "preventDefault" "noop" .fn,
    .loc "self" "noop" .fn, .loc "stopImmediatePropagation" "noop" .fn, .loc "stopPropagation" "noop" .fn,
    .loc "trusted" "noop" .fn, .loc "passive" "noop" .fn, .loc "nonpassive" "noop" .fn]),
  ("renderer/index.js", [
    .from_ "createRenderer" "internal/client/custom-renderer/index.js" "createRenderer"]),
  ("renderer/index-server.js", [
    .loc "createRenderer" "createRenderer" .fn]),
  ("store/index-client.js", [
    .from_ "derived" "store/shared/index.js" "derived", .from_ "get" "store/shared/index.js" "get",
    .from_ "readable" "store/shared/index.js" "readable", .from_ "readonly" "store/shared/index.js" "readonly",
    .from_ "writable" "store/shared/index.js" "writable", .loc "toStore" "toStore" .fn,
    .loc "fromStore" "fromStore" .fn]),
  ("store/index-server.js", [
    .from_ "derived" "store/shared/index.js" "derived", .from_ "get" "store/shared/index.js" "get",
    .from_ "readable" "store/shared/index.js" "readable", .from_ "readonly" "store/shared/index.js" "readonly",
    .from_ "writable" "store/shared/index.js" "writable", .loc "toStore" "toStore" .fn,
    .loc "fromStore" "fromStore" .fn]),
  ("reactivity/index-client.js", [
    .from_ "SvelteDate" "reactivity/date.js" "SvelteDate", .from_ "SvelteSet" "reactivity/set.js" "SvelteSet",
    .from_ "SvelteMap" "reactivity/map.js" "SvelteMap", .from_ "SvelteURL" "reactivity/url.js" "SvelteURL",
    .from_ "SvelteURLSearchParams" "reactivity/url-search-params.js" "SvelteURLSearchParams",
    .from_ "MediaQuery" "reactivity/media-query.js" "MediaQuery",
    .from_ "createSubscriber" "reactivity/create-subscriber.js" "createSubscriber"]),
  ("reactivity/index-server.js", [
    .loc "SvelteDate" "SvelteDate" (.host "Date"), .loc "SvelteSet" "SvelteSet" (.host "Set"),
    .loc "SvelteMap" "SvelteMap" (.host "Map"), .loc "SvelteURL" "SvelteURL" (.host "URL"),
    .loc "SvelteURLSearchParams" "SvelteURLSearchParams" (.host "URLSearchParams"),
    .loc "MediaQuery" "MediaQuery" .cls, .loc "createSubscriber" "createSubscriber" .fn]),
  ("reactivity/window/index.js", [
    .loc "scrollX" "scrollX" .obj, .loc "scrollY" "scrollY" .obj, .loc "innerWidth" "innerWidth" .obj,
    .loc "innerHeight" "innerHeight" .obj, .loc "outerWidth" "outerWidth" .obj,
    .loc "outerHeight" "outerHeight" .obj, .loc "screenLeft" "screenLeft" .obj,
    .loc "screenTop" "screenTop" .obj, .loc "online" "online" .obj,
    .loc "devicePixelRatio" "devicePixelRatio" .obj]),
  ("motion/index.js", [
    .star "motion/spring.js", .star "motion/tweened.js", .loc "prefersReducedMotion" "prefersReducedMotion" .obj]),
  ("transition/index.js", [
    .loc "blur" "blur" .fn, .loc "fade" "fade" .fn, .loc "fly" "fly" .fn, .loc "slide" "slide" .fn,
    .loc "scale" "scale" .fn, .loc "draw" "draw" .fn, .loc "crossfade" "crossfade" .fn]),
  ("animate/index.js", [
    .loc "flip" "flip" .fn]),
  ("easing/index.js", [
    .loc "linear" "linear" .fn, .loc "backInOut" "backInOut" .fn, .loc "backIn" "backIn" .fn,
    .loc "backOut" "backOut" .fn, .loc "bounceOut" "bounceOut" .fn, .loc "bounceInOut" "bounceInOut" .fn,
    .loc "bounceIn" "bounceIn" .fn, .loc "circInOut" "circInOut" .fn, .loc "circIn" "circIn" .fn,
    .loc "circOut" "circOut" .fn, .loc "cubicInOut" "cubicInOut" .fn, .loc "cubicIn" "cubicIn" .fn,
    .loc "cubicOut" "cubicOut" .fn, .loc "elasticInOut" "elasticInOut" .fn, .loc "elasticIn" "elasticIn" .fn,
    .loc "elasticOut" "elasticOut" .fn, .loc "expoInOut" "expoInOut" .fn, .loc "expoIn" "expoIn" .fn,
    .loc "expoOut" "expoOut" .fn, .loc "quadInOut" "quadInOut" .fn, .loc "quadIn" "quadIn" .fn,
    .loc "quadOut" "quadOut" .fn, .loc "quartInOut" "quartInOut" .fn, .loc "quartIn" "quartIn" .fn,
    .loc "quartOut" "quartOut" .fn, .loc "quintInOut" "quintInOut" .fn, .loc "quintIn" "quintIn" .fn,
    .loc "quintOut" "quintOut" .fn, .loc "sineInOut" "sineInOut" .fn, .loc "sineIn" "sineIn" .fn,
    .loc "sineOut" "sineOut" .fn]),
  ("events/index.js", [
    .from_ "on" "internal/client/dom/elements/events.js" "on"]),
  ("attachments/index.js", [
    .loc "createAttachmentKey" "createAttachmentKey" .fn, .loc "fromAction" "fromAction" .fn]),
  ("internal/client/reactivity/batch.js", [
    .loc "first_batch" "first_batch" .val, .loc "current_batch" "current_batch" .val,
    .loc "processing_batch" "processing_batch" .val, .loc "teardown_context" "teardown_context" .val,
    .loc "set_teardown_context" "set_teardown_context" .fn,
    .loc "push_teardown_context" "push_teardown_context" .fn, .loc "teardown_write" "teardown_write" .fn,
    .loc "batch_values" "batch_values" .val, .loc "view_cache" "view_cache" .val,
    .loc "view_batch" "view_batch" .val, .loc "is_flushing_sync" "is_flushing_sync" .val,
    .loc "collected_effects" "collected_effects" .val, .loc "legacy_updates" "legacy_updates" .val,
    .loc "source_stacks" "source_stacks" .obj, .loc "Batch" "Batch" .cls,
    .loc "set_before_effects" "set_before_effects" .fn, .loc "flushSync" "flushSync" .fn,
    .loc "eager_block_effects" "eager_block_effects" .val, .loc "eager_block_writes" "eager_block_writes" .val,
    .loc "eager" "eager" .fn, .loc "in_real_world" "in_real_world" .fn, .loc "fork" "fork" .fn,
    .loc "clear" "clear" .fn]),
  ("internal/client/context.js", [
    .loc "component_context" "component_context" .val,
    .loc "set_component_context" "set_component_context" .fn, .loc "dev_stack" "dev_stack" .val,
    .loc "set_dev_stack" "set_dev_stack" .fn, .loc "add_svelte_meta" "add_svelte_meta" .fn,
    .loc "dev_current_component_function" "dev_current_component_function" .val,
    .loc "set_dev_current_component_function" "set_dev_current_component_function" .fn,
    .loc "createContext" "createContext" .fn, .loc "getContext" "getContext" .fn,
    .loc "setContext" "setContext" .fn, .loc "hasContext" "hasContext" .fn,
    .loc "getAllContexts" "getAllContexts" .fn, .loc "push" "push" .fn, .loc "pop" "pop" .fn,
    .loc "mark_as_component" "mark_as_component" .fn, .loc "is_runes" "is_runes" .fn]),
  ("internal/client/hydratable.js", [
    .loc "hydratable" "hydratable" .fn]),
  ("internal/client/render.js", [
    .loc "should_intro" "should_intro" .val, .loc "set_should_intro" "set_should_intro" .fn,
    .loc "set_text" "set_text" .fn, .loc "mount" "mount" .fn, .loc "hydrate" "hydrate" .fn,
    .loc "unmount" "unmount" .fn]),
  ("internal/client/runtime.js", [
    .loc "is_destroying_effect" "is_destroying_effect" .val, .loc "teardown_version" "teardown_version" .val,
    .loc "set_is_destroying_effect" "set_is_destroying_effect" .fn,
    .loc "active_reaction" "active_reaction" .val, .loc "untracking" "untracking" .val,
    .loc "set_active_reaction" "set_active_reaction" .fn, .loc "active_effect" "active_effect" .val,
    .loc "set_active_effect" "set_active_effect" .fn, .loc "current_sources" "current_sources" .val,
    .loc "push_reaction_value" "push_reaction_value" .fn, .loc "new_deps" "new_deps" .val,
    .loc "skipped_deps" "skipped_deps" .val, .loc "untracked_writes" "untracked_writes" .val,
    .loc "set_untracked_writes" "set_untracked_writes" .fn, .loc "write_version" "write_version" .val,
    .loc "update_version" "update_version" .val, .loc "set_update_version" "set_update_version" .fn,
    .loc "increment_write_version" "increment_write_version" .fn, .loc "version_of" "version_of" .fn,
    .loc "is_current" "is_current" .fn, .loc "changed_since" "changed_since" .fn, .loc "run_of" "run_of" .fn,
    .loc "is_dirty" "is_dirty" .fn, .loc "abort_controller" "abort_controller" .val,
    .loc "get_abort_signal" "get_abort_signal" .fn, .loc "abort_record" "abort_record" .fn,
    .loc "is_outdated" "is_outdated" .fn, .loc "abort_all" "abort_all" .fn,
    .loc "update_reaction" "update_reaction" .fn, .loc "promote_record" "promote_record" .fn,
    .loc "prune_edges" "prune_edges" .fn, .loc "remove_reactions" "remove_reactions" .fn,
    .loc "update_effect" "update_effect" .fn, .loc "tick" "tick" .fn, .loc "settled" "settled" .fn,
    .loc "get" "get" .fn, .loc "safe_get" "safe_get" .fn, .loc "untrack" "untrack" .fn,
    .loc "deep_read_state" "deep_read_state" .fn, .loc "deep_read" "deep_read" .fn]),
  ("internal/client/dom/blocks/snippet.js", [
    .loc "snippet" "snippet" .fn, .loc "wrap_snippet" "wrap_snippet" .fn,
    .loc "renderer_snippet" "renderer_snippet" .fn,
    .loc "validate_snippet_renderer" "validate_snippet_renderer" .fn,
    .loc "createRawSnippet" "createRawSnippet" .fn]),
  ("internal/shared/utils.js", [
    .loc "is_array" "is_array" .val, .loc "index_of" "index_of" .val, .loc "includes" "includes" .val,
    .loc "array_from" "array_from" .val, .loc "object_keys" "object_keys" .val,
    .loc "define_property" "define_property" .val, .loc "get_descriptor" "get_descriptor" .val,
    .loc "get_descriptors" "get_descriptors" .val, .loc "object_prototype" "object_prototype" .val,
    .loc "array_prototype" "array_prototype" .val, .loc "get_prototype_of" "get_prototype_of" .val,
    .loc "is_extensible" "is_extensible" .val, .loc "has_own_property" "has_own_property" .val,
    .loc "is_function" "is_function" .fn, .loc "noop" "noop" .fn, .loc "is_promise" "is_promise" .fn,
    .loc "run" "run" .fn, .loc "run_all" "run_all" .fn, .loc "push_array" "push_array" .fn,
    .loc "deferred" "deferred" .fn, .loc "fallback" "fallback" .fn, .loc "to_array" "to_array" .fn,
    .loc "exclude_from_object" "exclude_from_object" .fn]),
  ("internal/server/abort-signal.js", [
    .loc "getAbortSignal" "getAbortSignal" .fn]),
  ("internal/server/context.js", [
    .loc "ssr_context" "ssr_context" .val, .loc "set_ssr_context" "set_ssr_context" .fn,
    .loc "createContext" "createContext" .fn, .loc "getContext" "getContext" .fn,
    .loc "setContext" "setContext" .fn, .loc "hasContext" "hasContext" .fn,
    .loc "getAllContexts" "getAllContexts" .fn, .loc "push" "push" .fn, .loc "pop" "pop" .fn,
    .loc "save" "save" .fn]),
  ("internal/server/hydratable.js", [
    .loc "hydratable" "hydratable" .fn]),
  ("internal/server/blocks/snippet.js", [
    .loc "createRawSnippet" "createRawSnippet" .fn]),
  ("internal/server/index.js", [
    .from_ "FILENAME" "constants.js" "FILENAME", .from_ "HMR" "constants.js" "HMR",
    .loc "element" "element" .fn, .loc "render" "render" .fn, .loc "head" "head" .fn,
    .loc "css_props" "css_props" .fn, .loc "attributes" "attributes" .fn,
    .loc "spread_props" "spread_props" .fn, .loc "stringify" "stringify" .fn,
    .loc "attr_class" "attr_class" .fn, .loc "attr_style" "attr_style" .fn, .loc "store_get" "store_get" .fn,
    .loc "store_set" "store_set" .fn, .loc "store_mutate" "store_mutate" .fn,
    .loc "update_store" "update_store" .fn, .loc "update_store_pre" "update_store_pre" .fn,
    .loc "unsubscribe_stores" "unsubscribe_stores" .fn, .loc "slot" "slot" .fn,
    .loc "rest_props" "rest_props" .fn, .loc "sanitize_props" "sanitize_props" .fn,
    .loc "sanitize_slots" "sanitize_slots" .fn, .loc "bind_props" "bind_props" .fn,
    .loc "await" "await_block" .fn, .loc "ensure_array_like" "ensure_array_like" .fn, .loc "once" "once" .fn,
    .loc "props_id" "props_id" .fn, .from_ "attr" "internal/shared/attributes.js" "attr",
    .from_ "clsx" "internal/shared/attributes.js" "clsx",
    .from_ "html" "internal/server/blocks/html.js" "html", .from_ "save" "internal/server/context.js" "save",
    .from_ "push_element" "internal/server/dev.js" "push_element",
    .from_ "pop_element" "internal/server/dev.js" "pop_element",
    .from_ "validate_snippet_args" "internal/server/dev.js" "validate_snippet_args",
    .from_ "snapshot" "internal/shared/clone.js" "snapshot",
    .from_ "fallback" "internal/shared/utils.js" "fallback",
    .from_ "to_array" "internal/shared/utils.js" "to_array",
    .from_ "exclude_from_object" "internal/shared/utils.js" "exclude_from_object",
    .from_ "invalid_default_snippet" "internal/shared/validate.js" "invalid_default_snippet",
    .from_ "validate_dynamic_element_tag" "internal/shared/validate.js" "validate_dynamic_element_tag",
    .from_ "validate_void_dynamic_element" "internal/shared/validate.js" "validate_void_dynamic_element",
    .from_ "prevent_snippet_stringification" "internal/shared/validate.js" "prevent_snippet_stringification",
    .from_ "escape" "escaping.js" "escape_html", .loc "derived" "derived" .fn,
    .loc "update_derived" "update_derived" .fn, .loc "update_derived_pre" "update_derived_pre" .fn,
    .loc "async_derived" "async_derived" .fn]),
  ("internal/client/dom/legacy/event-modifiers.js", [
    .loc "trusted" "trusted" .fn, .loc "self" "self" .fn, .loc "stopPropagation" "stopPropagation" .fn,
    .loc "once" "once" .fn, .loc "stopImmediatePropagation" "stopImmediatePropagation" .fn,
    .loc "preventDefault" "preventDefault" .fn, .loc "passive" "passive" .fn, .loc "nonpassive" "nonpassive" .fn]),
  ("internal/client/custom-renderer/index.js", [
    .loc "createRenderer" "createRenderer" .fn]),
  ("store/shared/index.js", [
    .loc "readable" "readable" .fn, .loc "writable" "writable" .fn, .loc "derived" "derived" .fn,
    .loc "readonly" "readonly" .fn, .loc "get" "get" .fn]),
  ("reactivity/date.js", [
    .loc "SvelteDate" "SvelteDate" .cls]),
  ("reactivity/set.js", [
    .loc "SvelteSet" "SvelteSet" .cls]),
  ("reactivity/map.js", [
    .loc "SvelteMap" "SvelteMap" .cls]),
  ("reactivity/url.js", [
    .loc "get_current_url" "get_current_url" .fn, .loc "SvelteURL" "SvelteURL" .cls]),
  ("reactivity/url-search-params.js", [
    .loc "REPLACE" "REPLACE" .val, .loc "SvelteURLSearchParams" "SvelteURLSearchParams" .cls]),
  ("reactivity/media-query.js", [
    .loc "MediaQuery" "MediaQuery" .cls]),
  ("reactivity/create-subscriber.js", [
    .loc "createSubscriber" "createSubscriber" .fn]),
  ("motion/spring.js", [
    .loc "spring" "spring" .fn, .loc "Spring" "Spring" .cls]),
  ("motion/tweened.js", [
    .loc "tweened" "tweened" .fn, .loc "Tween" "Tween" .cls]),
  ("internal/client/dom/elements/events.js", [
    .loc "event_symbol" "event_symbol" .val, .loc "all_registered_events" "all_registered_events" .obj,
    .loc "root_event_handles" "root_event_handles" .obj, .loc "replay_events" "replay_events" .fn,
    .loc "create_event" "create_event" .fn, .loc "on" "on" .fn, .loc "event" "event" .fn,
    .loc "delegated" "delegated" .fn, .loc "delegate" "delegate" .fn,
    .loc "listen_to_delegated_events" "listen_to_delegated_events" .fn,
    .loc "handle_event_propagation" "handle_event_propagation" .fn, .loc "apply" "apply" .fn]),
  ("constants.js", [
    .loc "EACH_ITEM_REACTIVE" "EACH_ITEM_REACTIVE" .val, .loc "EACH_INDEX_REACTIVE" "EACH_INDEX_REACTIVE" .val,
    .loc "EACH_IS_CONTROLLED" "EACH_IS_CONTROLLED" .val, .loc "EACH_IS_ANIMATED" "EACH_IS_ANIMATED" .val,
    .loc "EACH_ITEM_IMMUTABLE" "EACH_ITEM_IMMUTABLE" .val, .loc "PROPS_IS_IMMUTABLE" "PROPS_IS_IMMUTABLE" .val,
    .loc "PROPS_IS_RUNES" "PROPS_IS_RUNES" .val, .loc "PROPS_IS_UPDATED" "PROPS_IS_UPDATED" .val,
    .loc "PROPS_IS_BINDABLE" "PROPS_IS_BINDABLE" .val,
    .loc "PROPS_IS_LAZY_INITIAL" "PROPS_IS_LAZY_INITIAL" .val, .loc "TRANSITION_IN" "TRANSITION_IN" .val,
    .loc "TRANSITION_OUT" "TRANSITION_OUT" .val, .loc "TRANSITION_GLOBAL" "TRANSITION_GLOBAL" .val,
    .loc "TEMPLATE_FRAGMENT" "TEMPLATE_FRAGMENT" .val,
    .loc "TEMPLATE_USE_IMPORT_NODE" "TEMPLATE_USE_IMPORT_NODE" .val,
    .loc "TEMPLATE_USE_SVG" "TEMPLATE_USE_SVG" .val, .loc "TEMPLATE_USE_MATHML" "TEMPLATE_USE_MATHML" .val,
    .loc "HYDRATION_START" "HYDRATION_START" .val, .loc "HYDRATION_START_ELSE" "HYDRATION_START_ELSE" .val,
    .loc "HYDRATION_START_FAILED" "HYDRATION_START_FAILED" .val, .loc "HYDRATION_END" "HYDRATION_END" .val,
    .loc "HYDRATION_ERROR" "HYDRATION_ERROR" .val, .loc "ELEMENT_IS_NAMESPACED" "ELEMENT_IS_NAMESPACED" .val,
    .loc "ELEMENT_PRESERVE_ATTRIBUTE_CASE" "ELEMENT_PRESERVE_ATTRIBUTE_CASE" .val,
    .loc "ELEMENT_IS_INPUT" "ELEMENT_IS_INPUT" .val, .loc "UNINITIALIZED" "UNINITIALIZED" .val,
    .loc "FILENAME" "FILENAME" .val, .loc "HMR" "HMR" .val, .loc "NAMESPACE_HTML" "NAMESPACE_HTML" .val,
    .loc "NAMESPACE_SVG" "NAMESPACE_SVG" .val, .loc "NAMESPACE_MATHML" "NAMESPACE_MATHML" .val,
    .loc "IGNORABLE_RUNTIME_WARNINGS" "IGNORABLE_RUNTIME_WARNINGS" .val,
    .loc "ATTACHMENT_KEY" "ATTACHMENT_KEY" .val]),
  ("internal/shared/attributes.js", [
    .loc "attr" "attr" .fn, .loc "clsx" "clsx" .fn, .loc "to_class" "to_class" .fn,
    .loc "to_style" "to_style" .fn]),
  ("internal/server/blocks/html.js", [
    .loc "html" "html" .fn]),
  ("internal/server/dev.js", [
    .loc "seen" "seen" .val, .loc "push_element" "push_element" .fn, .loc "pop_element" "pop_element" .fn,
    .loc "validate_snippet_args" "validate_snippet_args" .fn,
    .loc "get_user_code_location" "get_user_code_location" .fn]),
  ("internal/shared/clone.js", [
    .loc "snapshot" "snapshot" .fn]),
  ("internal/shared/validate.js", [
    .from_ "invalid_default_snippet" "internal/shared/errors.js" "invalid_default_snippet",
    .loc "validate_void_dynamic_element" "validate_void_dynamic_element" .fn,
    .loc "validate_dynamic_element_tag" "validate_dynamic_element_tag" .fn,
    .loc "validate_store" "validate_store" .fn,
    .loc "prevent_snippet_stringification" "prevent_snippet_stringification" .fn]),
  ("escaping.js", [
    .loc "escape_html" "escape_html" .fn]),
  ("internal/shared/errors.js", [
    .loc "custom_renderer_unavailable_on_server" "custom_renderer_unavailable_on_server" .fn,
    .loc "experimental_async_required" "experimental_async_required" .fn,
    .loc "invalid_default_snippet" "invalid_default_snippet" .fn,
    .loc "invalid_snippet_arguments" "invalid_snippet_arguments" .fn,
    .loc "invariant_violation" "invariant_violation" .fn,
    .loc "lifecycle_outside_component" "lifecycle_outside_component" .fn,
    .loc "missing_context" "missing_context" .fn, .loc "set_context_after_init" "set_context_after_init" .fn,
    .loc "snippet_without_render_tag" "snippet_without_render_tag" .fn,
    .loc "store_invalid_shape" "store_invalid_shape" .fn,
    .loc "svelte_element_invalid_this_value" "svelte_element_invalid_this_value" .fn])]

/-- The conditional exports of the package svelte 5.59.2 for the public modules of
    sec-conformance-runtime-exports. -/
def referenceExports : Exports := [
  ("svelte", [
    ("types", "./types/index.d.ts"), ("svelte-custom-renderer", "index-client.js"),
    ("worker", "index-server.js"), ("browser", "index-client.js"), ("default", "index-server.js")]),
  ("svelte/server", [
    ("types", "./types/index.d.ts"), ("default", "server/index.js")]),
  ("svelte/legacy", [
    ("types", "./types/index.d.ts"), ("svelte-custom-renderer", "legacy/legacy-client.js"),
    ("worker", "legacy/legacy-server.js"), ("browser", "legacy/legacy-client.js"),
    ("default", "legacy/legacy-server.js")]),
  ("svelte/renderer", [
    ("types", "./types/index.d.ts"), ("svelte-custom-renderer", "renderer/index.js"),
    ("browser", "renderer/index.js"), ("default", "renderer/index-server.js")]),
  ("svelte/store", [
    ("types", "./types/index.d.ts"), ("svelte-custom-renderer", "store/index-client.js"),
    ("worker", "store/index-server.js"), ("browser", "store/index-client.js"),
    ("default", "store/index-server.js")]),
  ("svelte/reactivity", [
    ("types", "./types/index.d.ts"), ("svelte-custom-renderer", "reactivity/index-client.js"),
    ("worker", "reactivity/index-server.js"), ("browser", "reactivity/index-client.js"),
    ("default", "reactivity/index-server.js")]),
  ("svelte/reactivity/window", [
    ("types", "./types/index.d.ts"), ("default", "reactivity/window/index.js")]),
  ("svelte/motion", [
    ("types", "./types/index.d.ts"), ("default", "motion/index.js")]),
  ("svelte/transition", [
    ("types", "./types/index.d.ts"), ("default", "transition/index.js")]),
  ("svelte/animate", [
    ("types", "./types/index.d.ts"), ("default", "animate/index.js")]),
  ("svelte/easing", [
    ("types", "./types/index.d.ts"), ("default", "easing/index.js")]),
  ("svelte/events", [
    ("types", "./types/index.d.ts"), ("default", "events/index.js")]),
  ("svelte/attachments", [
    ("types", "./types/index.d.ts"), ("default", "attachments/index.js")])]

end Pkg00Front10
end SvelteStdlib
