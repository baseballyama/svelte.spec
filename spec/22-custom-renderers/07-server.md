---
id: sec-custom-renderer-server
title: Server rendering, hydration and module resolution
---

## Runtime semantics: server {#sec-custom-renderer-server-rendering}

The nodes of a custom renderer only exist on the client, so a custom renderer component has no server representation.

- [[req:renderer.server.renders-nothing]] When a custom renderer component is rendered by `render` ([[ref:sec-api-render]]), it MUST contribute nothing to the body or the head (other than the markers that the parent emits for any component, which are comments). The DOM content around it is rendered normally.
- [[req:renderer.server.no-script]] The instance script of a custom renderer component MUST NOT run during server rendering, and none of its descendants are rendered.

Whether the server module of a custom renderer component has the exports of its module script, and whether its module script is evaluated on the server, is implementation-defined (Annex E): the reference implementation compiles it to a module whose only export is a default export that renders nothing.

## Runtime semantics: hydration {#sec-custom-renderer-hydration}

Custom renderer content is never hydrated: it is created on the client.

- [[req:renderer.server.hydrate]] When `hydrate` ([[ref:sec-api-hydrate]]) hydrates DOM content that contains custom renderer components, the DOM content MUST be hydrated as usual, and each custom renderer component MUST be created, across a crossing ([[ref:sec-renderer-crossings]]), at its position, as if it were mounted. Unmounting the root MUST remove the content of the crossing and its node, as after a mount.

> NOTE: The reference implementation does not remove the node of the crossing on unmount when the custom renderer component is the only content of the hydrated root component, directly or through components that have no other content (the node is inserted before the hydration start marker, outside the range of the root). This is a reference bug: `CrossRenderers` records the node as the content of the effect (`assign_nodes` in `cross.js`), but during hydration the root effect already has its first node (`_mount_inner` in `render.js`), so the node is not recorded; the test suite of the reference implementation asserts after every test, hydration included, that a component leaves "nothing behind after unmount" (`tests/custom-renderers/shared.ts`, sveltejs/svelte#19309), but has no test with this shape. It is unchanged on main at bb1b2017a. The tests `hydrate-sole-custom-child`, `hydrate-sole-custom-child-nested` and `context-across-crossings` check the intended behavior.

## Module resolution {#sec-custom-renderer-module-resolution}

The client implementation of the `svelte` package is selected by the `browser` export condition ([[ref:sec-conformance-runtime]]). Custom renderers are also used in environments that are not browsers (a terminal, a native runtime, a test runner), where that condition is not set. For them the package defines the export condition `svelte-custom-renderer`: when it is set, `svelte` and its public modules MUST resolve to the client implementation, exactly as with `browser`. Without either condition they resolve to the server implementation, in which:

- [[req:renderer.server.module-stub]] `createRenderer` of `svelte/renderer` MUST throw an error with code `custom_renderer_unavailable_on_server` when called.

Likewise, importing the client output of a component compiled with the feature enabled where `svelte` resolves to its server implementation throws `custom_renderer_unavailable_on_server` when the component module is evaluated.

> NOTE: The behavior of the `svelte-custom-renderer` condition itself, and of client output evaluated in a server environment, is not covered by the conformance suite: the harness loads client code with the `browser` condition only.
