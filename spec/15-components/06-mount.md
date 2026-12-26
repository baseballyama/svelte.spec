---
id: sec-component-mount
title: Mounting and unmounting
---

On the client, a root component instance is created with `mount` (or `hydrate`, which adopts server-rendered DOM, [[ref:sec-ssr-hydration]]) and destroyed with `unmount`. Both are exported by the `svelte` module. This clause specifies their basic behavior; the complete list of options, `hydrate` and the server function `render` are specified by [[ref:sec-ssr-hydration]].

```js
import { mount, unmount } from 'svelte';
import App from './App.svelte';

const app = mount(App, { target: document.body, props: { name: 'world' } });
// later
await unmount(app, { outro: true });
```

## Mounting functions {#sec-mount-functions}

### mount ( component, options ) {#sec-mount}

*options* is an object with the following properties:

| Property | Meaning | Default |
|---|---|---|
| `target` | the element, shadow root or other document fragment to render into | required |
| `anchor` | a child node of `target` before which the content is inserted | none: the content is appended |
| `props` | the props object of the root instance | a new empty object |
| `context` | a Map of context entries visible to the root instance ([[ref:sec-context]]) | none |
| `intro` | whether intro transitions of the initial render play | true |
| `events` | legacy component events (Annex B) | none |

```algorithm
mount(component, options)
1. Let target, anchor, props, context and intro be the corresponding properties of options, with the defaults above.
2. Let root be CreateEffect(root, a closure that performs the following steps) ([[ref:sec-createeffect]]):
   a. Let a be anchor if anchor is given; otherwise, a new empty Text node appended to target.
   b. Let ctx be a new component context, the **root context** of the mounted tree, with [[Parent]] CurrentComponentContext() and [[Contexts]] context if given (also when it has no entries), ~unset~ otherwise. Set the current component context to ctx.
   c. While the component is instantiated, intro transitions play if and only if intro is true ([[ref:sec-transition-intro-option]]).
   d. Let exports be ? InstantiateComponent(component, props, a) ([[ref:sec-instantiatecomponent]]).
   e. Restore the previous current component context.
   f. Set up event delegation on target ([[ref:sec-delegation-roots]]).
3. Record that exports belongs to the mounted root root.
4. Return exports.
```

When step 2.d throws, whether the Text node of step 2.a remains in target is implementation-defined ([[ref:api.mount.throw]]).

A document cannot be the target: a Text node cannot be a child of a document, so step 2.a throws a `HierarchyRequestError`. `hydrate` accepts a document ([[ref:sec-hydrate]]).

CurrentComponentContext() in step 2.b is the component context that is current when `mount` is called: the context of a component whose initialization, effect, `onMount` callback, action or attachment calls `mount`, or null when `mount` is called from an event handler, a timer callback or code outside any component. The root context gives the mounted tree the context entries of that component, unless the `context` option is given ([[ref:sec-getcontextmap]]).

When the `context` option is given, the Map itself becomes the context map of the root context. Component instances of the mounted tree create their own context maps from it on first use, so their `setContext` calls do not modify it ([[ref:context.mount-option]]). Whether `setContext` called by code that runs directly in the root context, such as a wrapper function ([[ref:component.function.wrapper]]), adds its entry to the given Map is implementation-defined (Annex E).

The content of the instance is created synchronously; its user effects, `onMount` callbacks, actions and attachments run in the next flush ([[ref:sec-flush]]), which `flushSync()` performs at once.

- [[req:component.mount.target]] `mount` without an `anchor` MUST append the content of the instance at the end of `target`, after the existing child nodes, which are kept.
- [[req:component.mount.anchor]] `mount` with an `anchor` MUST insert the content immediately before the anchor node.
- [[req:component.mount.props]] `mount` MUST pass `props` as the props object of the root instance, or an empty props object if `props` is not given. When `props` is a state proxy ([[ref:sec-state-proxies]]), changes to its properties MUST update the instance.
- [[req:component.mount.context]] The context entries of the `context` option MUST be visible to the root instance and its descendants ([[ref:context.mount-option]]).
- [[req:component.mount.context-parent]] When `mount` is called without a `context` option while a component context is current (during the initialization of a component, or in an effect, `onMount` callback, action or attachment of a component), the context entries visible to that component MUST be visible to the root instance of the mounted tree and its descendants. When no component context is current (for example in an event handler), no inherited entries are visible.
- [[req:component.mount.intro]] By default, intro transitions of the initial render MUST play when the instance is mounted; with `intro: false` they MUST NOT play.
- [[req:component.mount.returns]] `mount` (and `hydrate`) MUST return the instance exports object of the root instance ([[ref:sec-component-instance-exports]]).
- [[req:component.mount.effects-deferred]] `mount` MUST create the DOM of the instance synchronously but MUST NOT run its user effects, `onMount` callbacks, actions or attachments synchronously; they run at the next flush.
- [[req:component.mount.server]] During server rendering, `mount`, `hydrate` and `unmount` imported from `svelte` MUST throw a runtime error with code `lifecycle_function_unavailable` when called.

### unmount ( exports, options ) {#sec-unmount}

```algorithm
unmount(exports, options)
1. If exports is not the instance exports object of a root instance created by `mount` or `hydrate` that has not been unmounted, then
   a. In development mode, emit a runtime warning with code `lifecycle_double_unmount`.
   b. Return a promise resolved with undefined.
2. Let root be the root effect recorded for exports. Forget the association of exports with root.
3. Let promise be a new promise.
4. If options is given and options.outro is true, then
   a. Perform PauseEffect(root, a callback that performs DestroyEffect(root) and then resolves promise with undefined) ([[ref:sec-pauseeffect]]).
5. Else,
   a. Perform DestroyEffect(root) ([[ref:sec-destroyeffect]]).
   b. Resolve promise with undefined.
6. Return promise.
```

For step 4, the content of the mounted root is a removable unit ([[ref:sec-transition-scopes]]): PauseEffect plays the outros of TransitionsOf of that content ([[ref:sec-transitionsof]]), that is, its global transitions and the local transitions of the elements directly in it, including the elements at the top level of the root instance's template and of child instances rendered at its top level, but not elements inside a nested block. When there are no such transitions, the root is destroyed synchronously and the promise is resolved before `unmount` returns.

Destroying the root effect destroys the instance and every instance below it ([[ref:component.instance.destroy]]), removes their DOM nodes from the target, and removes the anchor node that `mount` appended, if any.

- [[req:component.unmount]] `unmount` without `outro: true` MUST destroy the instance synchronously: its DOM nodes are removed from the target, the nodes of the target before the first and after the last node of the instance are kept, and the teardowns and `onDestroy` callbacks of the instance and its descendants run before `unmount` returns (those of effects that have not run yet do not exist, [[ref:lifecycle.ondestroy]]).
- [[req:component.unmount.no-residue]] Once the content of a root instance has been removed by `unmount`, the target MUST contain exactly the nodes it would contain had `mount` never been called (except that nodes of others between the nodes of the instance may have been removed too, see below): auxiliary nodes that `mount` inserted, if any, are removed as well.
- [[req:component.unmount.promise]] `unmount` MUST return a promise; without `outro: true` it is already resolved when returned.
- [[req:component.unmount.outro]] `unmount` with `outro: true` MUST play the outros of the global transitions of the content and of the local transitions of the elements directly in the mounted root, as described above, before removing the content; local transitions inside nested blocks do not play, and their content is removed with the rest. The returned promise MUST be resolved after the content has been removed.
- [[req:component.unmount.outro-none]] `unmount` with `outro: true` of content that has no such transitions MUST remove the content synchronously and MUST return a promise that is already resolved.
- [[req:component.unmount.not-mounted]] `unmount` of a value that is not the exports of a currently mounted root instance (for example a second `unmount` of the same instance) MUST do nothing except, in development mode, emit a runtime warning with code `lifecycle_double_unmount`, and MUST return a resolved promise.

Whether `unmount` keeps nodes that do not belong to the instance but stand between its nodes is implementation-defined (Annex E). Such nodes are there when another root has been mounted with one of the nodes of the instance as its `anchor`, or when other code has inserted a node between them.

Whether `mount` inserts auxiliary nodes (such as an empty text node used as an anchor) into the target while the instance is mounted is implementation-defined (Annex E); `assert.htmlEqual` style comparisons do not observe them. They do not remain after `unmount` ([[ref:component.unmount.no-residue]]).
