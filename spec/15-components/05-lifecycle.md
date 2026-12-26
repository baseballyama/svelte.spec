---
id: sec-lifecycle
title: Lifecycle functions
---

A component instance has two lifecycle events: it is **mounted** when its initialization has finished and its DOM is in the document, and it is **destroyed** when it is removed ([[ref:component.instance.destroy]]). The `svelte` module exports `onMount` and `onDestroy` to run code at these moments. They must be called while the instance is being initialized, but they need not be called by code of the component itself: a function of another module called during the initialization may call them.

```svelte
<script>
	import { onMount, onDestroy } from 'svelte';

	onMount(() => {
		const interval = setInterval(() => console.log('tick'), 1000);
		return () => clearInterval(interval);
	});

	onDestroy(() => console.log('destroyed'));
</script>
```

## Lifecycle functions {#sec-lifecycle-functions}

### onMount ( fn ) {#sec-onmount}

```algorithm
onMount(fn)
1. Let ctx be CurrentComponentContext() ([[ref:sec-currentcomponentcontext]]).
2. If ctx is null, throw a runtime error with code `lifecycle_outside_component`.
3. If ctx belongs to a component in legacy mode, see Annex B.
4. Perform ? CreateUserEffect(a function that performs the following steps when called) ([[ref:sec-createusereffect]]):
   a. Let result be ? Untrack(fn) ([[ref:sec-untrack]]).
   b. If IsCallable(result) is true, return result.
   c. Return undefined.
5. Return undefined.
```

The effect created in step 4 reads no signal (step 4.a is untracked), so it runs once; the function returned by *fn*, if any, is its teardown, called when the instance is destroyed. An instance can be destroyed before the flush that would first run its `user` effects, for example by `unmount` directly after `mount`, or by an exception thrown while a sibling is created. The effect then never runs, so *fn* is not called and there is no teardown; since `onDestroy` is defined through `onMount`, its callback is not called either.

### onDestroy ( fn ) {#sec-ondestroy}

```algorithm
onDestroy(fn)
1. Let ctx be CurrentComponentContext().
2. If ctx is null, throw a runtime error with code `lifecycle_outside_component`.
3. Perform ? onMount(a function that returns a function that performs ? Untrack(fn)).
4. Return undefined.
```

### beforeUpdate ( fn ) and afterUpdate ( fn ) {#sec-beforeupdate-afterupdate}

`beforeUpdate` and `afterUpdate` are legacy lifecycle functions. Their algorithm, including the check that rejects them when the current component context belongs to a component in runes mode, is defined in Annex B ([[ref:sec-legacy-lifecycle-registration]]).

Importing `beforeUpdate` or `afterUpdate` by an import specifier whose imported name is written as an identifier, in a runes mode component, is a compile error ([[ref:sec-script-imports-early-errors]]); the runtime check applies when they are called by other code, for example a function of another module, or through a namespace import or an import specifier whose imported name is a string literal.

## Requirements {#sec-lifecycle-requirements}

- [[req:lifecycle.during-init]] `onMount` and `onDestroy` MUST be callable during the initialization of a component instance, directly or through functions of other modules; they apply to the instance being initialized. The initialization includes the instantiation of the template (step 4 of [[ref:sec-instantiatecomponent]]), in runes mode and in legacy mode: a callback registered by a function that a template expression calls while the template is created is called like one registered by the instance script.

> NOTE: In a legacy component whose instance script registers no lifecycle callback, the reference implementation never calls an `onMount` or `onDestroy` callback that is registered while the template is created. This is a defect ([[ref:sec-annex-f-lifecycle-template-legacy]]); the test `15-components/lifecycle-in-template-legacy` is an expected failure.

- [[req:lifecycle.outside]] `onMount`, `onDestroy`, `beforeUpdate` and `afterUpdate` MUST throw a runtime error with code `lifecycle_outside_component` when there is no current component context (for example when called in an event handler).
- [[req:lifecycle.onmount.timing]] An `onMount` callback MUST run after the instance has been initialized and its DOM nodes have been inserted in the document, in the flush that follows the instantiation (not synchronously during `mount`, [[ref:component.mount.effects-deferred]]).
- [[req:lifecycle.onmount.order]] The `onMount` callbacks of child instances MUST run before those of their parent; those of sibling instances run in document order.
- [[req:lifecycle.onmount.effect]] Within an instance, `onMount` callbacks and top-level `$effect` callbacks MUST run in the order in which they were registered.
- [[req:lifecycle.onmount.untracked]] An `onMount` callback MUST run exactly once per instance, or not at all if the instance is destroyed before the flush that would run it ([[ref:lifecycle.onmount.timing]]): signals read by it are not tracked, so later changes of state do not run it again.
- [[req:lifecycle.onmount.cleanup]] If an `onMount` callback returns a function synchronously, that function MUST be called when the instance is destroyed. Any other return value, including a promise returned by an async function, is ignored.
- [[req:lifecycle.ondestroy]] An `onDestroy` callback MUST be called once, when the instance is destroyed, if the flush that first runs the `onMount` callbacks and `$effect`s of the instance has taken place. If the instance is destroyed before that flush, the `onDestroy` callback MUST NOT be called ([[ref:sec-onmount]]).
- [[req:lifecycle.ondestroy.order]] When an instance is destroyed, the destruction callbacks of its descendants MUST run before its own; those of sibling instances run in document order; within an instance, `onDestroy` callbacks and functions returned by `onMount` callbacks run in the order in which they were registered.
- [[req:lifecycle.ondestroy.after-removal]] When an instance is destroyed without an outro (or after its outros have finished), its DOM nodes MUST be removed from the document before its `onMount` cleanups and `onDestroy` callbacks run: destroying an effect removes its DOM nodes before running the teardowns of the effect and its descendants ([[ref:sec-destroyeffect]]).
- [[req:lifecycle.onmount.server]] During server rendering, `onMount` MUST do nothing: its callback is never called.
- [[req:lifecycle.ondestroy.server]] During server rendering, `onDestroy` callbacks MUST run after the whole component tree has been rendered: the callbacks of descendants before those of their ancestors, siblings in document order, and within an instance in registration order.
- [[req:lifecycle.legacy-only]] On the client, `beforeUpdate` and `afterUpdate` called during the initialization of a component in runes mode MUST throw a runtime error with code `lifecycle_legacy_only`. During server rendering, `beforeUpdate` and `afterUpdate` do nothing.

Calling `onMount` or `onDestroy` from a derived or an effect of a component after its initialization (when the current component context is that of the reaction) is implementation-defined (Annex E). During server rendering, the behavior of `onDestroy` called outside the rendering of a component is implementation-defined. When the rendering throws, the `onDestroy` callbacks registered before the failure still run and the rendering fails with its own exception ([[ref:ssr.render.ondestroy-throw-failed]]).

> NOTE: The Svelte documentation describes `onDestroy` callbacks as running immediately before the component is unmounted. In the reference implementation, and in this specification, the nodes of the instance are already removed when they run ([[ref:lifecycle.ondestroy.after-removal]]); state of the instance (such as a `bind:this` reference) is still readable.

> NOTE: `tick()` ([[ref:sec-tick]]) can be used where code must run after the DOM has been updated; `$effect` and `$effect.pre` ([[ref:sec-effects]]) replace `afterUpdate` and `beforeUpdate` in runes mode.
