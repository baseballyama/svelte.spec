---
id: sec-api-hydrate
title: The hydrate function
---

`hydrate` is exported by the `svelte` module. Like `mount`, it creates a root instance of a component compiled with `generate: "client"`; instead of creating new DOM nodes, it adopts the nodes of the `body` of a server output of the same component that are children of the target ([[ref:sec-hydration]]).

```js
import { hydrate } from 'svelte';
import App from './App.svelte';

const app = hydrate(App, {
	target: document.querySelector('#app'),
	props: { name: 'world' }
});
```

## hydrate ( component, options ) {#sec-hydrate}

The options are those of `mount` ([[ref:sec-mount]]), except that `renderer` is not used, that `anchor` is not an option of `hydrate` (hydration may remove the children of the target; what `hydrate` does with an `anchor` is implementation-defined), that `intro` defaults to false ([[ref:transition.intro.hydrate-option]]), also for the mount of step 9, and that the option `recover` is added:

| Option | Meaning | Default |
|---|---|---|
| `recover` | whether a failed hydration falls back to emptying the target and mounting the component | true |

```algorithm
hydrate(component, options)
1. Let target be options.target. Let opts be a copy of options whose `intro` option is options.intro if it is not undefined, and false otherwise.
2. Let start be the first child node of target that is the hydration start marker of a root instance ([[ref:sec-hydration-markers]]), or none if there is no such child.
3. If start is none, let failure be a hydration failure without a warning, and go to step 6.
4. Let completion be Completion(HydrateRoot(component, opts, start)) ([[ref:sec-hydrateroot]]).
5. If completion is a normal completion, return completion.[[Value]]. Otherwise let failure be completion.[[Value]].
6. If failure is a Svelte runtime error, throw failure.
7. If opts.recover is false, throw a runtime error with code `hydration_failed`.
8. Remove every child node of target.
9. Return ? mount(component, opts) ([[ref:sec-mount]]).
```

Whether `hydrate` assigns the `intro` property of the options object given by the caller, instead of only using its own copy, is implementation-defined (Annex E). The reference assigns `options.intro ?? false` to `options.intro` before step 2: after the call, an options object that had no `intro` property has one whose value is false, and the call throws a `TypeError` when that property cannot be assigned (for example when the options object is frozen). `mount` does not modify its options object in the reference.

A hydration failure is raised by HydrateRoot when the DOM does not have the structure that the component expects, after emitting the warning `hydration_mismatch` ([[ref:sec-hydration-mismatch]]). A user exception thrown during hydration, for example by an instance script, also makes the hydration fail. When HydrateRoot completes abruptly, the root effect that it created has been destroyed, with all effects of the attempt, as for a `mount` that throws (step 5.c of [[ref:sec-createeffect]]). The side effects of the attempt, such as those of its instance scripts, are not undone.

## Requirements {#sec-hydrate-requirements}

- [[req:api.hydrate.adopt]] When the target contains, as children, the `body` of a server output of the component rendered with props equal to the hydration props, `hydrate` MUST adopt the existing nodes: the elements of the server output remain in the document and become the elements of the instance, and no second copy of the content is created.
- [[req:api.hydrate.interactive]] After `hydrate`, the instance MUST behave as an instance created by `mount`: its event handlers are attached to the adopted elements, and changes of its state update the adopted DOM.
- [[req:api.hydrate.returns]] `hydrate` MUST return the instance exports object of the root instance ([[ref:sec-component-instance-exports]]).
- [[req:api.hydrate.options]] The `props`, `context` and `transformError` options of `hydrate` MUST have the meaning they have for `mount`: in particular, an error caught by an error boundary during hydration is passed to `transformError`, and its result reaches the `onerror` handler and the `failed` snippet of the boundary ([[ref:sec-svelte-boundary]]).
- [[req:api.hydrate.recover-intro]] When hydration fails and `hydrate` mounts the component instead (steps 8 and 9), the mount MUST use the `intro` option of `hydrate`, whose default is false: intro transitions play only if `intro: true` was passed to `hydrate`.
- [[req:api.hydrate.surrounding]] Child nodes of the target that precede or follow the server output of the component MUST be kept, in place, by a successful hydration.
- [[req:api.hydrate.no-output]] When the target does not contain a server output of a component as children (for example when it is empty, or contains only HTML that was not produced by server rendering, or contains the server output only inside another element), `hydrate` with `recover` not false MUST remove every child node of the target and mount the component in it, as `mount` does.
- [[req:api.hydrate.no-output-no-recover]] In the situation of [[ref:api.hydrate.no-output]], `hydrate` with `recover: false` MUST throw a runtime error with code `hydration_failed`.
- [[req:api.hydrate.mismatch-recover]] When hydration fails because of a hydration mismatch ([[ref:sec-hydration-mismatch]]), `hydrate` with `recover` not false MUST remove every child node of the target, including nodes that precede or follow the server output, and mount the component in it, as `mount` does; the instance exports object of that instance is returned.
- [[req:api.hydrate.recover-cleanup]] When `hydrate` recovers from a failed hydration by mounting the component (steps 8 and 9), the event listeners that the failed attempt added to the window, the document or the `body` element (with `svelte:window`, `svelte:document` and `svelte:body`) MUST be removed, so that each handler of the mounted instance runs once per event, whether the hydration failed because of a hydration mismatch or because of a user exception. In both cases, and also when `recover` is false, the effects of the failed attempt MUST be destroyed before `hydrate` mounts the component or throws: the teardown functions of those that ran (such as `$effect.pre`) are called, and those that have not run (such as `$effect`) never run.
- [[req:api.hydrate.mismatch-no-recover]] When hydration fails because of a hydration mismatch, `hydrate` with `recover: false` MUST throw a runtime error with code `hydration_failed`.
- [[req:api.hydrate.mismatch-async]] When a hydration mismatch is detected in content that is hydrated after an async expression or a top-level await has settled, when `hydrate` may already have returned, the runtime MUST emit `hydration_mismatch` and MUST replace at least the content of the block or component that waited by newly rendered content, which is updated as after `mount`. The effects created by the failed attempt are destroyed. Content outside MAY keep its hydrated nodes. The same applies when the hydration of such content fails for another structural difference.
- [[req:api.hydrate.user-exception]] When a user exception is thrown during hydration and is not handled by an error boundary, `hydrate` with `recover` not false MUST remove every child node of the target and mount the component as `mount` does; if mounting throws, `hydrate` throws that exception.
- [[req:api.hydrate.user-exception-no-recover]] When a user exception is thrown during hydration and is not handled by an error boundary, `hydrate` with `recover: false` MUST throw a runtime error with code `hydration_failed`.
- [[req:api.hydrate.svelte-error]] When a Svelte runtime error is thrown during hydration and is not handled by an error boundary, `hydrate` MUST throw that error, whatever the value of `recover`, and MUST NOT mount the component again.

The state of the target after `hydrate` throws `hydration_failed` is implementation-defined (Annex E). Whether the implementation reports a user exception that makes hydration fail (the reference writes it with `console.warn`) is implementation-defined.

> NOTE: Because a failed hydration discards the server-rendered DOM and creates it again, a mismatch costs a second rendering and may lose state that the user entered before hydration (such as text typed into an input). The repairs specified in [[ref:sec-hydration-repairs]] avoid such failures for the common differences between the server and the client.
