---
id: sec-component-instantiation
title: Component instances
---

## Component contexts {#sec-component-context-record}

While a component instance is being initialized, and while the reactions it created run, the runtime maintains a **component context** for it ([[ref:sec-term-component-context]]): a Record with the fields

| Field | Value |
|---|---|
| [[Parent]] | the component context that was current when the instance was created, or null |
| [[Contexts]] | a Map from context keys to values ([[ref:sec-context]]), or ~unset~ until the first context function is called (a Map without entries is not ~unset~) |
| [[Props]] | the props object of the instance |
| [[DeferredEffects]] | a List of the functions of the top-level `$effect` calls (and `onMount` callbacks) made during initialization ([[ref:sec-createusereffect]]) |
| [[Initialized]] | Boolean: true once the initialization of the instance has finished |
| [[Exports]] | the instance exports object, once initialization has finished |

### CurrentComponentContext ( ) {#sec-currentcomponentcontext}

CurrentComponentContext() returns the component context that is current, or null. It is set by InstantiateComponent while an instance is being initialized, by `mount` and `hydrate` for the root instance ([[ref:sec-component-mount]]), and, while a reaction runs, to the component context that was current when the reaction was created ([[ref:sec-updatereaction]]). At any other time (for example while an event handler, a timer callback or a promise reaction runs) it is null.

An instance has its own component context from the start of its initialization, whatever functions its code calls: context and lifecycle functions called during the initialization of a child, directly, through a local alias, through a tagged template or through functions of other modules, apply to the child's component context, never to the parent's ([[ref:lifecycle.during-init]], [[ref:context.set.no-effect-on-ancestors]]).

> NOTE: In production builds, the reference implementation omits the component context of an instance whose code contains no call that the compiler considers able to reach a context or lifecycle function. It treats calls of local bindings that are not imports or props, calls of unresolved globals, and tagged templates as unable to reach them. A call through such a binding, for example `const register = reg; register()` where `reg` is an imported function that calls `onMount`, or `const set = setContext; set('k', v)`, then runs in the component context of the parent: the parent's `onMount` callbacks run first, the child's `onMount` cleanups and `onDestroy` callbacks do not run when the child is destroyed, and context set by the child is visible to its later siblings. Development builds are not affected. The omission is an optimization (commit f1986da75, sveltejs/svelte#11319) that was designed to apply only when the compiler can "guarantee" that no context function is called, directly or indirectly (sveltejs/svelte#11297); the comment of `is_safe_identifier` states the same contract (a safe callee "will not call functions that require component context to exist"), and earlier violations of it were treated as defects (store subscriptions, in the review of sveltejs/svelte#11319; `new` expressions, sveltejs/svelte#14042, fixed by 4a5a0b15d, sveltejs/svelte#14049). Local bindings, unresolved globals and tagged templates are remaining violations, unchanged on the main branch (b3d8f3e68). This specification treats this as a bug of the reference; the tests `15-components/lifecycle-alias-call-ondestroy` and `15-components/context-alias-set-no-leak` are expected failures. The test `15-components/lifecycle-tagged-template-call` shows the tagged-template case (the visitor of tagged templates never marks the component as needing a context): in the client and hydrate modes the parent's `onMount` callback runs before the child's. It is an expected failure of the same entry ([[ref:sec-annex-f-context-omitted]]) in those modes.

## Creating component instances {#sec-component-instance-creation}

### InstantiateComponent ( component, props, anchor ) {#sec-instantiatecomponent}

InstantiateComponent creates a component instance on the client. *anchor* is the DOM node before which the content of the instance is inserted.

```algorithm
InstantiateComponent(component, props, anchor)
1. Let parent be CurrentComponentContext().
2. Let ctx be a new component context with [[Parent]] parent, [[Contexts]] ~unset~, [[Props]] props,
   [[DeferredEffects]] a new empty List, [[Initialized]] false, [[Exports]] undefined.
3. Set the current component context to ctx.
4. Let completion be Completion(the following steps):
   a. Evaluate the statements of the instance script of component, in order ([[ref:sec-component-structure-runtime]]).
   b. Perform ? InstantiateFragment(the template of component, the parent node of anchor, anchor) ([[ref:sec-instantiatefragment]]).
   c. For each function f of ctx.[[DeferredEffects]], in order, perform CreateEffect(user, f) ([[ref:sec-createeffect]]).
   d. Set ctx.[[Exports]] to a new ordinary object with the properties of the instance exports of component ([[ref:sec-component-instance-exports]]).
5. Set ctx.[[Initialized]] to true.
6. Set the current component context to parent.
7. ReturnIfAbrupt(completion).
8. Return ctx.[[Exports]].
```

The effects created in steps 4.a to 4.c are children of the effect that is current when InstantiateComponent is called (the effect of the block, branch or root that contains the component element). The instance is destroyed when that effect is destroyed ([[ref:sec-destroyeffect]]).

- [[req:component.instance.in-place]] The content of a component instance MUST be inserted at the position of the component element, as the DOM nodes of the template of the child, without a wrapper element (except for the wrapper of CSS custom properties, [[ref:sec-component-custom-properties]]).
- [[req:component.instance.order]] A child instance MUST be created synchronously while the template of its parent is instantiated: the instance script of the child, its `$effect.pre` callbacks and its template run to completion before the next sibling component element of the parent is instantiated, and after the instance script of the parent.
- [[req:component.instance.effects-order]] The top-level `$effect` callbacks (and `onMount` callbacks) of a child instance MUST run, in the first flush after the instantiation, before those of its parent; those of sibling instances run in document order.
- [[req:component.instance.independent]] Each instantiation of a component MUST create a new instance with its own state, props, component context and effects: two component elements referring to the same component do not share state declared in the instance script.
- [[req:component.instance.destroy]] When the effect that contains a component instance is destroyed (for example when an enclosing if block switches branch), the instance MUST be destroyed: the teardown functions of its effects run (descendants first, [[ref:sec-destroyeffect]]), its DOM nodes are removed, and other instances are unaffected.
- [[req:component.instance.exports-object]] The instance exports object MUST be an object, also when the component exports nothing, and a different object for each instance.
- [[req:component.recursive]] A component MUST be able to instantiate itself, for example by importing its own module, subject only to the termination of the recursion in the user's code.

The order in which the expressions of the parent's own template are evaluated relative to the instantiation of its child components is implementation-defined (Annex E).

## The component value {#sec-component-function}

The calling convention of a component, the arguments with which the runtime calls it and the value it returns, are implementation-defined ([[ref:sec-component-module-exports]]). The reference implementation uses a function called with an anchor node (client) or a renderer (server) and the props object. The following requirement makes it possible to write component wrappers portably:

- [[req:component.function.wrapper]] A function *F* that calls a component *C* with the arguments that *F* receives, in the same order, and returns the result of that call, MUST be usable wherever a component is expected (as the component of a component element, and with `mount`, `hydrate` and `render`) and MUST behave as *C*. Context set by *F* with `setContext` before the call MUST be visible to the instance of *C* created by the call and to its descendants.

The code of *F* runs in the component context that is current when *F* is called; it is not the component context of the instance of *C*, which is created by the call. Under `mount`, `hydrate` and `render`, that is the root context created for the mounted tree ([[ref:sec-mount]]), so context set by *F* is visible to that tree only ([[ref:context.mount-isolation]]). Which other instances see context set by *F*, and which instance the lifecycle functions called by *F* apply to, are otherwise implementation-defined (Annex E). The reference implementation runs *F*, when it is the component of a component element, in the component context of the parent instance: context set by *F* is also visible to the later siblings of the element and their descendants, and `onMount` and `onDestroy` callbacks registered by *F* belong to the parent instance.

> EXAMPLE: A wrapper that provides context to the component it mounts:
>
> ```js
> import { setContext, mount } from 'svelte';
> import App from './App.svelte';
>
> function WithTheme(...args) {
> 	setContext('theme', 'dark');
> 	return App(...args);
> }
>
> mount(WithTheme, { target: document.body });
> ```

## Instantiation of component elements {#sec-component-element-instantiation}

### InstantiateComponentElement ( element, anchor ) {#sec-instantiatecomponentelement}

```algorithm
InstantiateComponentElement(element, anchor)
1. Let props be CreateComponentProps(element) ([[ref:sec-createcomponentprops]]).
2. If IsDynamicComponentElement(element) is false ([[ref:sec-isdynamiccomponentelement]]), then
   a. Let component be ? Evaluate(the component name expression of element).
   b. Let exports be ? InstantiateComponent(component, props, anchor).
   c. If element has a `bind:this` directive *directive*, perform BindThis(exports, BindingAccessors(directive), parts), where parts are the each parts of directive ([[ref:sec-bindthis]]).
   d. Return unused.
3. Let slot be CreateBranchSlot(anchor) ([[ref:sec-createbranchslot]]).
4. Perform CreateEffect(block, a closure that performs the following steps when run):
   a. Let component be ? Evaluate(the component name expression of element).
   b. If component is undefined or null, perform UpdateBranchSlot(slot, null, empty).
   c. Else, perform UpdateBranchSlot(slot, component, a closure with parameter a that performs:
      i. Let exports be ? InstantiateComponent(component, props, a).
      ii. If element has a `bind:this` directive *directive*, perform BindThis(exports, BindingAccessors(directive), parts), where parts are the each parts of directive.)
5. Return unused.
```

The block effect of step 4 depends on the signals read while evaluating the component name expression, and runs again when one of them changes ([[ref:sec-updatebranchslot]]). The same props object is passed to every instance created by the element.

- [[req:component.dynamic.reactive]] In runes mode, the component of a dynamic component element MUST follow the value of its component name expression: when a signal read by that expression changes, the expression is evaluated again.
- [[req:component.dynamic.switch]] When the new value is a different component (not SameValueZero to the current one), the current instance MUST be destroyed and an instance of the new component MUST be created with the same props; the new instance is inserted at once. The branch of the old instance is removed as a removable unit ([[ref:sec-outros]]): it stays in the DOM until the outros of TransitionsOf of that branch ([[ref:sec-transitionsof]]) have finished. These are its global transitions and the local transitions of the elements directly in the branch, which include the elements at the top level of the old instance's template and of child instances rendered at its top level, but not elements inside a nested block. Content inside a nested block stays, without animation, until then.

- [[req:component.dynamic.nullish]] When the value of the component name expression of a dynamic component element is undefined or null, nothing MUST be rendered, and the current instance, if any, is destroyed.
- [[req:component.dynamic.same]] When the expression is evaluated again and yields the same component, the current instance MUST be kept; its props continue to update in place.
- [[req:component.bind.this.dynamic]] A `bind:this` directive on a dynamic component element MUST bind the instance exports object of the current instance: after a switch, the new instance, also after the outros of the old instance have finished.
- [[req:component.bind.this.dynamic-resume]] When the element switches back to a component whose branch is still outroing, step 2 of [[ref:sec-updatebranchslot]] resumes that branch and creates no instance, so its BindThis does not run again: the binding keeps the instance it held, and when the outros of that instance finish, its destruction assigns null ([[ref:bind.this.destroy]]), although the resumed instance is shown.
- [[req:component.bind.export]] A `bind:` directive whose name is the name of an instance export of a runes mode child that is not one of its props MUST NOT be an error; it passes a prop that the child does not read, and the parent's binding is not assigned the exported value.

> NOTE: In legacy mode, a child exports its `export const` and `export function` bindings to bound props (Annex B), so that `bind:` on such a name assigns the exported value to the parent's binding. The reference implementation also defines the runtime error code `bind_invalid_export` for this case but never emits it.

What happens when the component value of a static component element, or a non-nullish value of a dynamic one, is not a component is implementation-defined (Annex E).

## Runtime semantics: server {#sec-component-instantiation-server}

During server rendering, a component element renders the HTML of an instance of its component in place. The child's instance script runs when the element is reached, in document order ([[ref:component.instance.order]]); `$effect`, `$effect.pre` and `onMount` callbacks do not run ([[ref:sec-effects-runtime-server]]); `bind:this` is not assigned ([[ref:bind.server.omitted]]).

- [[req:component.dynamic.server]] During server rendering, the component name expression of a dynamic component element MUST be evaluated once; if its value is undefined or null nothing is rendered for the element.

> NOTE: The reference evaluates the expression twice when its value is not nullish: once for the test and once for the call. This is a defect ([[ref:sec-annex-f-dynamic-component-server-twice]]); the test `15-components/dynamic-server-once` is an expected failure.

Hydration of a component element adopts the DOM nodes rendered by the server for its instance ([[ref:sec-ssr-hydration]]).
