---
id: sec-legacy-component-api
title: The Svelte 4 component API and svelte/legacy
---

In Svelte 4 a component was a class, instantiated with `new Component({ target, props })`, with the instance methods `$set`, `$on` and `$destroy`. In Svelte 5 a component is used with `mount`, `hydrate` and `unmount` ([[ref:sec-mount]]). This clause specifies the compatibility features that let code written for the Svelte 4 API keep working.

## The compatibility.componentApi option {#sec-legacy-component-api-option}

When the compile option `compatibility.componentApi` is `4` ([[ref:sec-compile-options]]), in either mode:

- [[req:legacy.api.v4.new]] Calling the component with `new` and a single options object (with the properties `target`, `anchor`, `props`, `context`, `intro`, `hydrate`, `recover` of Svelte 4) MUST mount it as by `createClassComponent` with that object and the component ([[ref:sec-createclasscomponent]]) and return the resulting instance. The initial render is complete when the constructor returns. For a custom renderer component, [[ref:renderer.mount.class-component-new]] applies instead.
- [[req:legacy.api.v4.accessors]] The component MUST have accessors ([[ref:sec-legacy-accessors]]): the instance has a getter and setter for each declared prop, and the setter updates the DOM synchronously.
- [[req:legacy.api.v4.mount]] The object returned by `mount` and `hydrate` for the component MUST have the methods `$set` and `$on` in addition to its exports. `$set(props)` MUST perform, for each enumerable property key *k* of `props` (own or inherited, as enumerated by `for`-`in`) such that *k* is a property of the returned object (as by the `in` operator), the assignment of `props[k]` to the property *k* of the returned object: for a declared prop this is its accessor (which flushes), and for an export it replaces the value of that property. Keys that are not properties of the returned object are ignored.
- [[req:legacy.api.v4.mount-on]] `$on(type, fn)` of the object returned by `mount` and `hydrate` MUST add `fn` as a component event listener of the instance for `type` ([[ref:sec-component-events]]), called with the event. Its return value is implementation-defined ([[ref:sec-annex-e-legacy]]); unlike the `$on` of an instance created by `new` or `createClassComponent` ([[ref:legacy.api.v4.on]]), it need not return a function that removes the listener. (The reference implementation throws when the `events` option has a function for `type`, [[ref:sec-annex-f-mount-on-events-type]].)
- [[req:legacy.api.v4.server-render]] In the server build, the component MUST have a static method `render(props, options)` that renders the component on the server ([[ref:sec-render]]) with the props `props` and the context `options.context` (when `options` is present), and returns the result of that rendering, which has at least the properties `html` (the body) and `head`.

Without this option, these methods do not exist (in development mode they throw, [[ref:api.misuse.legacy-methods]]) and calling the component with `new` is not supported ([[ref:api.misuse.new]]).

## createClassComponent ( options ) {#sec-createclasscomponent}

`createClassComponent` is exported by the `svelte/legacy` module. *options* is an object with a `component` property (the component) and the Svelte 4 constructor options. The function creates DOM nodes, so it is for the client: the behavior of a call of it, and of a constructor returned by `asClassComponent`, in the server runtime is undefined. To render a component on the server, use the static method `render` ([[ref:legacy.api.render]]).

The option `anchor` cannot be used together with `hydrate: true`, as in Svelte 4: hydration may remove the children of the target. The behavior of a call with both is implementation-defined (Annex E).

```algorithm
createClassComponent(options)
1. Let props be a new props object whose properties are those of options.props (or none), each held in its own source with SafeEquals, plus an empty listener map ([[ref:sec-component-events]]).
2. Let renderOptions be { target: options.target, anchor: options.anchor, props, context: options.context, intro: options.intro ?? false, recover: options.recover }.
3. If options.hydrate is true, let exports be ? hydrate(options.component, renderOptions); otherwise let exports be ? mount(options.component, renderOptions).
4. Unless options.sync is false or the implementation is in async mode (some component was compiled with `experimental.async`, [[ref:sec-compile-options]]), perform Flush().
5. Return a new instance object I with:
   a. for each own property key k of exports other than "$set", "$on" and "$destroy", an accessor property k that reads and writes exports[k];
   b. a method $set(next) that assigns each own enumerable property of next to props (the change is applied at the next flush);
   c. a method $on(type, fn) that appends to the listener map of props, for type, a function that calls fn with I as this value and the event, and returns a function that removes it;
   d. a method $destroy() that performs unmount(exports) ([[ref:sec-unmount]]).
```

> NOTE: The reference implementation (svelte 5.59.2) performs the flush of step 4 when `options.sync` is false, which is a bug: its condition is `!options.props.$$host || options.sync === false`, while the comment above it says that it does not flush "if the user doesn't want it". The option was added by sveltejs/svelte#12970 (commit 72b066b7f) so that the flush "can be omitted", for sveltejs/kit#12248; SvelteKit 2 passed `sync: false` with the comment "asynchronously instantiate the component, i.e. don't call flushSync". A later comment on sveltejs/svelte#12970 reports the inverted condition. This specification follows the documented intent ([[ref:legacy.api.create-class-component-sync]]).

- [[req:legacy.api.create-class-component]] `createClassComponent({ component, target, props })` MUST mount the component synchronously and return an instance whose `$set` updates the props (applied at the next flush) and whose `$destroy` unmounts it.
- [[req:legacy.api.create-class-component-sync]] `createClassComponent` with the option `sync: false` MUST NOT flush before returning: the effects of the mounted component (for example its `onMount` callbacks) run at the next flush. (The reference implementation fails this requirement; see the NOTE above.)
- [[req:legacy.api.v4.set]] `$set(props)` of an instance created by `new` or `createClassComponent` MUST assign the given props to the props object of the instance (step 5.b); the DOM reflects the changed ones after the next flush. A value that is equal (SafeEquals, [[ref:sec-safeequals]]) to the one that the props object holds is not a change. This matters when the instance has a value of its own for the prop, because an assignment by an accessor or by the component did not reach the props object ([[ref:sec-legacy-prop-updates]]): for a prop that is not `$bindable` in runes mode, and for a prop that `options.props` did not have. The instance then keeps its own value.
- [[req:legacy.api.v4.on]] `$on(type, fn)` MUST add a listener for the component events of type `type` of the instance, called with the instance as this value, and MUST return a function that removes the listener. (The reference implementation throws when `type` is the name of a property of `Object.prototype`, [[ref:sec-annex-f-event-type-prototype]].)
- [[req:legacy.api.v4.destroy]] `$destroy()` MUST unmount the instance and remove its DOM nodes.

## asClassComponent ( component ) {#sec-asclasscomponent}

`asClassComponent` is exported by the `svelte/legacy` module.

- [[req:legacy.api.as-class-component]] `asClassComponent(component)` MUST return a constructor that, called with `new` and Svelte 4 constructor options, behaves as `createClassComponent` with those options and `component`.
- [[req:legacy.api.render]] In the server build of `svelte/legacy`, the constructor returned by `asClassComponent` MUST also have a static method `render(props, options)` that renders the component on the server ([[ref:sec-render]]) with the props `props` and, when `options` is present, the context `options.context`, and returns an object with the properties `html` (the body), `head` and `css` (an object `{ code: '', map: null }`). The object is also a thenable whose `then(onfulfilled)` calls `onfulfilled` with an object that has the same `html`, `head` and `css`. If the rendering fails, awaiting the object rejects with the exception; when the implementation is not in async mode, whether a direct call `then(onfulfilled, onrejected)` throws the exception or calls `onrejected` is implementation-defined (Annex E).
- [[req:legacy.api.render.options]] The static method `render` of [[ref:legacy.api.render]] MUST pass the `csp` and `transformError` properties of `options` to `render` as its options of the same names ([[ref:sec-render-options]]): `transformError` transforms the errors caught by error boundaries with a `failed` snippet ([[ref:sec-svelte-boundary-server]]), and a `csp` with both a truthy `hash` and a truthy `nonce` makes the call to the static method throw a runtime error with code `invalid_csp` ([[ref:api.render.csp-invalid]]).
- [[req:legacy.api.render.async]] When the implementation is in async mode ([[ref:sec-compile-options]]), the `then(onfulfilled, onrejected)` method of the object returned by the static method `render` MUST wait for the asynchronous rendering to complete ([[ref:api.render.thenable]]) and then call `onfulfilled` with an object whose `html` is the body, `head` the head, `css` the record `{ code: '', map: null }`, and `hashes` the CSP hashes of the render result ([[ref:api.render.hashes]]); if the rendering fails, it MUST call `onrejected` with the reason. So awaiting the object yields the complete output of asynchronous rendering.

## run ( fn ) {#sec-legacy-run}

`run` is exported by the `svelte/legacy` module. It is the replacement that automatic migration uses for reactive statements.

- [[req:legacy.api.run]] On the client, `run(fn)` MUST create an effect of kind `pre` that calls `fn` (as `$effect.pre`, [[ref:sec-effects]]): `fn` runs before the DOM of the component is created or updated, and again whenever a signal it read changes. On the server, `run(fn)` MUST call `fn` once, immediately.
- [[req:legacy.api.run-recursive]] When a run of the effect created by `run` writes a signal that marks the effect itself dirty again, the runtime MUST emit the runtime warning `legacy_recursive_reactive_block` and MUST NOT run the effect again because of that write.

## handlers ( ...fns ) {#sec-legacy-handlers}

- [[req:legacy.api.handlers]] `handlers(...fns)` MUST return a function that, called with this value *t* and an event, calls each of `fns` that is not null or undefined, in order, with *t* and the event; if a function calls `stopImmediatePropagation()` on the event, the later functions are not called. An exception thrown by one function MUST NOT prevent the others from being called; each such exception is rethrown in a separate microtask.

## createBubbler ( ) {#sec-legacy-createbubbler}

- [[req:legacy.api.create-bubbler]] `createBubbler()` MUST throw a runtime error with code `lifecycle_outside_component` when there is no current component context; otherwise it returns a function `bubble(type)` that returns an event handler which, when called with an event, does the following, using the component context *context* that was current when `createBubbler` was called: if the listener map of *context*.[[Props]] has no listener for `type`, it returns true (whatever the event's `defaultPrevented` is), except that when listeners for `type` were added and all of them were removed again (by the function that `$on` returns, [[ref:legacy.api.v4.on]]), the return value is implementation-defined ([[ref:sec-annex-e-legacy]]); otherwise it performs DispatchComponentEvent(*context*, `type`, event, *context*.[[Exports]]) ([[ref:sec-dispatchcomponentevent]]), so that the listeners are called with the exports object of the component as this value, and returns false if the event's `defaultPrevented` is then true and true otherwise.

## Event modifier functions {#sec-legacy-modifier-functions}

The `svelte/legacy` module exports `preventDefault`, `stopPropagation`, `stopImmediatePropagation`, `self`, `trusted` and `once`, each a function that takes a handler and returns a new handler, and `passive` and `nonpassive`, which are actions.

- [[req:legacy.api.modifiers]] Each of `preventDefault(fn)`, `stopPropagation(fn)`, `stopImmediatePropagation(fn)`, `self(fn)`, `trusted(fn)` and `once(fn)` MUST return a handler that behaves like `fn` wrapped by the step of OnDirectiveHandler for the modifier of the same name ([[ref:sec-ondirectivehandler]]); `once` keeps its state per returned handler.
- [[req:legacy.api.passive]] `passive` and `nonpassive`, used as actions with the parameter `[type, getHandler]`, MUST add to the node a listener for `type` that calls the function returned by `getHandler()`, with the `passive` option true (for `passive`) or false (for `nonpassive`), and remove it when the action is destroyed.

When `getHandler` is called, whether it is called again (with the listener removed and added again) when state that it read changes, and so the position of the action's listener among the listeners of the node after that, and what the listener does when `getHandler()` returns `null` or `undefined`, are implementation-defined (Annex E).

- [[req:legacy.api.server-stubs]] In the server build of `svelte/legacy`, each of `handlers`, `createBubbler`, `preventDefault`, `stopPropagation`, `stopImmediatePropagation`, `self`, `trusted`, `once`, `passive` and `nonpassive` MUST be a function that, whatever its arguments, does nothing, does not throw (also when there is no current component context) and returns undefined. In particular, on the server `createBubbler()` and `handlers(...)` return undefined, not a function.

## Static semantics: warnings {#sec-legacy-component-api-warnings}

- [[req:legacy.api.creation-warning]] The compiler MUST emit the warning `legacy_component_creation` for each expression statement anywhere in a component (in the instance or module script, or in a template expression such as the body of an event handler), in either mode, or in a module compiled with `compileModule`, whose expression is `new C(o)` where `C` is an identifier that resolves to the default import of a module whose specifier ends with `.svelte`, and `o` is an object literal with a property whose key is the identifier `target`. The default import is an ImportedDefaultBinding (`import C from '...'`); `import { default as C } from '...'` is not one. The key of the property is the identifier `target` when it is written `target` (also as a shorthand property, a method, a getter or a setter) or as the computed property name `[target]`, whatever the value of the expression `target`; a string literal key, also computed (`'target'`, `['target']`), is not. A `new` expression that is not an expression statement (for example the initializer of a declaration), a namespace import, or an options object without `target` is not warned about.
