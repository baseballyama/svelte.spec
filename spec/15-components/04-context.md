---
id: sec-context
title: Context
---

**Context** lets a component make values available to all of its descendants without passing them as props. Each component context ([[ref:sec-component-context-record]]) has a **context map**, a Map from keys to values, created on first use from the context map of the nearest ancestor that has one. The functions of this clause are exported by the `svelte` module, on the client and on the server.

```svelte
<!-- Parent.svelte -->
<script>
	import { setContext } from 'svelte';
	let { children } = $props();
	setContext('theme', 'dark');
</script>

{@render children()}
```

```svelte
<!-- Child.svelte, rendered anywhere below Parent -->
<script>
	import { getContext } from 'svelte';
	const theme = getContext('theme');
</script>
```

## Context functions {#sec-context-functions}

### GetContextMap ( name ) {#sec-getcontextmap}

```algorithm
GetContextMap(name)
1. Let ctx be CurrentComponentContext() ([[ref:sec-currentcomponentcontext]]).
2. If ctx is null, throw a runtime error with code `lifecycle_outside_component`.
3. If ctx.[[Contexts]] is ~unset~, then
   a. Let p be ctx.[[Parent]].
   b. While p is not null and p.[[Contexts]] is ~unset~, set p to p.[[Parent]].
   c. Set ctx.[[Contexts]] to a new Map. If p is not null, add to it every entry of p.[[Contexts]], in order.
4. Return ctx.[[Contexts]].
```

*name* is the name of the calling function; it is used only in the message of the error.

The [[Parent]] of a component context is the context that was current when the instance was created. For a component instantiated inside a snippet, that is the context of the component that renders the snippet (with `{@render}`), not the context of the component that declared the snippet ([[ref:sec-render-tag]]). Likewise, the expressions of a snippet, including the content of a component element passed as the `children` snippet, run in the component context of the component that renders the snippet, so a `getContext` call in them reads that component's context map.

### setContext ( key, context ) {#sec-setcontext}

```algorithm
setContext(key, context)
1. Let map be ? GetContextMap("setContext").
2. If async mode is enabled ([[ref:sec-async]], see below) and the current component context has finished its synchronous initialization or a reaction is running, throw a runtime error with code `set_context_after_init`.
3. Perform map.set(key, context).
4. Return context.
```

Async mode is enabled in step 2 when the calling component is compiled with experimental async mode. When the calling component is not, whether async mode is enabled is implementation-defined (Annex E): the reference implementation enables it for every component as soon as any module compiled with experimental async mode has been loaded.

### getContext ( key ) {#sec-getcontext}

```algorithm
getContext(key)
1. Let map be ? GetContextMap("getContext").
2. Return map.get(key).
```

### hasContext ( key ) {#sec-hascontext}

```algorithm
hasContext(key)
1. Let map be ? GetContextMap("hasContext").
2. Return map.has(key).
```

### getAllContexts ( ) {#sec-getallcontexts}

```algorithm
getAllContexts()
1. Return ? GetContextMap("getAllContexts").
```

### createContext ( ) {#sec-createcontext}

```algorithm
createContext()
1. Let key be a new value that is not SameValueZero to any value that exists before the call (the reference uses a new ordinary object).
2. Let get be a new function that performs the following steps when called:
   a. If ? hasContext(key) is false, throw a runtime error with code `missing_context`.
   b. Return ? getContext(key).
3. Let set be a new function with parameter value that performs the following steps when called:
   a. Return ? setContext(key, value).
4. Let has be a new function that performs the following steps when called:
   a. Return ? hasContext(key).
5. Return CreateArrayFromList(« get, set, has »).
```

## Requirements {#sec-context-requirements}

- [[req:context.set]] `setContext(key, value)` called during the initialization of a component instance MUST make *value* available under *key* to `getContext` calls of that instance and of all instances created below it.
- [[req:context.set.returns]] `setContext` MUST return its second argument.
- [[req:context.get]] `getContext(key)` MUST return the value set under *key* by the nearest component (the current instance itself or an ancestor) that set it, at any depth.
- [[req:context.get.missing]] `getContext(key)` MUST return undefined when no such component set *key*.
- [[req:context.get.nearest]] When several ancestors set the same key, the value set by the closest one MUST be returned.
- [[req:context.set.own-component]] A `setContext` call in a component MUST be visible to the `getContext` calls of the same component that run after it, and not to those that ran before it (which see the ancestors' value).
- [[req:context.set.no-effect-on-ancestors]] Context set by a component MUST NOT be visible to its parent, its ancestors or its siblings and their descendants.
- [[req:context.key]] Keys MAY be any ECMAScript value and MUST be compared with SameValueZero, as by a Map: objects by identity, `1` and `"1"` are different keys, `NaN` is equal to `NaN`.
- [[req:context.has]] `hasContext(key)` MUST return true if and only if the current instance or an ancestor set *key*, even if the value set was undefined.
- [[req:context.all]] `getAllContexts()` MUST return a Map whose entries are all the entries visible to the current instance: those inherited from ancestors, in the order in which they were first set, followed by the keys first set by the instance itself.
- [[req:context.parent.render-tree]] The ancestors of an instance for the purpose of context MUST be the instances that were being initialized (or whose reactions were running) when it was created: a component rendered by a snippet passed to another component sees the context of the component that renders the snippet.
- [[req:context.snippet-content]] A `getContext` call in an expression of a snippet, including the content of a component element passed as its `children` snippet, MUST read the context of the component that renders the snippet, not the context of the component whose template contains the snippet, also when the expression is evaluated again.
- [[req:context.in-reaction]] The context functions that read context MUST also work when called by a derived or an effect of a component, including when it runs again after the initialization: they use the component context of that derived or effect.
- [[req:context.outside]] `setContext`, `getContext`, `hasContext` and `getAllContexts` MUST throw a runtime error with code `lifecycle_outside_component` when there is no current component context (for example in an event handler, a timer callback or code that runs after an `await` in a function).
- [[req:context.set.after-init]] When the component calling `setContext` is compiled in experimental async mode (so that async mode is enabled), `setContext` called after the synchronous initialization of the instance (in an effect, or after a top-level `await`, [[ref:async.script.set-context]]) or called by a derived, also by one that is evaluated during the synchronous initialization, MUST throw a runtime error with code `set_context_after_init`.
- [[req:context.create]] `createContext()` MUST return an Array of three functions `[get, set, has]` that use a key that is distinct from the key of every other call of `createContext` and from every value that user code can obtain without reading it from a context map (for example with `getAllContexts`).
- [[req:context.create.key]] Two calls of `createContext` MUST use different keys: setting the context of one does not set the context of the other.
- [[req:context.create.set]] `set(value)` MUST behave as `setContext(key, value)` and return *value*.
- [[req:context.create.get]] `get()` MUST return the value of the nearest component that set the key, as `getContext(key)` does.
- [[req:context.create.has]] `has()` MUST behave as `hasContext(key)`.
- [[req:context.create.missing]] `get()` MUST throw a runtime error with code `missing_context` when no component (the current one or an ancestor) has set the key.
- [[req:context.mount-option]] The `context` option of `mount` (and of `hydrate` and `render`) MUST provide the entries visible to the root instance as if they had been set by an ancestor, and they MUST be the only inherited entries: when the function is called while a component context is current, the entries visible to that component are not visible to the mounted tree (compare [[ref:component.mount.context-parent]], which applies without the option); `setContext` called by a component instance of the mounted tree MUST NOT modify the given Map. (For code that runs directly in the root context of the tree, such as a wrapper function, see [[ref:sec-mount]].)
- [[req:context.mount-isolation]] Context set by a wrapper function around a mounted component ([[ref:component.function.wrapper]]) MUST be visible to the instances of that mounted tree, and not to other mounted trees, except those that are mounted without the `context` option while the component context of an instance of that tree is current: they inherit the entries visible to that instance ([[ref:component.mount.context-parent]]).

Whether context that a component instance sets after an instance below it has called a context function becomes visible to that instance and to the instances below it (also those that are created, or that first call a context function, later) is implementation-defined (Annex E): GetContextMap copies the entries of the nearest ancestor that has a context map. The requirements about inherited context, including [[ref:context.get]], [[ref:context.in-reaction]] and [[ref:component.mount.context-parent]], do not apply to such an entry. Also whether `setContext` may be called after the initialization of a component that is not compiled in experimental async mode (see above), and whether `getAllContexts` returns a new Map or a live view of the context map, is implementation-defined (Annex E).

> NOTE: Context is not reactive: setting a new value under a key does not update descendants that read the old value. To share changing values, put reactive state (such as a state proxy, [[ref:sec-state-proxies]]) in the context.

## Runtime semantics: server {#sec-context-server}

During server rendering, the context functions behave as on the client: each component instance that is rendered has a component context, whose [[Parent]] is the context of the instance that rendered it. `setContext` called after a top-level `await` of the instance script throws `set_context_after_init` ([[ref:async.script.set-context]]).

> NOTE: In the server rendering of the reference implementation, a derived runs with the component context of the component that first reads it instead of that of the component that declares it, so [[ref:context.in-reaction]] does not hold ([[ref:sec-annex-f-derived-context-server]], test `15-components/context-derived-read-by-child`), and `setContext` in a derived does not throw in experimental async mode ([[ref:sec-annex-f-set-context-derived-server]], test `15-components/context-set-in-derived-async-server`). Both are defects.
