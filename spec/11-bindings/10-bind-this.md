---
id: sec-bind-this
title: bind:this
---

`bind:this` assigns a reference to the bound element: the DOM element for a regular element and for `svelte:element`; the `window`, `document` or `document.body` object for `svelte:window`, `svelte:document` and `svelte:body`; and, for a component, the **component instance object**, its instance exports object ([[ref:sec-component-instance-exports]]), which is also what `mount` returns. The binding expression of `bind:this` may be any assignment binding or function binding; it need not refer to state, and its identifier need not resolve ([[ref:bind.early.unresolved]]).

The **each parts** of a `bind:this` directive are the identifier references in its binding expression (or getter expression) that resolve to bindings declared by an enclosing each block (context or index) and that are not `$state` or `$derived` declarations. A **reference** to the bound element is either the bound element itself or a state proxy whose underlying object is the bound element.

### BindThis ( target, accessors, parts ) {#sec-bindthis}

```algorithm
BindThis(target, accessors, parts)
1. Let current be undefined, and previous be undefined.
2. Create an effect (kind `user`) that performs the following steps:
   a. Create an effect (kind `render`) that performs the following steps:
      i. Set previous to current.
      ii. Set current to a List of the current values of parts (tracked).
      iii. Untrack the following steps:
          1. If ? accessors.[[Get]]() evaluated with the each parts bound to current is not a reference to target, then
             a. Perform ? accessors.[[Set]](target), with the each parts bound to current.
             b. If previous is not undefined and ? accessors.[[Get]]() evaluated with the each parts bound to previous is a reference to target, perform ? accessors.[[Set]](null), with the each parts bound to previous.
   b. When this effect is destroyed: if ? accessors.[[Get]]() evaluated with the each parts bound to current is a reference to target, perform ? accessors.[[Set]](null) with the each parts bound to current. This step runs as part of the teardown of the outermost ancestor effect that is being destroyed, up to the effect of the component that contains the directive.
3. Return unused.
```

- [[req:bind.this.element]] `bind:this` on a regular element or `svelte:element` MUST assign the element. On `svelte:element`, when the tag changes and a new element is created, the new element is assigned.
- [[req:bind.this.timing]] The reference MUST be assigned in an effect that runs after the bound element has been inserted: it is `undefined` (or the initial value of the bound variable) while the component's script runs and in the first run of its `$effect.pre` callbacks, and it is assigned before the first run of the `$effect` callbacks of the component that contains the directive.
- [[req:bind.this.destroy]] When the bound element is destroyed, the binding MUST assign null, but only if reading the bound value still yields a reference to that element (another element bound to the same place in the meantime is not overwritten).
- [[req:bind.this.function]] For a function binding, the setter is called with the element when the getter does not return a reference to it, and with null on destroy under the condition of [[ref:bind.this.destroy]].
- [[req:bind.this.each]] When the binding expression uses variables of an enclosing each block (such as `els[i]`), each element MUST be assigned at the place denoted by the variables of its own item; when those variables change for an item, the element is assigned at the new place and null is assigned at the previous place if it still refers to the element; when the item is destroyed, null is assigned at its place.
- [[req:bind.this.component]] `bind:this` on a component MUST assign the component instance object when the component has been mounted, and null when it is destroyed.

Server rendering does not evaluate or assign `bind:this` ([[ref:bind.server.omitted]]).

> NOTE: Only each-block variables are tracked as parts. When a binding expression uses other variables whose values change, the reference is not moved, and null may be assigned at a stale place on destroy.
