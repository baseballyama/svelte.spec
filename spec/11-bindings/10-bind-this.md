---
id: sec-bind-this
title: bind:this
---

`bind:this` assigns a reference to the bound element: the DOM element for a regular element and for `svelte:element`; the `window`, `document` or `document.body` object for `svelte:window`, `svelte:document` and `svelte:body`; and, for a component, the **component instance object**, its instance exports object ([[ref:sec-component-instance-exports]]), which is also what `mount` returns. The binding expression of `bind:this` may be any assignment binding or function binding; it need not refer to state, and its identifier need not resolve ([[ref:bind.early.unresolved]]).

The **each parts** of a `bind:this` directive are the identifier references in its binding expression (or getter expression) that resolve to bindings declared by an enclosing each block (context or index) and that are not `$state` or `$derived` declarations. A **reference** to the bound element is either the bound element itself or a state proxy whose underlying object is the bound element.

For an assignment binding, the reads of the bound value made by BindThis evaluate the binding expression with every member access of its member chain made optional: `a.b.c` is read as `a?.b?.c`, so a nullish intermediate object yields `undefined` instead of throwing. Expressions inside computed keys (such as `v.toUpperCase()` in `els[v.toUpperCase()]`) are evaluated as written. The writes are ordinary assignments.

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
- [[req:bind.this.nullish-object]] When an object of the member chain of an assignment binding is `undefined` or `null` at the time BindThis reads the bound value (for example on destroy, after `obj.a` was set to `undefined` for `bind:this={obj.a.el}`), the read MUST yield `undefined`, so no exception is thrown and nothing is assigned.
- [[req:bind.this.destroy-timing]] When the bound element is destroyed together with an ancestor block or component, the null of [[ref:bind.this.destroy]] MUST be assigned during the teardown of the outermost ancestor effect that is being destroyed (stopping at the effect of the component that contains the directive), before the other teardown steps of that effect and after the teardowns of its descendants: the `onDestroy` callbacks and `$effect` teardowns of the component that contains the directive still observe the element.
- [[req:bind.this.component]] `bind:this` on a component MUST assign the component instance object when the component has been mounted, and null when it is destroyed.

Server rendering does not evaluate or assign `bind:this` ([[ref:bind.server.omitted]]).

> NOTE: Step 2.b usually runs while a batch is committed, as part of a teardown. Such a teardown reads sources with the values they had before the writes of that batch ([[ref:reactivity.effect.teardown-previous-values]]), so a variable of the binding expression that the same batch set to `undefined` is read with its previous value: null is assigned at the previous place, and [[ref:bind.this.nullish-object]] applies only when the object became nullish in an earlier batch.

When step 2.b runs because content whose outros have finished is destroyed ([[ref:transition.outro.teardown-view]]), whether it reads the bound value through the teardown view of that requirement or reads its current value is implementation-defined (Annex E). The two differ when the batch that started the removal also wrote the bound variable, as on a dynamic component element whose old instance has outros: the switch binds the new instance in the same batch, so through the teardown view the bound value is still the old instance when its outros finish, and null is assigned although the new instance is shown. The reference reads through the teardown view.

> NOTE: Only each-block variables are tracked as parts. When a binding expression uses other variables whose values change, the reference is not moved, and null may be assigned at a stale place on destroy.
