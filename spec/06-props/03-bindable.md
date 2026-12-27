---
id: sec-bindable-rune
title: The `$bindable` rune
---

## Syntax {#sec-bindable-rune-syntax}

`$bindable()` and `$bindable(fallback)` mark a prop of a props declaration ([[ref:sec-props-rune-syntax]]) as **bindable**: a parent component may then pass it with a `bind:` directive ([[ref:sec-bind-component-props]]) and receive the values the child assigns to it.

```svelte
<script>
	let { value = $bindable(), items = $bindable([]) } = $props();
</script>
```

## Static semantics: early errors {#sec-bindable-rune-early-errors}

- [[req:bindable.early.location]] It is a compile error with code `bindable_invalid_location` if a `$bindable` call is not the entire initializer of a property of the pattern form of a props declaration. Precisely, the call's parent must be an `AssignmentPattern` whose parent is a property of an `ObjectPattern` that is the target of a `VariableDeclarator` whose initializer is a `$props()` call. In particular, `$bindable` is rejected as a variable initializer, in a pattern initialized by anything other than `$props()`, inside a larger fallback expression, as the argument of another `$bindable` call, as an expression statement, and in template expressions. In a module, where `$props()` itself is rejected, every `$bindable` call is in a rejected program: `let { a = $bindable() } = $props()` is an error with code `props_invalid_placement` ([[ref:props.early.placement]]), and any other `$bindable` call is misplaced.
- [[req:bindable.early.arguments]] It is a compile error with code `rune_invalid_arguments_length` if a `$bindable` call has more than one argument, and with code `rune_invalid_spread` if its argument is a `SpreadElement`.

> NOTE: When the props declaration itself is misplaced (for example inside a function), `props_invalid_placement` is reported ([[ref:props.early.placement]]).

## Runtime semantics: client {#sec-bindable-rune-client}

A bindable prop is initialized by InitializeProp ([[ref:sec-initializeprop]]) with *bindable* true; its fallback expression is the argument of `$bindable`, if any.

- [[req:bindable.bound.read]] When the prop is bound (IsBoundProp is true), reading it reads the parent's binding through the props object, so parent updates reach the child as for any prop.
- [[req:bindable.bound.write]] When the prop is bound, assigning to its local binding calls the setter of the props object with the assigned value, which assigns the parent's binding ([[ref:sec-bind-component-props]]); every reader of that binding, in the parent and in the child, then observes the new value of the parent's binding. For a function binding, that is the value the getter returns after the setter call, which is not the assigned value if the setter transforms or ignores it. This includes assignments made while the child's instance script runs.
- [[req:bindable.unbound.local]] When the prop is not bound, it behaves like a non-bindable prop: assignments are local ([[ref:props.reassign.local]]) and last until the parent passes a different value ([[ref:props.reassign.parent-wins]]).
- [[req:bindable.fallback.unbound]] When the prop is not bound and its value in the props object is undefined, reading it yields the fallback value, as for any prop ([[ref:sec-props-fallback]]).
- [[req:bindable.fallback.proxy]] The fallback value of a bindable prop is converted with MaybeProxy ([[ref:sec-propvalue]]): a plain object or array fallback is a deeply reactive state proxy, and mutating it updates its readers.
- [[req:bindable.assign.proxy]] A plain object or array assigned to an unbound bindable prop is converted to a state proxy ([[ref:sec-writepropreference]]), so later mutations of it update its readers.
- [[req:bindable.bind-undefined]] If the prop is bound, its fallback expression is present, and the value of the parent's binding is undefined when the child is instantiated, the runtime MUST throw a runtime error with code `props_invalid_value`, in development and in production mode. Without a fallback expression, binding an undefined value is allowed.
- [[req:bindable.mutation]] Mutating a state proxy received through a bound prop does not emit `ownership_invalid_mutation` ([[ref:props.mutate.warning]]).
- [[req:bindable.mutation.notify]] When a bound bindable prop is mutated through a member assignment or update expression rooted at its local binding, and the parent's binding is a store subscription (`bind:value={$store}`, [[ref:sec-store-subscription-assignment]]), or a bindable prop of the parent that is itself bound, directly or through further components in the same way, to a store subscription, or the parent component is in legacy mode (Annex B), the runtime calls the setter of the props object with the current value of the prop after the mutation. The parent's binding is therefore assigned (for a store subscription, also at the end of a chain of bound props, the store's `set` is called with the mutated object) and its readers are updated, even though the value is not a state proxy. When the parent is in runes mode and its binding is neither a store subscription nor bound to one in this way, the mutation does not call the setter.
- [[req:bindable.not-bindable]] A parent MAY use `bind:` on a prop that the child did not declare bindable. This is not an error, in development or production mode. The child reads the parent's value as for any prop, and assignments in the child are local ([[ref:props.reassign.local]]); they are not propagated to the parent.

> NOTE: The reference implementation defines a runtime error code `bind_not_bindable` but, since version 5.17, never emits it: binding validation was removed deliberately (sveltejs/svelte#14946). A conforming implementation MUST NOT reject such a binding.

> NOTE: For a simple fallback expression ([[ref:sec-issimplefallback]]) that evaluates to undefined, such as `$bindable(undefined)` or `$bindable(U)` with `const U = undefined`, whether the fallback counts as present for [[ref:bindable.bind-undefined]] is implementation-defined (Annex E). The reference implementation evaluates such an expression eagerly and treats the result undefined as no fallback, so it does not throw; a fallback expression that is not simple (such as `void 0`) always counts as present.

## Runtime semantics: server {#sec-bindable-rune-server}

During server rendering, `$bindable(fallback)` contributes only its fallback expression to the destructuring described in [[ref:props.server.fallback]].

- [[req:bindable.server.writeback]] After a child component has been rendered on the server, for each bindable prop that the parent bound, if the value of the parent's binding was undefined and the final value of the child's local binding is not undefined, that value is assigned to the parent's binding, which causes the parent to render again ([[ref:sec-server-bind-rerender]]). This also holds for a binding given by two functions, whose setter is called with the value. If the value of the binding is still undefined after the assignment (for example because the setter ignores the value), it is implementation-defined whether the parent renders again, and so whether the render completes (Annex E). Assignments to bound props whose parent value was not undefined are not propagated during server rendering.

> NOTE: The reference implementation does not render the parent again after it has called the setter of a function binding, so content that precedes the component element shows the old value. This is a defect ([[ref:sec-annex-f-function-binding-rerender]]); the test `06-props/bindable-server-function-binding` is an expected failure.

> NOTE: Server rendering does not detect the condition of [[ref:bindable.bind-undefined]]; see Annex E.
