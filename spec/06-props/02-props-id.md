---
id: sec-props-id
title: The `$props.id` rune
---

## Syntax {#sec-props-id-syntax}

`$props.id()` produces a string that identifies the component instance and is the same on the server and in the hydrated client. It is used as the initializer of a variable declaration at the top level of the instance script:

```svelte
<script>
	const uid = $props.id();
</script>

<label for="{uid}-name">Name</label>
<input id="{uid}-name" />
```

## Static semantics: early errors {#sec-props-id-early-errors}

- [[req:props.id.early.placement]] It is a compile error with code `props_id_invalid_placement` unless the `$props.id()` call is the initializer of a `VariableDeclarator` in the instance script whose target is a `BindingIdentifier` and whose innermost enclosing scope ([[ref:sec-scope-tree]]) is the instance scope. The declaration MAY contain other declarators. In particular, `$props.id()` is rejected with a pattern target, as an expression statement, inside a function or a nested block, in the module script, in a `.svelte.js` or `.svelte.ts` module, in template expressions, as the object of a member expression, and as the right-hand side of an assignment.
- [[req:props.id.early.placement-unbraced]] As for `$props()` ([[ref:props.early.placement-unbraced]]), the declaration is accepted when it is a `var` declaration that is the body of an `if` or labelled statement without a block, and when it is the declaration of an `export` declaration (`export const id = $props.id();`).
- [[req:props.id.early.duplicate]] It is a compile error with code `props_duplicate` if a component contains more than one `$props.id()` call (and the second one has no `SpreadElement` argument, [[ref:props.early.spread-precedence]]).
- [[req:props.id.early.arguments]] It is a compile error with code `rune_invalid_arguments` if a `$props.id()` call has an argument, and with code `rune_invalid_spread` if an argument is a `SpreadElement`.
- [[req:props.id.early.constant]] The binding initialized by `$props.id()` is constant even when declared with `let`: an assignment to it is a compile error with code `constant_assignment` ([[ref:sec-assignments-early-errors]]).

> NOTE: The reference implementation accepts an assignment that precedes the declaration in the source text, in a function. This is a defect (Annex F).

## Runtime semantics: client {#sec-props-id-client}

The value of the binding is determined once per component instance, before the instance script runs.

- [[req:props.id.string]] The value is a string.
- [[req:props.id.unique]] Distinct component instances created by the same client runtime receive distinct values, except that instances hydrated from different server renders receive the values of [[ref:props.id.hydration]], which are distinct when the server renders used different prefixes, and can be equal otherwise. The prefix of a render is its `idPrefix` option ([[ref:sec-api-render]]); a render without the option has the empty String as its prefix, like a render with `idPrefix: ''`.

> NOTE: The values of a server render are distinct within that render ([[ref:props.id.server-unique]]) but not across renders: two server renders without an `idPrefix`, or with the same one, produce the same values, and a client runtime that hydrates both (for example several islands of one page) gives the corresponding instances equal values. The `idPrefix` option exists for this case (sveltejs/svelte#15428).
- [[req:props.id.hydration]] When a component instance is hydrated ([[ref:sec-term-hydration]]), its value is the value that the server render produced for the corresponding instance.
- [[req:props.id.client-distinct]] A value produced for an instance created on the client (not hydrated) is distinct from every value produced for the instances of the server render being hydrated, and from every other client-produced value.

## Runtime semantics: server {#sec-props-id-server}

- [[req:props.id.server-unique]] During one server render, each component instance that uses `$props.id()` receives a distinct string, and the server output contains the information needed to recover that string during hydration ([[ref:sec-hydration-markers]]).

If the `idPrefix` option of `render` is given, every such string starts with it; an `idPrefix` containing `--` is rejected with the runtime error `invalid_id_prefix` ([[ref:sec-api-render]], which owns that option). If the prefix contains U+0000 or U+000D, which the HTML parser replaces, the strings that hydration recovers from the parsed output ([[ref:props.id.hydration]]) are implementation-defined (Annex E).

The format of the strings, and of the information placed in the server output, is implementation-defined (Annex E).
