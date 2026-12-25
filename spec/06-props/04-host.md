---
id: sec-host-rune
title: The `$host` rune
---

## Syntax {#sec-host-rune-syntax}

`$host()` evaluates to the host element of a component compiled as a custom element ([[ref:sec-custom-elements]]):

```svelte
<svelte:options customElement="my-stepper" />

<script>
	function dispatch(type) {
		$host().dispatchEvent(new CustomEvent(type));
	}
</script>
```

## Static semantics: early errors {#sec-host-rune-early-errors}

- [[req:host.early.placement]] It is a compile error with code `host_invalid_placement` if a `$host()` call occurs in a module (a `.svelte.js` or `.svelte.ts` file), in the module script of a component, or in a component that is not compiled as a custom element. A component is compiled as a custom element when the `customElement` compile option is `true` or its `svelte:options` element has a `customElement` attribute whose value is not `null` ([[ref:sec-svelte-options-custom-element]], [[ref:ce.compile.null]]). Within such a component, `$host()` MAY appear anywhere in the instance script and in template expressions.
- [[req:host.early.arguments]] It is a compile error with code `rune_invalid_arguments` if a `$host` call has an argument (this check precedes the placement check), and with code `rune_invalid_spread` if an argument is a `SpreadElement`.

## Runtime semantics {#sec-host-rune-runtime}

- [[req:host.value]] When the component instance was created by the custom element wrapper ([[ref:sec-custom-element-lifecycle]]), `$host()` returns that custom element (whether or not it has a shadow root), at any time during the instance's life, including while its instance script runs.
- [[req:host.not-custom-element]] When a component compiled as a custom element is instantiated as a regular component (with `mount`, `hydrate`, or as a child component), `$host()` returns undefined. During server rendering, `$host()` returns undefined.

> NOTE: In the reference implementation, in production mode, `$host()` in a component that has no other use of its props object (no `$props()`, and nothing that requires a component context or otherwise needs the props) compiles to a read of `$$props.$$host` in a component function that has no `$$props` parameter, and throws a `ReferenceError` when evaluated. `$host` does not request the parameter (`should_inject_props` in `transform-client.js` omits it; present at svelte 5.59.2 and unchanged on main at b3d8f3e68). This is a defect: sveltejs/svelte#12771 reported the same `ReferenceError: $$props is not defined` for another cause, and was fixed by sveltejs/svelte#12775 (c32a91891). This specification requires the behavior above in all cases.
