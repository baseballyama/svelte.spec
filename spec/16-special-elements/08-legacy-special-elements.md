---
id: sec-special-elements-legacy
title: Syntax of svelte:component, svelte:self and svelte:fragment
---

## Syntax {#sec-special-elements-legacy-syntax}

```grammar
SvelteComponent ::= &("<svelte:component" ElementNameEnd) SpecialElementTag
SvelteSelf ::= &("<svelte:self" ElementNameEnd) SpecialElementTag
SvelteFragment ::= &("<svelte:fragment" ElementNameEnd) SpecialElementTag
```

These three special elements have the general syntax of special elements ([[ref:sec-special-elements-syntax]]). Their semantics, including their early errors and warnings, are specified in Annex B ([[ref:sec-annex-b-legacy]]):

- `<svelte:component this={expression}>` renders the component that is the value of the expression. Its start tag must have an attribute named `this` (otherwise the compile error `svelte_component_missing_this`), whose value is a single expression (otherwise `svelte_component_invalid_this`). In runes mode it is deprecated (warning `svelte_component_deprecated`).
- `<svelte:self>` renders the component that contains it, recursively. It must be inside an if block, an each block, a snippet block or the content of a component (otherwise `svelte_self_invalid_placement`). In runes mode it is deprecated (warning `svelte_self_deprecated`).
- `<svelte:fragment>` groups content passed to a named slot of a component. It must be a direct child of a component or `svelte:component` (otherwise `svelte_fragment_invalid_placement`), and its only attributes may be `slot` and `let:` directives (otherwise `svelte_fragment_invalid_attribute`).

These elements may appear in runes mode and in legacy mode.

- [[req:svelte-element.legacy-syntax]] An implementation MUST accept `svelte:component`, `svelte:self` and `svelte:fragment` elements written with the syntax of `SpecialElementTag`, subject to the early errors of Annex B.
