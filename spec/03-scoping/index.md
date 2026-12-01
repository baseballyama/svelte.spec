---
id: sec-scoping
title: Scoping, bindings, expressions, stores and TypeScript
---

This chapter defines how names are declared and resolved in a component and in a `.svelte.js` module, which names are reserved, what expressions the template may contain and which of them may assign, how a `$`-prefixed reference subscribes to a store, and how TypeScript syntax is accepted and erased.

The chapter is organized as follows:

- [[ref:sec-scopes]] defines the scopes of a component, the bindings they contain, duplicate declarations, and identifier resolution.
- [[ref:sec-dollar-prefix]] defines the names reserved by the `$` prefix.
- [[ref:sec-template-expressions]] defines the expressions that the template may contain and the environment in which they are evaluated.
- [[ref:sec-assignments]] defines which assignment targets are permitted.
- [[ref:sec-store-subscriptions]] defines store subscriptions (`$name`).
- [[ref:sec-typescript]] defines `lang="ts"`.

Runes (`$state`, `$derived`, `$props`, ...) are defined by [[ref:sec-state]], [[ref:sec-derived]], [[ref:sec-effects]] and [[ref:sec-props-rune]]. This chapter only defines how a reference to a rune name is told apart from a reference to a store subscription. The scoping of legacy reactive declarations (`$:`) is defined by [[ref:sec-legacy-reactive-declarations]] in Annex B.

## Terminology {#sec-scoping-terminology}

The following terms are used throughout this chapter.

- A **component** is a `.svelte` source text compiled with `compile`. A **module** is a `.svelte.js` source text compiled with `compileModule` (see [[ref:sec-source-text]]).
- The **module script** is the content of the `script` element with the `module` attribute (or `context="module"`); the **instance script** is the content of the other top-level `script` element (see [[ref:sec-script-element]]). Either may be absent.
- The **template** is the root fragment of a component (see [[ref:sec-fragments]]).
- A **rune name** is one of the names listed in [[ref:sec-runes]] (for example `$state`, `$state.raw`, `$derived`, `$effect`, `$props`, `$bindable`, `$inspect`, `$host`). For the purposes of this chapter only the first segment matters: an identifier is a rune name if it is one of `$state`, `$derived`, `$effect`, `$props`, `$bindable`, `$inspect` or `$host`.
- **Runes mode** and **legacy mode** are defined by [[ref:sec-mode-determination]]. The **runes option** is the value of the `runes` compile option or of the `runes` attribute of `svelte:options`, if any.
- An **early error** is a compile error: the compiler MUST reject the source text with the stated code (see [[ref:sec-conformance]]).
