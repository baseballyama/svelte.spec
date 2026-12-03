---
id: sec-annex-d
title: "Annex D (informative): Formal models"
---

This annex describes two formal models of the core reactivity semantics of [[ref:sec-reactivity]] and [[ref:sec-derived-effects]]. They are informative: the normative definitions are the abstract operations of those chapters, and nothing in this annex adds a requirement. The models exist to check the specification itself: that its algorithms have the properties the prose claims for them (consistency, memoization, termination), and that they describe what the reference implementation does.

The two models complement each other:

- **D.1, Lean proofs** ([[ref:sec-annex-d-lean]]). A model of signals, deriveds, effects, the dependency graph and connection, Set, Get, IsDirty, UpdateDerived, Reconnect, RemoveReaction, the effect tree, RunEffect, teardowns and Flush in the [Lean 4](https://lean-lang.org/) proof assistant, in `formal/lean`, with machine-checked proofs of their main properties, among them that no update is lost, for every acyclic dependency graph and every reachable state. The proofs cover all programs, but the model abstracts over values and leaves out parts of the machine (nested flushes, several pending batches and async work, error boundaries, writable deriveds), and simplifies others (a static effect tree, owned effects as operations of their own), which the clause lists.
- **D.2, executable model** ([[ref:sec-annex-d-model]]). An executable reference model of the reactivity algorithms in JavaScript, in `formal/model`, that follows the same abstract operations step by step and is differentially tested against the reference runtime on generated programs. It covers more of the machine than the Lean model, and checks it against the reference implementation, but only on the programs it tests.

Each model names, next to each of its definitions, the clause ids of the operations it models, so that a change to an algorithm in the body of this document can be traced to the parts of the models that must change with it.

A third part, **D.3** ([[ref:sec-annex-d-core]]), describes the Lean models of the language beyond reactivity (syntax, static semantics, client and server rendering, styling, legacy mode, custom renderers and custom elements, asynchronous reactivity, and, still as a placeholder, the standard library), which share the abstract syntax and the JavaScript oracles of the library `SvelteCore`. The Lean project is organized as follows:

| Lean library | Models | Clause |
|---|---|---|
| `SvelteReactivity` | the reactivity machine of [[ref:sec-reactivity]], with proofs | [[ref:sec-annex-d-lean]] |
| `SvelteCore` | source positions, JavaScript fragments and oracles, the abstract syntax of components | [[ref:sec-annex-d-core]] |
| `SvelteSyntax` | the grammar notation and Match, the grammar of this document and its well-formedness, with proofs (`svelte-model parse`) | [[ref:sec-annex-d-syntax]] |
| `SvelteStatic` | scoping, mode determination, early errors and warnings, with proofs (`svelte-model check`) | [[ref:sec-annex-d-static]] |
| `SvelteRender` | client rendering (`svelte-model render`), with proofs | [[ref:sec-annex-d-render]] |
| `SvelteSSR` | server rendering and hydration (`svelte-model ssr`, `svelte-model hydrate`), with proofs | [[ref:sec-annex-d-ssr]] |
| `SvelteAsync` | batches and their views, async expressions, commits, `$effect.pending()` and `fork()` of [[ref:sec-async]], with proofs (`svelte-model async`) | [[ref:sec-annex-d-async]] |
| `SvelteStyle` | selector matching, the selector analysis and pruning, and effective selectors of style sheets ([[ref:sec-styling]]), with proofs (`svelte-model css`) | [[ref:sec-annex-d-style]] |
| `SvelteStdlib` | the standard library ([[ref:sec-stdlib-reactivity]], [[ref:sec-stdlib-motion]]); placeholder | |
| `SvelteLegacy` | legacy mode ([[ref:sec-annex-b-legacy]]): reactive statements, legacy state, props, `on:` directives, component events and slots, with proofs (`svelte-model legacy-reactive`, `svelte-model legacy-on`) | [[ref:sec-annex-d-legacy]] |
| `SvelteElements` | custom renderers ([[ref:sec-custom-renderers]]) and custom element hosts ([[ref:sec-custom-elements]]), with proofs (`svelte-model elements`) | [[ref:sec-annex-d-elements]] |
