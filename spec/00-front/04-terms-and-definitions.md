---
id: sec-terms-and-definitions
title: Terms and definitions
---

For the purposes of this document, the following terms and definitions apply. Terms defined by ECMA-262, HTML, DOM and CSS ([[ref:sec-normative-references]]) have the meaning given there unless defined below. Each term is defined precisely in the clause referenced from its definition; the definitions here are a guide to the vocabulary.

## Source text and compilation {#sec-terms-source}

### source text {#sec-term-source-text}

The sequence of Unicode code points of a component or Svelte module, as given to the compiler ([[ref:sec-source-text]]). Positions in source text are code point offsets ([[ref:sec-grammar-notation-semantics]]).

### component {#sec-term-component}

The unit of compilation written in a `.svelte` file: a source text matched by the goal symbol `Component`, consisting of at most one instance script, at most one module script, at most one style sheet and a template. Compiling a component for a target produces a JavaScript module whose default export is the component, a function that the runtime uses to create component instances.

### instance script {#sec-term-instance-script}

The top-level `script` element of a component that has neither a `module` attribute nor `context="module"`, whose code runs once for each component instance when the instance is created ([[ref:sec-component-structure]]).

### module script {#sec-term-module-script}

The top-level `script` element of a component with the `module` attribute (or the legacy `context="module"`), whose code runs once, when the compiled JavaScript module is evaluated, and whose exports are exports of that module ([[ref:sec-component-structure]]).

### Svelte module {#sec-term-svelte-module}

A JavaScript (`.svelte.js`) or TypeScript (`.svelte.ts`) module in which runes may be used. A Svelte module is always in runes mode.

### component instance {#sec-term-component-instance}

The result of instantiating a component with props at a location of the DOM (client) or in a server rendering. Each instance has its own state, its own component context, and an effect tree rooted at its root effect.

### template {#sec-term-template}

The part of a component outside its top-level `script` and `style` elements: the root fragment of the component ([[ref:sec-markup]]).

### fragment {#sec-term-fragment}

An ordered sequence of nodes: the content of the template, of an element, of a block branch, of a snippet, or of a component's children. At runtime a fragment is rendered to an ordered sequence of DOM nodes.

### node {#sec-term-node}

One item of a fragment: a text, a comment, an expression tag, a block, a special tag, or an element.

### element {#sec-term-element}

A node written with a start tag. An element is a **regular element** (an HTML, SVG or MathML element), a **component element** (an instance of another component, for example `<Button>` or `<ui.Button>`), or a **special element** (a `svelte:` element such as `<svelte:window>` or `<svelte:boundary>`, [[ref:sec-special-elements]]).

### tag {#sec-term-tag}

A construct delimited by `{` and `}` in a fragment or attribute value. An **expression tag** `{expression}` inserts the value of an expression. A **block tag** opens (`{#...}`), continues (`{:...}`) or closes (`{/...}`) a block. A **special tag** (`{@html ...}`, `{@render ...}`, `{@const ...}`, `{@debug ...}`) is a node of a fragment whose meaning is defined by its keyword. A **declaration tag** declares template-local variables ([[ref:sec-template-tags]]). An **attachment tag** `{@attach ...}` is not a node: it appears only among the attributes of a start tag ([[ref:sec-term-attachment]]).

### block {#sec-term-block}

A control-flow construct of the template: `{#if}`, `{#each}`, `{#await}`, `{#key}` ([[ref:sec-control-flow]]), and the snippet block `{#snippet}`. A block has one or more **branches**, each with a fragment.

### snippet {#sec-term-snippet}

A reusable fragment with parameters, declared with `{#snippet name(params)}` or passed implicitly as the `children` of a component, and rendered with `{@render}` ([[ref:sec-template-tags]]).

### attribute {#sec-term-attribute}

A name–value pair in a start tag. Its value is absent, a text, an expression tag, or a sequence of texts and expression tags.

### directive {#sec-term-directive}

An attribute-like construct of the form `kind:name` (for example `bind:value`, `class:active`, `style:color`, `use:action`, `transition:fade`, `in:`, `out:`, `animate:`), or the legacy `on:` and `let:` directives, whose meaning is defined by this document rather than by HTML ([[ref:sec-element-directives]]).

### attachment {#sec-term-attachment}

A function attached to an element with `{@attach ...}`, run in an effect when the element is mounted ([[ref:sec-element-directives]]).

### rune {#sec-term-rune}

A compile-time construct written with ECMAScript call syntax whose callee is one of the reserved names `$state`, `$state.raw`, `$state.snapshot`, `$state.eager`, `$derived`, `$derived.by`, `$effect`, `$effect.pre`, `$effect.root`, `$effect.tracking`, `$effect.pending`, `$props`, `$props.id`, `$bindable`, `$inspect`, `$inspect.trace`, `$inspect().with` and `$host`. Runes are not values: they are recognized and translated by the compiler ([[ref:sec-state]]).

### runes mode {#sec-term-runes-mode}

The mode in which a component's script and template have the semantics of the body of this document. Whether a component is in runes mode is determined in this order ([[ref:sec-determinecomponentmode]]): if `<svelte:options>` has a `runes` attribute, its value decides; otherwise, if the `runes` compile option is set, it decides; otherwise the component is in runes mode if it refers to a rune or uses `await` at the top level of its instance script or in its template. For example, a component with `<svelte:options runes={false} />` is in legacy mode even when compiled with `runes: true`. Svelte modules are always in runes mode.

### legacy mode {#sec-term-legacy-mode}

The mode of a component that is not in runes mode. Its semantics are specified in Annex B ([[ref:sec-annex-b-legacy]]).

## Reactivity {#sec-terms-reactivity}

The following terms are defined precisely by [[ref:sec-reactivity]].

### signal {#sec-term-signal}

A reactive value cell: a source or a derived. Reading a signal while a reaction is running records a dependency of the reaction on the signal.

### source {#sec-term-source}

A signal whose value is set explicitly (created by `CreateSource`). Variables and properties declared with `$state` are backed by sources.

### derived {#sec-term-derived}

A signal whose value is computed by a function from other signals (created by `CreateDerived`), recomputed lazily when one of its dependencies has changed. Declared with `$derived` and `$derived.by`.

### effect {#sec-term-effect}

A reaction that runs a function for its side effects and re-runs when one of its dependencies changes (created by `CreateEffect`). Effects form a tree: every effect except a root effect has a parent effect, and destroying an effect destroys its descendants. Effect kinds are `user`, `pre`, `render`, `block`, `branch` and `root`.

### teardown function {#sec-term-teardown-function}

A function returned by an effect function (or by an action or attachment), which the runtime calls before the effect runs again and when the effect is destroyed ([[ref:sec-reactivity-teardown]]).

### fork {#sec-term-fork}

A batch created by `fork(fn)` whose state changes are applied speculatively, without being committed to the DOM, until the fork is committed or discarded (experimental-async profile, [[ref:sec-async-fork]]).

### reaction {#sec-term-reaction}

A derived or an effect: a computation that has dependencies.

### dependency {#sec-term-dependency}

A signal read by a reaction during its most recent execution, other than reads made untracked (`untrack`).

### batch {#sec-term-batch}

A set of state changes that are applied and flushed together ([[ref:sec-reactivity]]).

### flush {#sec-term-flush}

The process of running the effects scheduled by a batch until none remain. `flushSync()` performs a flush synchronously; otherwise a flush happens in a microtask after a change (the **microtask flush**).

### state proxy {#sec-term-state-proxy}

The deeply reactive proxy created by `$state` for a plain object or array (`CreateStateProxy`).

### component context {#sec-term-component-context}

The per-instance record that holds the context map (`setContext` / `getContext`) and lifecycle callbacks of a component instance while it is being initialized ([[ref:sec-components]]).

## Rendering {#sec-terms-rendering}

### mount {#sec-term-mount}

To instantiate a component on the client, creating its DOM in a target element (`mount`), or as a child of another component.

### unmount {#sec-term-unmount}

To destroy a component instance: destroy its effects, run teardown functions, and remove its DOM nodes (`unmount`).

### server rendering {#sec-term-server-rendering}

Producing the HTML of a component instance as text, with `render` from `svelte/server`, from code compiled with `generate: 'server'` ([[ref:sec-ssr-hydration]]).

### hydration {#sec-term-hydration}

Instantiating a component on the client over DOM that was produced from the HTML of a server rendering of the same component, reusing the existing DOM nodes instead of creating new ones (`hydrate`, [[ref:sec-ssr-hydration]]).

### hydration mismatch {#sec-term-hydration-mismatch}

A difference between the DOM found during hydration and the DOM the client would have created. How an implementation recovers is specified by [[ref:sec-ssr-hydration]].

### error boundary {#sec-term-error-boundary}

A `<svelte:boundary>` element: it catches errors thrown while its content is rendered or updated, and shows its `failed` snippet or calls its `onerror` handler instead of letting them propagate ([[ref:sec-svelte-boundary]]).

### custom renderer {#sec-term-custom-renderer}

An object that implements the renderer interface of `svelte/renderer`, selected with the `experimental.customRenderer` compile option or `<svelte:options customRenderer>`, through which a component creates and updates a tree of nodes other than the DOM (custom-renderers profile, [[ref:sec-custom-renderers]]).

### custom element {#sec-term-custom-element}

A component compiled with the `customElement` option, which can be registered as an HTML custom element ([[ref:sec-custom-elements]]).

### scoped style {#sec-term-scoped-style}

A rule of a component's style sheet whose selectors apply only to elements of that component ([[ref:sec-styling]]).

## Conformance and diagnostics {#sec-terms-conformance}

### development mode {#sec-term-development-mode}

Compilation with the `dev` option set to `true`, and execution of the resulting code. **Production mode** is compilation with `dev` set to `false` (the default).

### compile error {#sec-term-compile-error}

The rejection of a source text by the compiler, identified by a code ([[ref:sec-diagnostic-codes]]). A compile error is either a **syntax error** (the source text is not matched by the grammar) or an **early error** (the source text is matched but violates a static semantic rule).

### compile warning {#sec-term-compile-warning}

A diagnostic reported by the compiler for an accepted source text, identified by a code.

### runtime error {#sec-term-runtime-error}

An exception thrown (or reported to an error boundary) by the runtime or by compiled code, identified by a code.

### runtime warning {#sec-term-runtime-warning}

A diagnostic emitted by the runtime or by compiled code with `console.warn`, identified by a code.

### observable behavior {#sec-term-observable-behavior}

The behavior that this document specifies and that the conformance suite checks ([[ref:sec-observable-behavior]]).

### implementation-defined {#sec-term-implementation-defined}

Behavior that a conforming implementation may choose freely, within the constraints stated by this document. Every implementation-defined aspect is listed in Annex E.

### undefined behavior {#sec-term-undefined-behavior}

Behavior for a use that this document declares unsupported: it places no requirement at all on what happens, not even that the implementation stays usable afterwards ([[ref:sec-undefined-behavior]]).

### profile {#sec-term-profile}

A named set of features for which conformance can be claimed separately ([[ref:sec-conformance-profiles]]).

### conformance level {#sec-term-conformance-level}

One of **language**, **diagnostic** and **reference**: how much of what this document requires an implementation conforms to. Each level includes the one before it. Language conformance covers syntax, the rejection of source texts and runtime semantics; diagnostic conformance adds the codes of diagnostics and the conditions and counts of warnings; reference compatibility adds the requirements that are needed only to match the reference implementation exactly ([[ref:sec-conformance-levels]]).

### reference implementation {#sec-term-reference-implementation}

The npm package `svelte` at the version pinned for this edition, against which this document and the conformance suite are checked.

### white space {#sec-term-white-space}

The code points matched by the nonterminal `_` of [[ref:sec-white-space]]: the ECMAScript WhiteSpace and LineTerminator code points.
