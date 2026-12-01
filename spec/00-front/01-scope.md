---
id: sec-scope
title: Scope
---

This document defines **Svelte 5**: the language accepted by version 5 of the Svelte compiler and the behavior of the runtime that the compiled code uses. Earlier major versions of Svelte are not specified. Behavior that Svelte 5 retains from Svelte 3 and 4 for compatibility (legacy mode) is part of Svelte 5 and is specified in Annex B ([[ref:sec-annex-b-legacy]]), in the way ECMA-262 specifies additional features for web browsers in its Annex B.

## Subject matter {#sec-scope-subject-matter}

The following are in scope:

1. The **source text** of a component (a `.svelte` file) and of a Svelte module (a `.svelte.js` or `.svelte.ts` file): which source texts are accepted, which are rejected and with which compile error code, and which compile warning codes are emitted.
2. The **compile options** that change the meaning of a component or module: `filename` (observable as the argument `{ filename }` of the function forms of `runes`, `customElement`, `css` and `experimental.customRenderer`), `generate` (including `generate: false`, which analyzes the source text and reports its compile errors and warnings without producing output), `dev`, `runes`, `namespace`, `css`, `customElement`, `preserveWhitespace`, `preserveComments`, `discloseVersion`, `accessors`, `immutable`, `compatibility`, `warningFilter`, `fragments`, `hmr` (only insofar as it changes observable behavior), and the `experimental` options. Options whose only effect is on the generated text or on the abstract syntax tree returned by the compiler (for example `cssHash`, `outputFilename`, `sourcemap`, `rootDir`, `modernAst`) are implementation-defined in their effect ([[ref:sec-observable-behavior]]). The accepted values of every compile option, including the deprecated aliases `'dom'` and `'ssr'` of `generate`, are specified by [[ref:sec-compile-options]].
3. The **client runtime semantics** of compiled components and modules: the DOM they create and update, and the order and timing of their side effects.
4. The **server runtime semantics**: the HTML produced by server rendering, and the behavior of `render` from `svelte/server`.
5. **Hydration**: how a client component takes over DOM produced by server rendering.
6. The **public runtime modules** of the `svelte` package: `svelte`, `svelte/server`, `svelte/store`, `svelte/reactivity`, `svelte/reactivity/window`, `svelte/motion`, `svelte/transition`, `svelte/animate`, `svelte/easing`, `svelte/events`, `svelte/attachments`, `svelte/legacy` (Annex B) and `svelte/renderer` (the custom renderers profile).
7. The **diagnostic codes**: compile error codes, compile warning codes, runtime error codes and runtime warning codes ([[ref:sec-diagnostic-codes]]).

## Outside the scope of this document {#sec-scope-out-of-scope}

The following are not specified:

- The generated JavaScript and CSS text, its module structure, and the private runtime modules it imports (`svelte/internal` and its subpaths). Only the observable behavior of the generated code is specified.
- The abstract syntax tree returned by `parse` and `parseCss` of `svelte/compiler`, the functions `preprocess`, `migrate`, `print` and `walk` of `svelte/compiler`, and its export `VERSION` (a string that identifies the version of the implementation). This document uses abstract syntax only as a device for stating static and runtime semantics ([[ref:sec-grammar-notation-abstract-syntax]]).
- Type declarations (for example the type-only modules `svelte/elements` and `svelte/action`), type checking of TypeScript in components, and editor tooling.
- Build tool integration, preprocessors, module resolution of imports, and application frameworks built on Svelte.
- The wording of diagnostic messages, source maps, and every other aspect listed in Annex E (for the front matter, [[ref:sec-annex-e-00-front]]).

## Runes mode, legacy mode and profiles {#sec-scope-modes}

Every component is compiled either in **runes mode** or in **legacy mode** ([[ref:sec-terms-and-definitions]]). The body of this document specifies runes mode and every feature that behaves the same in both modes. Features that exist only in legacy mode (`export let`, `$:` statements, `$$props`, `on:` directives, slots, `createEventDispatcher`, `svelte/legacy`, and the like) are specified in Annex B.

Some features are specified as **optional**: an implementation may conform without them. Each optional feature belongs to a conformance profile ([[ref:sec-conformance-profiles]]). In particular, the features enabled by the `experimental` compile options (`experimental.async` and `experimental.customRenderer`) are normative but optional: their profiles are the **experimental-async** and **custom-renderers** profiles. Because they are experimental in the reference implementation, a later edition of this document may change them without the deprecation that applies to the other profiles.
