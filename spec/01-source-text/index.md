---
id: sec-source-text
title: Source text and component structure
---

This chapter defines the two kinds of compilation unit of Svelte 5, components and Svelte modules; how their source text is prepared before it is parsed; the top-level structure of a component (its scripts, its style sheet and its template); the `<svelte:options>` element; the compile options that change the meaning of a component or module; and the algorithm that decides whether a component is compiled in runes mode or in legacy mode.

A **compilation unit** is one of:

- a **component**: a source text given to the component entry point of the compiler (`compile` of `svelte/compiler` in the reference implementation). By convention its file name ends in `.svelte`. Its goal symbol is `Component` ([[ref:sec-component-structure]]).
- a **Svelte module**: a source text given to the module entry point of the compiler (`compileModule` in the reference implementation). By convention its file name ends in `.svelte.js` or `.svelte.ts`. It is an ECMAScript *Module* in which runes may be used ([[ref:sec-svelte-modules]]).

Whether a source text is compiled as a component or as a Svelte module is decided by the entry point it is given to, not by its file name. The `filename` compile option does not change how the source text is parsed.

> NOTE: Build tools choose the entry point from the file name. A file named `.svelte.js` that is given to the component entry point is parsed as a component, and a `.svelte` file given to the module entry point is parsed as JavaScript.

Compiling a compilation unit for a **target** (`client` or `server`, selected by the `generate` compile option, [[ref:sec-compile-options]]) produces a JavaScript module. For a component, that module's default export is the component ([[ref:sec-component-interface]]).

The clauses of this chapter are:

- [[ref:sec-source-text-processing]]: encoding, preprocessing, and the TypeScript parameter.
- [[ref:sec-component-structure]]: the `Component` goal symbol, the `script` and `style` elements.
- [[ref:sec-script-content]]: the content of a component's scripts as ECMAScript module code: imports, exports, top-level `await`.
- [[ref:sec-component-interface]]: the JavaScript module that a component compiles to.
- [[ref:sec-svelte-options]]: the `<svelte:options>` element.
- [[ref:sec-compile-options]]: compile options and their validation.
- [[ref:sec-mode-determination]]: runes mode and legacy mode.
- [[ref:sec-svelte-modules]]: `.svelte.js` and `.svelte.ts` modules.
