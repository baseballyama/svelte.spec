---
id: sec-svelte-modules
title: Svelte modules
---

A **Svelte module** is a JavaScript module in which runes may be used ([[ref:sec-term-svelte-module]]). Svelte modules are conventionally named `*.svelte.js`, or `*.svelte.ts` for TypeScript. They have no template, no style sheet and no `<svelte:options>`; they are always in runes mode.

## Syntax {#sec-svelte-modules-syntax}

The source text of a Svelte module, after removal of a leading U+FEFF ([[ref:sec-source-preprocessing]]), is parsed as an ECMAScript *Module* (ECMA-262 [16.2](https://tc39.es/ecma262/#sec-modules)) with [TS] false. All ECMAScript early errors apply, including the one for an `export { x }` that names an undeclared binding.

- [[req:source.module.javascript]] The source text of a Svelte module MUST be parsed as an ECMAScript *Module*; a source text that is not a well-formed *Module* (for example one containing markup, or an `export { x }` of an undeclared `x`) is rejected with code `js_parse_error`.
- [[req:source.module.no-typescript]] The module entry point of the compiler MUST NOT accept TypeScript syntax: type annotations in its input are a syntax error with code `js_parse_error`.

> NOTE: A `.svelte.ts` file is compiled by first removing its TypeScript syntax (as a TypeScript compiler or a type stripper does) and then compiling the resulting JavaScript as a Svelte module. Only erasable TypeScript syntax can be removed this way; how a tool removes it is outside the scope of this document.

## Static semantics {#sec-svelte-modules-static-semantics}

- [[req:source.module.runes]] A Svelte module MUST be compiled in runes mode: rune names refer to runes, whatever compile options are given.

The `runes` compile option and the other component-only options, including the removed option names, are accepted and have no effect on a Svelte module ([[ref:sec-validatecompileoptions]]).
- [[req:source.module.top-level-await]] `await` at the top level of a Svelte module MUST be accepted without the `experimental.async` option; it has the semantics of top-level `await` in ECMAScript module code.
- [[req:source.module.default-export]] A Svelte module MAY have a default export.
- [[req:source.module.dollar-global]] A reference to a `$`-prefixed name that is not a rune, whose second character is not `$`, and whose name without the `$` is not declared at the top level of the module (for example `$foo`) is a reference to a global variable, as in ECMAScript; it is not a store subscription and not an error.
- [[req:source.module.labeled-dollar]] A statement labeled `$` (`$: x = y`) in a Svelte module is an ordinary ECMAScript labeled statement: it is evaluated once, in order, like any other statement.

## Static semantics: early errors {#sec-svelte-modules-early-errors}

- [[req:source.module.state-invalid-export]] It is a compile error with code `state_invalid_export` if a Svelte module exports (with an exported variable declaration, an export specifier without a `from` clause, or `export default` of an identifier) a binding created by `$state` or `$state.raw` that is reassigned anywhere in the module. Whether a binding that is assigned only by the head of a `for`-`in` or `for`-`of` statement counts as reassigned is implementation-defined ([[ref:sec-annex-e-04-state]]).
- [[req:source.module.derived-invalid-export]] It is a compile error with code `derived_invalid_export` if a Svelte module exports (with an exported variable declaration, an export specifier without a `from` clause, or `export default` of an identifier) a binding that is a derived ([[ref:sec-derived]]). An export specifier with a `from` clause is not checked against the bindings of the module ([[ref:source.export.reexport-not-local]]).
- [[req:source.module.state-export-ok]] Exporting a binding created by `$state` that is never reassigned (its properties may be assigned) is not an error.
- [[req:source.module.store-subscription]] It is a compile error with code `store_invalid_subscription_module` if a Svelte module contains a reference `$s` where `s` is a binding declared at the top level of the module and `$s` is not a rune name. Store subscriptions exist only in components ([[ref:sec-store-subscriptions]]). A reference `$s` where `s` is declared only in a nested scope (for example inside a function) is not an error; it is a reference to a global variable ([[ref:source.module.dollar-global]]). A reference to a rune name (for example `$state(0)`) is a rune even when the module declares a binding named `state`.
- [[req:source.module.dollar-dollar]] It is a compile error with code `global_reference_invalid` if a Svelte module contains a free reference to the name `$` or to a name that begins with `$$`, other than `$$props`, `$$restProps` and `$$slots`.
- [[req:source.module.internal-import]] The early errors `import_svelte_internal_forbidden` and `runes_mode_invalid_import` ([[ref:sec-script-imports-early-errors]]) apply to Svelte modules.

The rules for the placement and arguments of each rune in a Svelte module (for example that `$props()` may only appear in a component) are specified with the runes ([[ref:sec-state]], [[ref:sec-props-rune]]).

## Runtime semantics {#sec-svelte-modules-runtime}

- [[req:source.module.evaluation]] The JavaScript module produced from a Svelte module MUST have the exports of the source module, with the semantics of ECMAScript module evaluation, in which each rune has the meaning this document defines ([[ref:sec-state]], [[ref:sec-derived]], [[ref:sec-effects]]). Its top-level statements are evaluated once, when the module is evaluated.
- [[req:source.module.state-sharing]] A `$state` binding declared at the top level of a Svelte module is a single source shared by every importer: an exported deeply reactive object created with `$state` and mutated through one importer is observed, reactively, by components that import it.
