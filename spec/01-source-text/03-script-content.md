---
id: sec-script-content
title: Script content
---

The content of the instance script and of the module script of a component ([[ref:sec-component-structure]]) is ECMAScript module code: it is parsed with the *Module* goal symbol ([[ref:sec-external-nonterminals]]), it is strict mode code, and `import` and `export` declarations are permitted at its top level. When [TS] is true ([[ref:sec-typescript-parameter]]) it may also contain TypeScript syntax; type annotations, type-only declarations and other erasable TypeScript syntax have no runtime semantics, and the TypeScript features that are not erasable are early errors ([[ref:sec-typescript]]).

- [[req:source.script.module-goal]] The content of the instance script and of the module script MUST be parsed with the ECMAScript *Module* goal symbol: `import.meta` is permitted (also in the expressions of the template, which belong to the same module), and the code is strict mode code, so that, for example, a `with` statement is a syntax error with code `js_parse_error` ([[ref:source.script.js-parse-error]]).

Within this ECMAScript code, identifiers beginning with `$` have the meaning given by runes ([[ref:sec-state]]) and store subscriptions ([[ref:sec-store-subscriptions]]), and declaring such identifiers is restricted ([[ref:sec-scoping]]). This clause specifies the rules that depend on the code being a component script rather than an ordinary module: imports, exports and top-level `await`.

## Supplemental syntax {#sec-script-content-supplemental-syntax}

- [[req:source.script.export-undeclared]] The ECMAScript early error for an `export { x }` declaration without a `from` clause whose local name *x* is not declared in the module (ECMA-262 [16.2.1.1](https://tc39.es/ecma262/#sec-module-semantics-static-semantics-early-errors), "ExportedBindings ... not declared") MUST NOT apply to the instance script or the module script of a component. In the instance script such a name is resolved in the scope of the instance script, which encloses the bindings of the module script ([[ref:sec-scoping]]); in the module script, the early error `export_undefined` below applies instead.

## Static semantics: early errors {#sec-script-content-early-errors}

### Imports {#sec-script-imports-early-errors}

- [[req:source.import.internal-forbidden]] In a component in runes mode ([[ref:sec-mode-determination]]), it is a compile error with code `import_svelte_internal_forbidden` if the instance script or the module script contains an `import` declaration whose module specifier begins with `svelte/internal`. The same rule applies to Svelte modules ([[ref:sec-svelte-modules]]).
- [[req:source.import.internal-legacy]] In a component in legacy mode, an `import` declaration whose module specifier begins with `svelte/internal` is not an early error. What it imports is implementation-defined (Annex E).
- [[req:source.import.before-after-update]] In a component in runes mode, and in a Svelte module, it is a compile error with code `runes_mode_invalid_import` if an `import` declaration whose module specifier is `svelte` has an import specifier whose imported name is `beforeUpdate` or `afterUpdate` written as an identifier, whatever its local name. An imported name written as a string literal (`import { "beforeUpdate" as b } from 'svelte'`) MUST NOT be rejected by this rule.

> NOTE: Only static `import` declarations are checked. A dynamic `import()` of `svelte/internal/...`, or a namespace import `import * as svelte from 'svelte'` followed by `svelte.beforeUpdate`, or a string-literal imported name, is not an early error; `svelte/internal` is not a public module and `beforeUpdate` is a legacy API (Annex B). However they are imported, `beforeUpdate` and `afterUpdate` throw when they are called during the initialization of a component in runes mode ([[ref:lifecycle.legacy-only]]). For the string-literal form, a Svelte maintainer decided that this is intended: the runtime error is enough, and no compile error is required ([[ref:sec-annex-f-intended]]).

### Exports {#sec-script-exports-early-errors}

The **default export** of the JavaScript module produced from a component is the component itself ([[ref:sec-component-interface]]). Therefore:

- [[req:source.export.default-declaration]] It is a compile error with code `module_illegal_default_export` if the instance script or the module script contains an `export default` declaration.
- [[req:source.export.default-specifier]] It is a compile error with code `module_illegal_default_export` if the instance script or the module script contains an `export { ... }` declaration (with or without a `from` clause) one of whose export specifiers has the exported name `default`, written as an identifier or as a string literal.
- [[req:source.export.star-as-default]] It is a compile error with code `module_illegal_default_export` if the instance script or the module script contains an `export * as default from ...` declaration.

> NOTE: The reference implementation does not reject `export * as default from '...'` in a component script. In the module script it generates a JavaScript module with two default exports, which is an ECMAScript early error; in the instance script it drops the declaration. This document requires the compile error. Evidence that this is unintended: sveltejs/svelte#14368 (commit 4dfa0e31f) states that a default export from any part of a component is "never ok", and sveltejs/svelte#16447 (commit 63cbe2108) fixed the same omission for `export { foo as default }`; neither covers `ExportAllDeclaration`.

- [[req:source.export.let-runes]] In a component in runes mode, it is a compile error with code `legacy_export_invalid` if the instance script contains an exported `let` declaration (`export let x`). Props are declared with `$props()` ([[ref:sec-props-rune]]); in legacy mode `export let` declares a prop (Annex B).
- [[req:source.export.derived]] It is a compile error with code `derived_invalid_export` if an exported variable declaration (`export const`, `export let` or `export var`) in the instance script or in the module script declares a binding that is a derived ([[ref:sec-derived]]).
- [[req:source.export.derived-module-specifier]] It is a compile error with code `derived_invalid_export` if an export specifier of the module script without a `from` clause (`export { d }` or `export { d as e }`) names a binding that is a derived.
- [[req:source.export.state-reassigned]] It is a compile error with code `state_invalid_export` if an exported variable declaration in the instance script or in the module script declares a binding created by `$state` or `$state.raw` ([[ref:sec-state]]) that is reassigned anywhere in the component.
- [[req:source.export.state-module-specifier]] It is a compile error with code `state_invalid_export` if an export specifier of the module script without a `from` clause names a binding created by `$state` or `$state.raw` that is reassigned anywhere in the component.
- [[req:source.export.reexport-not-local]] An export specifier with a `from` clause (`export { d } from './x.js'`) refers to an export of the other module, not to a binding of the script: it MUST NOT be rejected with `derived_invalid_export` or `state_invalid_export` because the script declares a derived, or a reassigned state, with the same name. The same holds in a Svelte module ([[ref:sec-svelte-modules-early-errors]]). The exported name of `export * as s from './x.js'` is not a reference to a binding of the script or module either, whatever name it is (for example `$s`).

> NOTE: The reference implementation takes the exported name of `export * as s from` for a reference. This is a defect ([[ref:sec-annex-f-namespace-export-reference]]).

> NOTE: The reference implementation checks the local name of every export specifier of the module script and of a Svelte module against the bindings of the script, including the specifiers of a declaration with a `from` clause, so it rejects `let d = $derived(1); export { d } from './x.js';`. The specifier does not refer to the local `d`; this document requires the code to be accepted. Evidence that this is unintended: the analogous check `export_undefined` also looked up specifiers with a `from` clause among the local bindings, and this was fixed as a bug in sveltejs/svelte#14620 (commit 38171f60e, for issue sveltejs/svelte#14618), which added a condition on the `from` clause to that check only. The `validate_export` check (added in sveltejs/svelte#10728, commit b1267b03b) is documented as checking that the exported name is not a derived or a reassigned state, which the re-exported binding is not.

- [[req:source.export.state-not-reassigned]] Exporting a binding created by `$state` that is only mutated (its properties are assigned) and never reassigned is not an error.
- [[req:source.export.undefined]] It is a compile error with code `export_undefined` if an export specifier of the module script without a `from` clause names no binding of the module scope (a top-level declaration of the module script, or an import declaration of either script, [[ref:scope.import-hoisting]]), unless the name is that of a snippet declared in the template, in which case the next rule applies.
- [[req:source.export.snippet]] An export specifier of the module script MAY name a snippet declared at the top level of the template whose name does not start with `$` ([[ref:scope.top-level-snippet-dollar]]) and that references only bindings of the module script, imports of either script and globals ([[ref:sec-snippet-block]]); the snippet is then a named export of the component's module. It is a compile error with code `snippet_invalid_export` if the export specifier names a snippet that does not meet these conditions.

> NOTE: An export specifier of the instance script is not checked against deriveds: `export { d }` where `d` is a derived declared in the instance script exports the current value of `d` as a property of the component's exports ([[ref:sec-component-interface]]).

### Top-level await {#sec-script-top-level-await-early-errors}

An `await` expression is **at the top level of the instance script** if it occurs in the instance script and is not contained in the body or parameters of a function (a function declaration, function expression, arrow function, method, getter, setter or class constructor). Top-level `await` in the instance script is a feature of the experimental-async profile ([[ref:sec-async]]).

- [[req:source.tla.instance-experimental]] It is a compile error with code `experimental_async` if an `await` expression is at the top level of the instance script and the `experimental.async` compile option is not `true`.
- [[req:source.tla.instance-legacy]] It is a compile error with code `legacy_await_invalid` if an `await` expression is at the top level of the instance script, the `experimental.async` compile option is `true`, and the component is in legacy mode. Given [[ref:sec-mode-determination]], a component with an `await` expression at the top level of its instance script is in legacy mode only when `runes` is explicitly `false`; a component whose only top-level `await` is a `for await` statement is also in legacy mode when it has no `runes` option and no free rune reference ([[ref:mode.for-await]]).
- [[req:source.tla.instance-allowed]] With `experimental.async` `true`, a component in runes mode MAY use `await` at the top level of its instance script ([[ref:sec-async]]).
- [[req:source.tla.for-await]] A `for await` statement at the top level of the instance script is subject to the same two rules as an `await` expression. A `for await` statement inside a function of the instance script, or at the top level of the module script, is not.
- [[req:source.tla.module-script]] An `await` expression at the top level of the module script MUST be accepted, in either mode and without `experimental.async`. It has the semantics of top-level `await` in ECMAScript module code: evaluation of the component's JavaScript module waits for it. It does not affect mode determination.

> NOTE: The reference implementation accepts `for await` at the top level of the instance script without `experimental.async` and generates a component function containing `for await`, which is not a valid JavaScript program. This document requires the `experimental_async` error. Evidence that this is unintended: no JavaScript engine accepts the output, and in the review of sveltejs/svelte#16521 (commit b181c4548) a maintainer wrote that a `for await` at the top level of a component "won't compile" and that whether to support it is undecided. The same invalid program is generated with `experimental.async` `true`, in runes mode and in legacy mode (with `runes: false` or with no `runes` option), where this document requires `legacy_await_invalid`. The reference determines the mode as [[ref:mode.for-await]] requires. That the code is `experimental_async` is inferred from the documentation of that error.

The same conditions for `await` in template expressions and in `$derived` are specified in [[ref:sec-async]].

## Static semantics: the component's exports {#sec-script-content-exports}

### InstanceExports ( component ) {#sec-instanceexports}

The **instance exports** of a component in runes mode are the list of pairs (exported name, local binding) computed as follows. For components in legacy mode, see Annex B.

```algorithm
InstanceExports(component)
1. Let exports be a new empty List.
2. For each export declaration d at the top level of the instance script of component, in source order, do
   a. If d has a `from` clause, continue (see the NOTE below).
   b. If d is `export function f`, `export async function f`, `export function* f` or `export class C`, append (the declared name, its binding) to exports.
   c. If d is `export const ...`, append (n, the binding n) to exports for each bound name n of the declaration, in order.
   d. If d is `export { ... }`, then for each export specifier `x as n` (or `x`, where n is x) of d, append (n, the binding of x in the scope of the instance script) to exports.
3. Return exports.
```

- [[req:source.export.instance-var]] An `export var` declaration in the instance script of a component in runes mode is accepted. Whether it contributes to the instance exports is implementation-defined (Annex E).

> NOTE: The reference implementation accepts `export var x` in runes mode and silently does not export `x`. Authors should use `export const`, `export function` or an export specifier.

- [[req:source.export.instance-reexport]] An export declaration with a `from` clause (`export { x } from '...'`, `export * from '...'`) in the instance script is accepted. Its runtime semantics are implementation-defined (Annex E).

> NOTE: The reference implementation drops the import implied by such a declaration and adds the exported names to the instance exports as references to undeclared variables, so that instantiating the component throws a ReferenceError or, if the script declares a binding with the same name, exposes that binding; it ignores `export * from` entirely. Re-exports belong in the module script.

The module exports of the component are the export declarations of the module script; see [[ref:sec-component-interface]].
