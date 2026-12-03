---
id: sec-annex-e-00-front
title: Front matter and notational conventions
---

## Implementation-defined aspects of the front matter {#sec-annex-e-00-front-list}

- The text of generated JavaScript and CSS, the module structure of compiled output, and the internal modules of the runtime (`svelte/internal` and its subpaths) ([[ref:sec-implementation-defined-behavior]]).
- The abstract syntax tree returned by `parse` and `parseCss`, and the data structures used to represent abstract syntax ([[ref:sec-grammar-notation-abstract-syntax]]).
- Comments inserted into the DOM or into server-rendered HTML (including hydration markers), white space that the HTML comparison of the conformance suite treats as insignificant, the order of attributes, CSS scoping class names, text nodes directly inside SVG elements other than `text` and `tspan`, and whether an element has an empty `style` attribute, unless a clause states otherwise ([[ref:sec-requirement-markers-tests]]).
- The wording of the messages of compile errors, compile warnings, runtime errors and runtime warnings, and any additional information they carry (URLs, frames, hints such as the reference implementation's suggestion to add `lang="ts"`), other than their codes ([[ref:sec-diagnostic-codes]]).
- The positions reported with diagnostics, and whether they are given as code point offsets, UTF-16 code unit offsets, or line and column numbers ([[ref:sec-grammar-notation-semantics]]).
- Which compile error is reported when a source text has more than one error condition, and the order in which compile warnings are reported ([[ref:sec-grammar-notation-syntax-errors]], [[ref:sec-conformance-compiler]]).
- How a compile error and a compile warning are represented, provided their codes can be determined ([[ref:conformance.diag.compile-error]], [[ref:conformance.diag.compile-warning]]).
- How a runtime error is represented (by the client runtime and by the server runtime, in each mode) and how the arguments of the `console.warn` call of a runtime warning are formatted, provided their codes can be determined ([[ref:conformance.diag.runtime-error]], [[ref:conformance.diag.runtime-warning]]).
- In production mode, whether a condition for which a runtime error is required only in development mode is detected, and what is thrown if it is ([[ref:sec-diagnostic-codes-runtime-errors]]).
- The exact set of TypeScript syntax accepted when [TS] is true, beyond the syntax exercised by the conformance suite ([[ref:sec-external-nonterminals-ecmascript-parser]]).
- The version of Unicode used for the properties `ID_Start`, `ID_Continue` and General Category `Lu` ([[ref:sec-external-unicode]]).
- Source maps.
- Whether an implementation that does not claim the legacy profile rejects a component in legacy mode, and with which error ([[ref:sec-conformance-profiles]]).
- The behavior of an implementation that does not claim an optional profile when it is given the compile options of that profile, other than the rejections required by [[ref:conformance.profile.experimental-async.gated]] and [[ref:conformance.profile.custom-renderers.gated]] ([[ref:sec-conformance-profiles]]).
- The effect of compile options that only affect the generated text or the abstract syntax tree returned by the compiler (for example `cssHash`, `outputFilename`, `cssOutputFilename`, `sourcemap`, `name`, `rootDir`, `modernAst`) ([[ref:sec-scope-subject-matter]]).
- Below the reference level, whether an implementation reports compile warnings and runtime warnings with codes that this document does not define, and when; a warning with a code this document defines is still reported only where this document requires it ([[ref:sec-diagnostic-codes-implementation]], [[ref:sec-conformance-levels]]).
- At the language level, the codes of compile errors and runtime errors, and which warnings are reported and how often: language conformance does not observe codes or warnings, only that a source text is rejected and that a runtime error is thrown ([[ref:sec-conformance-levels-assignment]], [[ref:sec-diagnostic-codes]]).
- Whether the compiler provides an export `VERSION`, and its value (the reference implementation's `svelte/compiler` exports `VERSION`, the string of its package version, for example `"5.59.2"`) ([[ref:sec-scope-out-of-scope]]).
- In development mode, whether the client runtime attaches debugging metadata to the DOM nodes it creates or hydrates, and the name, enumerability and contents of that metadata. The reference defines on each element created from the template of a component compiled with `dev: true` (including elements created by `{@html}` tags, `svelte:element`, snippets and slots) a non-enumerable own property `__svelte_meta` whose value holds the source location of the element (file name, line and column), the stack of enclosing blocks and components, and the component context; the development build of its runtime also defines `__svelte_meta` with the value `null` on `Element.prototype`. Such metadata does not appear in the attributes or the serialized HTML of an element ([[ref:sec-term-development-mode]], [[ref:sec-term-observable-behavior]]).

## Undefined behavior {#sec-annex-e-00-front-undefined}

The following uses have undefined behavior ([[ref:sec-undefined-behavior]]). They are listed here, for the whole document, rather than in the clause of the chapter concerned. An implementation may do anything for them, and the conformance suite does not test them.

- `derived` of `svelte/store` when stores is an array that has a hole or an element that is undefined, and the store it returns. The types of `derived` do not allow such an array, and a Svelte maintainer decided that both cases are undefined behavior. The reference implementation throws an `Error` for an element that is undefined, and accepts a hole, after which the stop of the store throws a `TypeError` ([[ref:lib.store.derived.falsy]]).
