---
id: sec-annex-e-source-text
title: Source text and component structure
---

## Implementation-defined aspects of source text and component structure {#sec-annex-e-source-text-list}

- How a file is decoded into a source text (its character encoding), and how positions in diagnostics are expressed ([[ref:sec-source-text-encoding]]).
- How a `.svelte.ts` file is turned into JavaScript before it is compiled as a Svelte module, and which TypeScript syntax can be removed that way ([[ref:sec-svelte-modules-syntax]]).
- What a legacy-mode component imports when it imports from a module specifier beginning with `svelte/internal` ([[ref:source.import.internal-legacy]]).
- Whether an `export var` declaration in the instance script of a component in runes mode contributes an instance export; the reference implementation accepts it and does not export the variable ([[ref:source.export.instance-var]]).
- The runtime semantics of an export declaration with a `from` clause in the instance script; the reference implementation makes instantiation throw a `ReferenceError`, exposes a local binding with the same name instead if there is one, and ignores `export * from` ([[ref:source.export.instance-reexport]]).
- What kind of value the component (the default export of a component module) is, and what happens when it is used other than as specified, for example called directly ([[ref:sec-component-module-exports]]).
- Whether the properties of the instance exports object are data or accessor properties, their attributes, the prototype of the object, and the effect of assigning to a property whose binding is not a `$state` binding exported with an export specifier ([[ref:sec-component-instance-exports]]).
- The default of `rootDir`, the default `cssHash`, and the effect on the generated code of `filename`, `rootDir`, `name`, `cssHash`, `cssOutputFilename`, `outputFilename`, `sourcemap`, `modernAst` and `hmr` ([[ref:sec-compile-options-semantics]]).
- Whether and how compiled client code records the runtime version on a global object when `discloseVersion` is `true` (the reference adds the major version to a set at `window.__svelte.v`) ([[ref:sec-compile-options-semantics]]).
- Which errors and warnings a compilation with `generate: false` reports, beyond those of parsing and static analysis, and its output; the reference skips the checks it makes while generating code, such as `const_tag_cycle` ([[ref:sec-compile-options-semantics]]).
- The behavior of a compilation whose options object is undefined or null; the reference throws a `TypeError` ([[ref:sec-compile-options]]).
- Whether an option name that is the name of a property of %Object.prototype% (such as `constructor`, `toString` or `hasOwnProperty`) is rejected with `options_unrecognised`; the reference accepts and ignores it ([[ref:sec-validatecompileoptions]]).
- The effect of a `runes` compile option value that is neither a Boolean nor undefined (nor a function returning one); the reference does not validate it and treats a truthy value as `true` ([[ref:sec-validatecompileoptions]]).
- The behavior when `filename` is not a string; the reference throws a `TypeError` rather than a compile error ([[ref:sec-validatecompileoptions]]).
- Which error is reported when an options object has more than one invalid option ([[ref:sec-validatecompileoptions]]).
- Below the reference level, which error is reported when a top-level `script` element has more than one invalid attribute; the reference checks the attributes in source order ([[ref:source.script.attribute-check-order]]). At every level, the order of these checks relative to other errors of the component; the reference reports `attribute_duplicate` and a syntax error in the content of the script first.
- Below the reference level, which error is reported when a `svelte:options` element has more than one error condition; the reference checks the attributes in source order and the content after them ([[ref:options.element.check-order]]).
- Whether the warnings `options_deprecated_accessors`, `options_deprecated_immutable`, `options_removed_loop_guard_timeout`, `options_removed_enable_sourcemap`, `options_removed_hydratable` and `options_renamed_ssr_dom` caused by compile options are emitted for every compilation or only once per compiler instance, and in the second case whether an occurrence counts that was not reported because the compilation was rejected or `warningFilter` returned a falsy value; the reference emits each at most once per process, and such an occurrence counts ([[ref:sec-compile-options-warnings]]).
- The value returned by `compile` and `compileModule` other than the compile error and the warning codes, the compiled code's behavior and the separate CSS: its shape and property names, source maps, the abstract syntax tree, how an absent style sheet is represented (the reference uses `css: null`), and metadata such as the reference's `metadata.runes` ([[ref:sec-compile-result]]).
- The properties, other than `code`, of the object passed to `warningFilter` ([[ref:options.compile.warning-filter]]).
- How the client creates the DOM of a fragment for each value of `fragments` ([[ref:options.fragments]]).
