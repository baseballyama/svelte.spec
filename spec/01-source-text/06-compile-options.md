---
id: sec-compile-options
title: Compile options
---

Every compilation is performed with an **options object**, an ECMAScript object whose properties are the **compile options**. The behavior of a compilation whose options object is undefined or null (for example when the options argument is omitted) is implementation-defined (Annex E). This clause specifies which options exist, which values they accept, how they combine with `<svelte:options>` ([[ref:sec-svelte-options]]), and which compile options change the meaning of a component. Options that only influence the text of the generated code are listed for completeness; their effect is implementation-defined (Annex E).

## Options {#sec-compile-options-list}

The following table lists the compile options of a component compilation. "Module" marks the options that are also validated for a Svelte module compilation ([[ref:sec-svelte-modules]]). A **function** option is either a value of the listed kind or a function that is called with an object `{ filename }` (and, for `cssHash`, other arguments) and returns such a value.

| Option | Module | Accepted values | Default |
|---|---|---|---|
| `filename` | yes | string | `"(unknown)"` |
| `rootDir` | yes | string | implementation-defined (the reference uses the current working directory) |
| `dev` | yes | Boolean | `false` |
| `generate` | yes | `"client"`, `"server"`, `false` (and the renamed values `"dom"`, `"ssr"`) | `"client"` |
| `warningFilter` | yes | function | a function returning `true` |
| `experimental` | yes | object with the keys below | `{}` |
| `experimental.async` | yes | Boolean | `false` |
| `experimental.customRenderer` | yes | `true`, a string that is not a relative path, or a function returning a string or null | absent ([[ref:sec-custom-renderers]]) |
| `runes` | no | Boolean or undefined, or a function returning one | undefined |
| `namespace` | no | `"html"`, `"svg"`, `"mathml"` | `"html"` |
| `css` | no | `"external"`, `"injected"`, or a function returning one | `"external"` |
| `customElement` | no | Boolean, or a function returning one | `false` |
| `preserveComments` | no | Boolean | `false` |
| `preserveWhitespace` | no | Boolean | `false` |
| `fragments` | no | `"html"`, `"tree"` | `"html"` |
| `discloseVersion` | no | Boolean | `true` |
| `compatibility` | no | object with the key below | `{}` |
| `compatibility.componentApi` | no | `4`, `5` | `5` |
| `accessors` | no | Boolean (deprecated) | `false` |
| `immutable` | no | Boolean (deprecated) | `false` |
| `hmr` | no | Boolean | `false` |
| `name` | no | string | derived from `filename` |
| `cssHash` | no | function | implementation-defined |
| `cssOutputFilename`, `outputFilename` | no | string | absent |
| `modernAst` | no | Boolean | `false` |
| `sourcemap` | no | any value | absent |

The following option names are **removed**: in a component compilation, `legacy`, `format`, `tag`, `sveltePath`, `errorMode` and `varsReport` are errors when present, and `loopGuardTimeout`, `enableSourcemap` and `hydratable` are ignored with a warning. The removed option names are component-only: in a module compilation they are accepted and ignored, with neither an error nor a warning, like the other component-only options.

## Static semantics: errors {#sec-compile-options-errors}

Errors in the options object are compile errors: compilation fails with the given code, whatever the source text.

### ValidateCompileOptions ( options, schema ) {#sec-validatecompileoptions}

*schema* is the table above restricted to the rows for the kind of compilation (component or module). For a module compilation, the names of the component-only options (including the removed option names) are also part of the schema but are neither validated nor used: their values are accepted whatever they are.

```algorithm
ValidateCompileOptions(options, schema)
1. If options is not an Object, or is an Array exotic object, throw a compile error with code `options_invalid_value`.
2. For each property key k enumerated by a `for-in` statement over options (ECMA-262 EnumerateObjectProperties), in that order, do
   a. If k is not the name of an option of schema at this level and not a removed option name, throw a compile error with code `options_unrecognised`.
3. For each option o of schema at this level, in the order of the table, do
   a. Let v be ? Get(options, the name of o).
   b. If schema is that of a module compilation and o is a component-only option, continue.
   c. If o is a removed option that is an error and v is not undefined, throw a compile error with code `options_removed`.
   d. If o is a removed option that is ignored and v is not undefined, emit a warning with the code of [[ref:sec-compile-options-warnings]].
   e. If v is undefined, use the default of o.
   f. Else if o has nested options (`experimental`, `compatibility`), perform ValidateCompileOptions(v, the nested rows of o).
   g. Else if v is not an accepted value of o, throw a compile error with code `options_invalid_value`.
4. Return the validated options.
```

Only undefined selects the default (step 3e). A nested option whose value is null, or any other value that is not an object, is rejected by step 1 of the nested validation: `experimental: null` and `compatibility: null` are `options_invalid_value`.

> NOTE: The reference implementation reaches the same result differently for null and the other falsy values: it passes the value null (or `false`, `0`, `""`) on to each nested option, and every nested option rejects it. It throws a `TypeError` rather than a compile error when the options object itself is undefined or null.

Whether an option name that is also the name of a property of %Object.prototype% (for example `constructor`, `toString` or `hasOwnProperty`), at the top level or inside `experimental` or `compatibility`, is rejected with `options_unrecognised` by step 2a is implementation-defined (Annex E). The reference implementation accepts and ignores such names.

The value of a function option (for example `css: () => "x"`) is validated each time the function is called; a result that is not an accepted value is a compile error with code `options_invalid_value`. The `runes` option is not validated: a value of `runes` other than a Boolean or undefined (or a function returning one) has implementation-defined effects (Annex E).

- [[req:options.compile.unrecognised]] An option name that is not in the schema (and that is not the name of a property of %Object.prototype%) MUST be rejected with code `options_unrecognised`, at the top level and inside `experimental` and `compatibility`, for a component compilation and for a module compilation.
- [[req:options.compile.invalid-value]] An option value that is not accepted MUST be rejected with code `options_invalid_value`. In particular: `css: true`, `css: false` and `css: "none"`; a `namespace` that is not `"html"`, `"svg"` or `"mathml"` (namespace URIs are not accepted here, unlike in `<svelte:options>`); a non-Boolean `dev`, `preserveComments`, `preserveWhitespace`, `discloseVersion`, `hmr`, `modernAst`, `accessors`, `immutable` or `experimental.async`; a non-Boolean `customElement`; a `compatibility.componentApi` other than `4` or `5`; a `fragments` other than `"html"` or `"tree"`; a non-string `name`, `rootDir`, `outputFilename` or `cssOutputFilename`; a non-function `warningFilter` or `cssHash`; an `experimental` or `compatibility` value that is not an object, is null or is an array.
- [[req:options.compile.css-function]] A `css` function option MUST be called with `{ filename }` and its result validated; a result other than `"external"` or `"injected"` MUST be rejected with code `options_invalid_value`.
- [[req:options.compile.custom-renderer-value]] An `experimental.customRenderer` value that is not `true`, a string or a function, or that is a string beginning with `./` or `../` (or `.\` or `..\`, or that is exactly `.` or `..`), MUST be rejected with code `options_invalid_value`.
- [[req:options.compile.custom-renderer-function]] When `experimental.customRenderer` is a function, it is called with `{ filename }` for each component compilation in which the component's `<svelte:options>` has no `customRenderer` attribute; a result that is neither a string nor null (including undefined) MUST be rejected with code `options_invalid_value`. When the component's `<svelte:options>` has a `customRenderer` attribute, the function is not called and its result is not validated ([[ref:sec-custom-renderers]]).
- [[req:options.compile.removed]] The options `legacy`, `format`, `tag`, `sveltePath`, `errorMode` and `varsReport` MUST be rejected with code `options_removed` when their value is not undefined.

## Static semantics: warnings {#sec-compile-options-warnings}

- [[req:options.compile.removed-warning]] The compiler MUST emit a warning with code `options_removed_loop_guard_timeout`, `options_removed_enable_sourcemap` or `options_removed_hydratable` when the option `loopGuardTimeout`, `enableSourcemap` or `hydratable`, respectively, is present with a value that is not undefined. The option has no other effect.
- [[req:options.compile.deprecated-warning]] The compiler MUST emit a warning with code `options_deprecated_accessors` or `options_deprecated_immutable` when the compile option `accessors` or `immutable`, respectively, is present with a value that is not undefined, in either mode.
- The compiler emits a warning with code `options_renamed_ssr_dom` when `generate` is `"dom"` or `"ssr"`, and treats these values as `"client"` and `"server"` respectively. This statement has no requirement marker because the conformance harness selects `generate` itself and does not let a test set it ([[ref:sec-compile-options-semantics]]); it is not covered by the suite.

An implementation MAY emit each of the warnings of this sub-clause at most once per compiler instance (for example, once per process) rather than once per compilation; whether it does is implementation-defined (Annex E).

> NOTE: The reference implementation emits these option warnings only the first time the condition occurs in a process, and an occurrence counts even when the compilation then fails (for example `accessors: "yes"` uses up the warning for `accessors` and is then rejected with `options_invalid_value`). Conformance tests that assert them are therefore sensitive to which compilations ran before them in the same process.

- [[req:options.compile.warning-filter]] Every compile warning (including those of this sub-clause) for which the `warningFilter` function, called with an object describing the warning (with at least a `code` property), returns a falsy value, MUST NOT be reported.

## Combining compile options and svelte:options {#sec-compile-options-combination}

### ResolveComponentOptions ( compileOptions, record, filename ) {#sec-resolvecomponentoptions}

*compileOptions* is the result of ValidateCompileOptions for a component; *record* is the options record of the component ([[ref:sec-svelteoptionsrecord]]).

```algorithm
ResolveComponentOptions(compileOptions, record, filename)
1. Let effective be a copy of compileOptions.
2. For each field name f of [[Namespace]], [[Immutable]], [[Accessors]], [[PreserveWhitespace]], do
   a. If record.f is present, set the corresponding option of effective to record.f.
3. If record.[[Css]] is present, set effective.css to "injected"; else set effective.css to the result of compileOptions.css for filename.
4. If record.[[Runes]] is present, set effective.runes to record.[[Runes]]; else set effective.runes to the result of compileOptions.runes for filename (undefined if absent).
5. Set effective.customElementOptions to record.[[CustomElement]] (absent if the record has none or its value was null).
6. Set effective.isCustomElement to true if effective.customElementOptions is present or the result of compileOptions.customElement for filename is true; otherwise false.
7. Return effective.
```

- [[req:options.combine.element-wins]] An option set by `<svelte:options>` MUST take precedence over the same compile option: `runes`, `namespace`, `css`, `immutable`, `accessors` and `preserveWhitespace`.
- [[req:options.combine.runes-false-wins]] In particular, `<svelte:options runes={false} />` MUST put the component in legacy mode even when the `runes` compile option is `true`, and `<svelte:options runes />` MUST put it in runes mode even when the compile option is `false`.

The custom element semantics of isCustomElement and customElementOptions are specified in [[ref:sec-custom-elements]].

## Semantics of options that change the meaning of a component {#sec-compile-options-semantics}

- `generate`: the target. `"client"` produces a component for `mount` and `hydrate`; `"server"` produces a component for `render` ([[ref:sec-ssr]]). With `false`, the compiler produces no code. It reports the errors and warnings of parsing and static analysis, but which of the checks of this document it performs is implementation-defined (Annex E): the reference implementation skips the checks it makes while generating code, for example `const_tag_cycle` ([[ref:sec-const-tag]]). The suite always sets `generate` itself.
- [[req:options.dev.diagnostics]] `dev`: when `true`, the compiled code runs in development mode ([[ref:sec-term-development-mode]]): the development-only runtime behaviors and diagnostics of this document are enabled (for example, `$inspect` logs, [[ref:sec-inspect-rune]]). When `false`, they MUST NOT occur.
- [[req:options.runes]] `runes`: forces runes mode (`true`) or legacy mode (`false`) for every component compiled with it, unless the component's `<svelte:options runes>` says otherwise ([[ref:sec-mode-determination]]). A function value is called with `{ filename }` for each component.
- [[req:options.namespace]] `namespace` (and `<svelte:options namespace>`): the namespace assumed at the root of the component's template, where no enclosing element determines one. A `<svelte:element>` at the top level of the template creates its element in this namespace (with `"svg"`, `<svelte:element this="a">` creates an SVG `a` element), and a root fragment whose elements do not determine a namespace themselves is created in it. Elements whose name or content determines their namespace are not affected; the inference rules are specified in [[ref:sec-namespaces]].
- [[req:options.css.injected]] `css: "injected"` (and `<svelte:options css="injected" />`): the compiler MUST NOT return the component's style sheet as separate CSS; instead the compiled component itself MUST make the component's styles apply. On the client, mounting the component adds its style sheet to the document; in server rendering, the style sheet is included in the `head` of the result of `render` ([[ref:sec-styling]]).
- [[req:options.css.external]] `css: "external"`: the compiler returns the component's style sheet as CSS beside the JavaScript; the compiled component does not add it to the document, and server rendering does not include it in the `head`.
- [[req:options.preserve-comments]] `preserveComments`: when `true`, HTML comments of the template MUST be rendered as comment nodes (client) and as comments in the HTML output (server); when `false` (the default), comments of the template produce no output ([[ref:sec-markup]]).
- [[req:options.preserve-whitespace]] `preserveWhitespace` (and `<svelte:options preserveWhitespace>`): when `true`, white space in the template MUST be kept exactly as written instead of being collapsed and trimmed by the whitespace rules of [[ref:sec-markup]].
- [[req:options.fragments]] `fragments`: selects how the client creates the DOM of a fragment (`"html"`: by parsing HTML templates; `"tree"`: by creating nodes one by one, for environments that forbid HTML parsing). The DOM produced, and every other observable behavior, MUST be the same for both values.
- `discloseVersion`: when `true`, the client code records the major version of the runtime on a global object. Whether and how is implementation-defined (Annex E).
- `customElement`: [[ref:sec-custom-elements]]. `compatibility.componentApi`, `accessors`, `immutable`: legacy mode, Annex B. `experimental.async`: [[ref:sec-async]]. `experimental.customRenderer`: [[ref:sec-custom-renderers]].
- `filename`, `rootDir`, `name`, `cssHash`, `cssOutputFilename`, `outputFilename`, `sourcemap`, `modernAst`, `hmr`: tooling options whose effect on the generated code is implementation-defined (Annex E). `filename` is also the value passed to function options.

> NOTE: `warningFilter` receives the warning objects of the reference implementation, which have more properties than `code`; only `code` is specified.
