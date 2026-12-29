---
id: sec-conformance
title: Conformance
---

A **conforming implementation** of Svelte 5 consists of a **compiler** and a **runtime**. The compiler translates components and Svelte modules into JavaScript modules (and, optionally, CSS) for a given target (`client` or `server`). The runtime is the set of public modules ([[ref:sec-scope-subject-matter]]) that compiled code and applications import. The two are specified together: only the observable behavior of compiled code running against the runtime is specified ([[ref:sec-observable-behavior]]), never the interface between them.

Conformance is claimed at a **level** ([[ref:sec-conformance-levels]]) and for a set of **profiles** ([[ref:sec-conformance-profiles]]). The two are independent: the level says how much of each requirement an implementation conforms to, the profiles say which features it implements. For example, an implementation may claim diagnostic conformance for the core, ssr and hydration profiles.

## Conformance levels {#sec-conformance-levels}

Every requirement of this document belongs to one of three **conformance levels**. Each level includes every requirement of the levels before it:

1. **Language conformance** (level `language`): the language itself. It covers the grammar; the acceptance of every source text that has no syntax error and no early error; the rejection of every source text for which a compile error is required, whatever error is reported; the runtime semantics on the client and the server, of hydration, and of the public modules; and the fact that a runtime error is thrown where one is required, whatever its code.
2. **Diagnostic conformance** (level `diagnostic`): in addition, the codes of compile errors and runtime errors, and for compile warnings and runtime warnings with a code defined by this document, the conditions under which they are reported and how many times (once for each occurrence of the condition); the way diagnostics are reported ([[ref:sec-diagnostic-codes]]); and the effect of the mechanisms that suppress warnings.
3. **Reference compatibility** (level `reference`): in addition, the requirements that portable components do not depend on and that exist so that an implementation can behave exactly as the reference implementation: no diagnostic is reported other than those this document requires, including diagnostics whose codes this document does not define; and the requirements that a clause assigns to this level explicitly ([[ref:sec-conformance-levels-overrides]]), such as a multiplicity of a warning other than once for each occurrence of its condition, or a choice that the lower levels leave open and that the reference implementation makes in a particular way.

An implementation that claims a level MUST conform to every requirement of that level and of the levels before it, for the profiles it claims. The reference implementation is checked at the reference level, except for its known defects ([[ref:sec-conformance-test-suite]]).

> NOTE: The levels separate what a component means from what an implementation reports about it. Two implementations with language conformance accept and reject the same source texts and give them the same observable behavior, but they may report different codes and different warnings. Diagnostic conformance makes the codes and the required warnings portable, so that `svelte-ignore` comments, the `warningFilter` option and tools that read codes work the same with every implementation, while it still allows an implementation to report warnings of its own under codes this document does not define. Reference compatibility is meant for implementations that replace the reference implementation without any visible difference.

### Level of a requirement {#sec-conformance-levels-assignment}

Unless a clause assigns a level explicitly ([[ref:sec-conformance-levels-overrides]]), a requirement belongs to the level given by what it requires:

| A requirement that requires ... | Level |
|---|---|
| that a source text is matched by the grammar or not, or is accepted, or is rejected (a syntax error or an early error) | language |
| runtime behavior: the DOM, the HTML of server rendering, hydration, the order and timing of side effects, the behavior of the exports of the public modules | language |
| that a runtime error is thrown or reported | language |
| the code of a compile error or of a runtime error | diagnostic |
| a compile warning or a runtime warning: its code, the condition under which it is reported, whether it is development-only, and that it is reported once for each occurrence of the condition | diagnostic |
| that a warning with a code this document defines is not reported where this document does not require it, including the effect of `svelte-ignore` comments and of the `warningFilter` compile option | diagnostic |
| how diagnostics are represented and reported, including the other development-mode diagnostics ([[ref:sec-diagnostic-codes-other]]) | diagnostic |
| that no diagnostic is reported whose code this document does not define | reference |

A requirement that requires a compile error or a runtime error with a given code (for example "It is a compile error with code `c` if ...", or "throw a runtime error with code `c`") has two parts: that the error occurs belongs to the language level, and its code to the diagnostic level. With language conformance, such a source text is rejected with some compile error, and such a runtime condition throws (or reports) some error.

Statements about the observable behavior of a construct belong to the language level even when they are stated in a clause about diagnostics; statements about diagnostics belong to the diagnostic level even when they are stated in a clause about runtime semantics.

### Explicit levels {#sec-conformance-levels-overrides}

A clause assigns a requirement to a level other than the one of [[ref:sec-conformance-levels-assignment]] by writing, immediately after the requirement marker, the words *Level: reference.* or *Level: diagnostic.* in italics. An explicit level can only be higher than the default level of the requirement: a requirement that the table assigns to the diagnostic level cannot be assigned to the language level.

A clause uses an explicit level for a requirement that only the reference implementation needs, for example:

- a warning that the reference implementation reports a different number of times than once for each occurrence of its condition (more than once, or once for several occurrences);
- behavior that this document would otherwise leave implementation-defined, and that is pinned so that a drop-in replacement of the reference implementation behaves identically. The aspect remains implementation-defined at the language and diagnostic levels, and its entry in Annex E says so.

The tests of a requirement with an explicit level declare that level ([[ref:sec-conformance-test-suite-levels]]).

## Conforming compiler {#sec-conformance-compiler}

A conforming compiler, for every source text and every combination of compile options this document gives a meaning to:

- [[req:conformance.compiler.accept]] MUST accept (compile without a compile error) every component that is matched by the goal symbol of the grammar ([[ref:sec-grammar-notation-goal]]) and for which no early error condition applies, whether or not compile warnings are required for it.
- [[req:conformance.compiler.reject]] MUST reject, with a compile error, every component and every Svelte module for which this document requires a compile error. A component that is not matched by the goal symbol is rejected with a syntax error ([[ref:sec-grammar-notation-syntax-errors]]); the early errors of a Svelte module are specified in [[ref:sec-svelte-modules-early-errors]].
- [[req:conformance.compiler.error-code]] MUST give the compile error with which it rejects a component or a Svelte module the code this document specifies for it ([[ref:sec-diagnostic-codes]]).
- [[req:conformance.compiler.warnings]] MUST, when it accepts a component or a Svelte module, report every compile warning this document requires, once for each occurrence of its condition, except where a clause permits a warning to be reported at most once per compiler instance (the warnings about compile options, [[ref:sec-compile-options-warnings]]).
- [[req:conformance.compiler.no-other-warnings]] MUST NOT report a compile warning with a code defined by this document where this document does not require it.
- [[req:conformance.compiler.no-implementation-warnings]] MUST NOT report a compile warning whose code this document does not define.
- [[req:conformance.compiler.module]] MUST accept and compile every Svelte module (`.svelte.js`, and `.svelte.ts` after removal of erasable TypeScript syntax) that it is not required to reject by [[ref:conformance.compiler.reject]], including modules in which runes are used, giving it the semantics this document defines.

By [[ref:sec-conformance-levels-assignment]], `conformance.compiler.accept`, `conformance.compiler.reject` and `conformance.compiler.module` belong to the language level, `conformance.compiler.error-code`, `conformance.compiler.warnings` and `conformance.compiler.no-other-warnings` to the diagnostic level, and `conformance.compiler.no-implementation-warnings` to the reference level. Together, the diagnostic-level requirements make the multiset of reported warning codes, restricted to the codes this document defines, equal to the multiset that this document requires; the reference-level requirement makes the whole multiset equal to it.

The order in which compile warnings are reported, and which compile error is reported when a component or a Svelte module has more than one error condition, are implementation-defined (Annex E).

## Conforming runtime {#sec-conformance-runtime}

A conforming runtime, used with the code produced by a conforming compiler:

- [[req:conformance.runtime.client]] MUST, when a compiled component is mounted with `mount` on the client, produce the DOM tree and perform the side effects this document specifies, in the specified order.
- [[req:conformance.runtime.error]] MUST, where this document requires a runtime error, throw (or report, where specified) an error.
- [[req:conformance.runtime.error-code]] MUST give that error the specified runtime error code ([[ref:sec-diagnostic-codes]]).
- [[req:conformance.runtime.warning-code]] MUST, where this document requires a runtime warning, emit it with the specified runtime warning code, once for each occurrence of its condition.
- [[req:conformance.runtime.no-other-warnings]] MUST NOT emit a runtime warning with a code defined by this document where this document does not require it.
- [[req:conformance.runtime.no-implementation-warnings]] MUST NOT emit a runtime warning whose code this document does not define.
- [[req:conformance.runtime.exports]] MUST provide every export of the public modules of the profiles it claims, with the behavior specified for it.

By [[ref:sec-conformance-levels-assignment]], `conformance.runtime.client`, `conformance.runtime.error` and `conformance.runtime.exports` belong to the language level, `conformance.runtime.error-code`, `conformance.runtime.warning-code` and `conformance.runtime.no-other-warnings` to the diagnostic level, and `conformance.runtime.no-implementation-warnings` to the reference level.

### Exports of the public modules {#sec-conformance-runtime-exports}

The following table lists the exports of the public modules, other than type-only exports, and the profile ([[ref:sec-conformance-profiles]]) each belongs to. Every export listed is a function. Each export is provided both by the runtime used with client code and by the runtime used with server code; what it does in each is specified by the clause named.

| Module | Exports | Profile | Specified by |
|---|---|---|---|
| `svelte` | `mount`, `unmount`, `flushSync`, `tick`, `settled`, `untrack`, `onMount`, `onDestroy`, `getContext`, `setContext`, `hasContext`, `getAllContexts`, `createContext`, `createRawSnippet`, `getAbortSignal` | core | the chapters on reactivity, components and the imperative API |
| `svelte` | `hydrate` | hydration | [[ref:sec-api-hydrate]] |
| `svelte` | `createEventDispatcher`, `beforeUpdate`, `afterUpdate` | legacy | [[ref:sec-createeventdispatcher]], [[ref:sec-beforeupdate-afterupdate]] |
| `svelte` | `fork`, `hydratable` | experimental-async | [[ref:sec-fork]], [[ref:sec-hydratable]] |
| `svelte/server` | `render` | ssr | [[ref:sec-api-render]] |
| `svelte/legacy` | `asClassComponent`, `createClassComponent`, `run`, `handlers`, `createBubbler`, `preventDefault`, `stopPropagation`, `stopImmediatePropagation`, `self`, `trusted`, `once`, `passive`, `nonpassive` | legacy | [[ref:sec-legacy-component-api]] |
| `svelte/renderer` | `createRenderer` | custom-renderers | [[ref:sec-renderer-interface]] |

The exports of the other public modules of the core profile are listed by [[ref:lib.store.exports]], [[ref:lib.reactivity.exports]], [[ref:lib.window.exports]], [[ref:lib.motion.exports]], [[ref:lib.transition.exports]], [[ref:lib.animate.exports]], [[ref:lib.easing.exports]], [[ref:lib.events.exports]] and [[ref:lib.attachments.exports]].

A conforming runtime that claims the profile named in parentheses:

- [[req:conformance.runtime.exports.core]] (core) MUST provide the exports of `svelte` that the table assigns to the core profile, each a function, in the client and in the server runtime.
- [[req:conformance.runtime.exports.ssr]] (ssr) MUST provide the module `svelte/server` with the export `render`, a function.
- [[req:conformance.runtime.exports.hydration]] (hydration) MUST provide the export `hydrate` of `svelte`, a function, in the client and in the server runtime.
- [[req:conformance.runtime.exports.legacy]] (legacy) MUST provide the exports `createEventDispatcher`, `beforeUpdate` and `afterUpdate` of `svelte` and the 13 exports of `svelte/legacy` listed in the table, each a function, in the client and in the server runtime.
- [[req:conformance.runtime.exports.experimental-async]] (experimental-async) MUST provide the exports `fork` and `hydratable` of `svelte`, each a function, in the client and in the server runtime.
- [[req:conformance.runtime.exports.custom-renderers]] (custom-renderers) MUST provide the module `svelte/renderer` with the export `createRenderer`, a function, in the client and in the server runtime.

> NOTE: By [[ref:sec-conformance-extensions]], an implementation may provide further exports. The reference implementation provides every export in the table whichever profiles are claimed. What an export of an unclaimed profile does is not specified, except for `fork` and `hydratable`, whose behavior outside async mode is given in [[ref:sec-conformance-profiles]].

## Extensions {#sec-conformance-extensions}

A conforming implementation MAY provide additional compile options, additional exports of public modules, additional modules, and additional runtime behavior, provided that no such extension changes the observable behavior of a component, module or program that does not use it. Syntax and early errors are not extension points:

- [[req:conformance.extensions.no-extra-syntax]] A conforming implementation MUST NOT accept a source text that this document rejects, even as an extension. For example, a block keyword that this document does not define, such as `{#unless x}`, is rejected (with `expected_block_type`, [[ref:sec-control-flow]]).

> NOTE: The last rule mirrors ECMA-262 clause 2 for early errors. It keeps the set of portable Svelte components identical across implementations.

## Conformance profiles {#sec-conformance-profiles}

Conformance is claimed for one or more **profiles**. Every conforming implementation conforms to the **core** profile; the other profiles are optional unless another profile depends on them.

| Profile | Depends on | Covers |
|---|---|---|
| core | | Components in runes mode compiled with `generate: 'client'` and `dev: false`; mounting, updating and unmounting on the client; Svelte modules; compile errors and compile warnings; the public modules `svelte` (except the exports listed for other profiles below), `svelte/store`, `svelte/reactivity`, `svelte/reactivity/window`, `svelte/motion`, `svelte/transition`, `svelte/animate`, `svelte/easing`, `svelte/events`, `svelte/attachments`. |
| ssr | core | `generate: 'server'`, `render` from `svelte/server`, and the server runtime semantics of every construct. |
| hydration | ssr | The export `hydrate` of `svelte`: taking over DOM produced by server rendering. |
| legacy | core | Legacy mode (Annex B), including `svelte/legacy`, the exports `createEventDispatcher`, `beforeUpdate` and `afterUpdate` of `svelte`, and the `compatibility.componentApi` option. |
| custom-elements | core | The `customElement` compile option and `<svelte:options customElement>` ([[ref:sec-custom-elements]]). |
| experimental-async | core | The `experimental.async` compile option: `await` in templates, deriveds and component top level, the asynchronous behaviors of [[ref:sec-async]], and the exports `fork` and `hydratable` of `svelte` (`hydratable` on the server also requires ssr). |
| custom-renderers | core | The `experimental.customRenderer` compile option, `<svelte:options customRenderer>` and `svelte/renderer` ([[ref:sec-custom-renderers]]). |
| dev-diagnostics | core | Compilation with `dev: true`: the runtime warnings and runtime errors that this document specifies only for development mode, and the development-only runtime behavior (for example `$inspect`). |

An implementation that claims a profile MUST conform to every requirement of that profile and of the profiles it depends on. An implementation that does not claim an optional profile:

- [[req:conformance.profile.experimental-async.gated]] MUST still reject, with the codes this document specifies, the source texts that use the features of the experimental-async profile without the `experimental.async` option. For example `await` in a template expression without `experimental.async` is a compile error with code `experimental_async`.
- [[req:conformance.profile.custom-renderers.gated]] MUST still reject `customRenderer` in `<svelte:options>` without the `experimental.customRenderer` option, with code `svelte_options_customrenderer_disabled`.
- [[req:conformance.profile.custom-elements.gated]] MUST still accept a component with `<svelte:options customElement="...">` whose value is valid when the `customElement` compile option is not set, with the compile warning `options_missing_custom_element` ([[ref:options.element.missing-custom-element]]); what it then compiles is specified by the custom-elements profile ([[ref:ce.compile.option-alone]]). A value that is not valid is an early error whether or not the option is set ([[ref:sec-readcustomelementoption]]).
- MAY reject the compile options of the profile (for example `experimental.async: true` or `customElement: true`) with an error of its choice.
- MAY, if it does not claim the legacy profile, reject a component that is in legacy mode ([[ref:sec-determinecomponentmode]]) with an error of its choice. Because a component without runes, without top-level `await` and without a `runes` option is in legacy mode, such an implementation may require the `runes` option or `<svelte:options runes>` for those components.

The exports of the runtime that belong to an optional profile are gated at runtime as well: when the runtime is not in async mode, `fork` and `hydratable` throw a runtime error with code `experimental_async_required` ([[ref:sec-async-enabling]]). An implementation that does not claim the experimental-async profile behaves as a runtime that is never in async mode.

The following requirements state the entry point of each optional profile; the chapters named above specify the rest.

- [[req:conformance.profile.ssr]] An implementation that claims the ssr profile MUST produce, from `render(component, options)` of `svelte/server`, an object whose `body` is the HTML this document specifies for the component and whose `head` is the HTML of its `<svelte:head>` content.
- [[req:conformance.profile.hydration]] An implementation that claims the hydration profile MUST, when `hydrate(component, { target, props })` is called on a target that contains the `body` produced by `render` with the same props, make the component behave from then on as if it had been mounted with `mount`, except where a requirement of this document specifies another behavior for hydration.

> NOTE: The exceptions concern mainly the start, because hydration starts from the content that the server rendered. The pending fragment of an `{#await}` block ([[ref:await.hydrate.pending]]) and the `pending` snippet of a boundary ([[ref:svelte-boundary.hydrate.pending]]) are there at once, and the effects of their content can run, whereas `mount` shows the first only at the next `flushSync()` or in a microtask, and never creates the second when the content of the boundary waits for nothing. A boundary for which the server rendered the `failed` snippet shows that snippet and does not evaluate its content ([[ref:svelte-boundary.hydrate.failed]]).

- [[req:conformance.profile.legacy]] An implementation that claims the legacy profile MUST compile a component in legacy mode when DetermineComponentMode ([[ref:sec-determinecomponentmode]]) returns ~legacy~ for it: the `runes` attribute of `<svelte:options>`, or else the `runes` compile option, is `false`, or neither is set and the component has no top-level `await` in its instance script or template and no free rune reference. The semantics of legacy mode are those of Annex B; the requirements of Annex B state them, not this one.
- [[req:conformance.profile.custom-elements]] An implementation that claims the custom-elements profile MUST accept the `customElement: true` compile option together with `<svelte:options customElement="...">`.
- [[req:conformance.profile.experimental-async]] An implementation that claims the experimental-async profile MUST accept `await` in template expressions when `experimental.async` is `true`.
- [[req:conformance.profile.custom-renderers]] An implementation that claims the custom-renderers profile MUST accept `customRenderer` in `<svelte:options>` when `experimental.customRenderer` is enabled.
- [[req:conformance.profile.dev-diagnostics]] An implementation that claims the dev-diagnostics profile MUST, for code compiled with `dev: true`, emit the runtime warnings that this document specifies as development-only.

## The conformance test suite {#sec-conformance-test-suite}

The conformance test suite (`tests/suite`) is the normative test companion of this document. Each test names the requirements it exercises ([[ref:sec-requirement-markers]]). An implementation passes a test at a level if it passes, at that level ([[ref:sec-conformance-test-suite-levels]]), every mode of the test that applies to the profiles it claims. A test applies to a profile as follows:

| A test, or a mode of a test, ... | applies to the profile |
|---|---|
| of kind `compile`, `compile-error` or `compile-warning` whose entry component is in runes mode | core |
| of kind `runtime`, mode `client` | core |
| of kind `runtime`, mode `server`, or of kind `ssr` | ssr |
| of kind `runtime`, mode `hydrate` | hydration |
| in the area `91-legacy`, or whose entry component is in legacy mode | legacy (in addition to the above) |
| in the area `19-custom-elements`, or compiled with `customElement: true` | custom-elements (in addition) |
| in the area `08-async`, or compiled with `experimental.async: true` | experimental-async (in addition) |
| in the area `22-custom-renderers`, or compiled with `experimental.customRenderer` | custom-renderers (in addition) |
| compiled with `dev: true` | dev-diagnostics (in addition to the above) |

A test that applies to several profiles requires all of them. For example, the `hydrate` mode of a test compiled with `experimental.async: true` applies to an implementation only if it claims the hydration and experimental-async profiles.

A conforming implementation passes, at the level it claims, every test that applies to the profiles it claims. The reference implementation is expected to pass every test at the reference level except those listed, with a justification, in the expected-failures file of its adapter; each such entry identifies a defect of the reference implementation relative to this document.

The way the suite drives an implementation (adapters, modes, comparison of HTML) is defined by the harness documentation that accompanies the suite. The parts of it that affect what a test asserts are summarized in [[ref:sec-requirement-markers-tests]].

### Tests at each level {#sec-conformance-test-suite-levels}

A test checks the requirements of the level the suite is run at and of the levels before it, and no others. It does so in two ways.

First, the assertions of a test that belong to a higher level are relaxed:

| A test asserts ... | language | diagnostic | reference |
|---|---|---|---|
| a compile error with a code (`compile-error`) | compilation fails | compilation fails with that code | compilation fails with that code |
| a list of compile warnings (`compile-warning`, or `warnings` of another kind) | not checked; compilation must still succeed | the reported codes that this document defines, together with the expected codes, form exactly the expected multiset | the reported codes form exactly the expected multiset |
| a runtime error with a code | an error is thrown or reported | an error with that code is thrown or reported | an error with that code is thrown or reported |
| a list of runtime warnings, or, by default, no runtime warnings in the client and hydrate modes | not checked | as for compile warnings at this level | the emitted codes form exactly the expected multiset |
| anything else (HTML, DOM, logs, values) | checked | checked | checked |

Second, a test may declare the lowest level at which it applies, with the field `level` of its definition (`language` when absent). A test whose level is higher than the level the suite is run at is not run. A test declares a level when it exercises only requirements of that level and the relaxations above do not suffice: when it exercises a requirement with an explicit level ([[ref:sec-conformance-levels-overrides]]), when it exercises `conformance.compiler.no-implementation-warnings` or `conformance.runtime.no-implementation-warnings`, or when its own `test` function asserts diagnostic codes (for example by inspecting the runtime warnings or the error it receives). A test function receives the level the suite is run at and may instead skip such assertions below the diagnostic level.

> NOTE: The expected-failures file of the reference implementation is written for the reference level. At a lower level, a test listed in it may pass because the assertion that fails at the reference level is relaxed.
