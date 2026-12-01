---
id: sec-conformance
title: Conformance
---

A **conforming implementation** of Svelte 5 consists of a **compiler** and a **runtime**. The compiler translates components and Svelte modules into JavaScript modules (and, optionally, CSS) for a given target (`client` or `server`). The runtime is the set of public modules ([[ref:sec-scope-subject-matter]]) that compiled code and applications import. The two are specified together: only the observable behavior of compiled code running against the runtime is specified ([[ref:sec-observable-behavior]]), never the interface between them.

## Conforming compiler {#sec-conformance-compiler}

A conforming compiler, for every source text and every combination of compile options this document gives a meaning to:

- [[req:conformance.compiler.accept]] MUST accept (compile without a compile error) every component that is matched by the goal symbol of the grammar ([[ref:sec-grammar-notation-goal]]) and for which no early error condition applies.
- [[req:conformance.compiler.reject]] MUST reject every component for which this document requires a compile error, by reporting a compile error whose code is the code this document specifies ([[ref:sec-diagnostic-codes]]). A component that is not matched by the goal symbol is rejected with a syntax error ([[ref:sec-grammar-notation-syntax-errors]]).
- [[req:conformance.compiler.warnings]] MUST, when it accepts a component, report exactly the compile warnings this document requires, as a multiset of codes: every required warning is reported, once for each occurrence of its condition, except where a clause permits a warning to be reported at most once per compiler instance (the warnings about compile options, [[ref:sec-compile-options-warnings]]).
- [[req:conformance.compiler.no-other-warnings]] MUST NOT report a compile warning that this document does not require.
- [[req:conformance.compiler.module]] MUST accept and compile Svelte modules (`.svelte.js`, and `.svelte.ts` after removal of erasable TypeScript syntax) in which runes are used, giving them the semantics this document defines.

The order in which compile warnings are reported, and which compile error is reported when a component has more than one error condition, are implementation-defined (Annex E).

## Conforming runtime {#sec-conformance-runtime}

A conforming runtime, used with the code produced by a conforming compiler:

- [[req:conformance.runtime.client]] MUST, when a compiled component is mounted with `mount` on the client, produce the DOM tree and perform the side effects this document specifies, in the specified order.
- [[req:conformance.runtime.error-code]] MUST, where this document requires a runtime error, throw (or report, where specified) an error that carries the specified runtime error code ([[ref:sec-diagnostic-codes]]).
- [[req:conformance.runtime.warning-code]] MUST, where this document requires a runtime warning, emit it with the specified runtime warning code, and MUST NOT emit runtime warnings this document does not require.
- [[req:conformance.runtime.exports]] MUST provide every export of the public modules of the profiles it claims, with the behavior specified for it.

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
- [[req:conformance.profile.custom-elements.gated]] MUST still accept a component with `<svelte:options customElement="...">` when the `customElement` compile option is not set, with the compile warning `options_missing_custom_element` ([[ref:options.element.missing-custom-element]]); what it then compiles is specified by the custom-elements profile ([[ref:ce.compile.option-alone]]).
- MAY reject the compile options of the profile (for example `experimental.async: true` or `customElement: true`) with an error of its choice.
- MAY, if it does not claim the legacy profile, reject a component that is in legacy mode ([[ref:sec-determinecomponentmode]]) with an error of its choice. Because a component without runes, without top-level `await` and without a `runes` option is in legacy mode, such an implementation may require the `runes` option or `<svelte:options runes>` for those components.

The exports of the runtime that belong to an optional profile are gated at runtime as well: when the runtime is not in async mode, `fork` and `hydratable` throw a runtime error with code `experimental_async_required` ([[ref:sec-async-enabling]]). An implementation that does not claim the experimental-async profile behaves as a runtime that is never in async mode.

The following requirements state the entry point of each optional profile; the chapters named above specify the rest.

- [[req:conformance.profile.ssr]] An implementation that claims the ssr profile MUST produce, from `render(component, options)` of `svelte/server`, an object whose `body` is the HTML this document specifies for the component and whose `head` is the HTML of its `<svelte:head>` content.
- [[req:conformance.profile.hydration]] An implementation that claims the hydration profile MUST, when `hydrate(component, { target, props })` is called on a target that contains the `body` produced by `render` with the same props, make the component behave from then on as if it had been mounted with `mount`.
- [[req:conformance.profile.legacy]] An implementation that claims the legacy profile MUST compile a component in legacy mode, with the semantics of Annex B, when DetermineComponentMode ([[ref:sec-determinecomponentmode]]) returns ~legacy~ for it: the `runes` attribute of `<svelte:options>`, or else the `runes` compile option, is `false`, or neither is set and the component has no top-level `await` in its instance script or template and no free rune reference.
- [[req:conformance.profile.custom-elements]] An implementation that claims the custom-elements profile MUST accept the `customElement: true` compile option together with `<svelte:options customElement="...">`.
- [[req:conformance.profile.experimental-async]] An implementation that claims the experimental-async profile MUST accept `await` in template expressions when `experimental.async` is `true`.
- [[req:conformance.profile.custom-renderers]] An implementation that claims the custom-renderers profile MUST accept `customRenderer` in `<svelte:options>` when `experimental.customRenderer` is enabled.
- [[req:conformance.profile.dev-diagnostics]] An implementation that claims the dev-diagnostics profile MUST, for code compiled with `dev: true`, emit the runtime warnings that this document specifies as development-only.

## The conformance test suite {#sec-conformance-test-suite}

The conformance test suite (`tests/suite`) is the normative test companion of this document. Each test names the requirements it exercises ([[ref:sec-requirement-markers]]). An implementation passes a test if it passes every mode of the test that applies to the profiles it claims. A test applies to a profile as follows:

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

A conforming implementation passes every test that applies to the profiles it claims. The reference implementation is expected to pass every test except those listed, with a justification, in the expected-failures file of its adapter; each such entry identifies a defect of the reference implementation relative to this document.

The way the suite drives an implementation (adapters, modes, comparison of HTML) is defined by the harness documentation that accompanies the suite. The parts of it that affect what a test asserts are summarized in [[ref:sec-requirement-markers-tests]].
