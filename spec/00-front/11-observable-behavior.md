---
id: sec-observable-behavior
title: Observable and implementation-defined behavior
---

## Observable behavior {#sec-observable-behavior-defined}

This document specifies the **observable behavior** of components, modules and the runtime, namely:

1. whether a source text is accepted or rejected, and the code of a rejection ([[ref:sec-diagnostic-codes]]);
2. the codes of the compile warnings emitted for an accepted source text;
3. the DOM tree produced and mutated by a component on the client, including the timing of changes relative to `flushSync()`, `tick()`, microtasks and animation frames;
4. the order of observable side effects: the execution of effects and their teardown functions, event handlers, lifecycle callbacks, and calls that user code makes (for example to `console.log`);
5. the HTML produced by server rendering, modulo comments and insignificant white space;
6. the behavior of the public runtime modules ([[ref:sec-scope-subject-matter]]);
7. the codes of runtime errors and runtime warnings, and of the other development-mode diagnostics ([[ref:sec-diagnostic-codes-other]]).

Items 1, 3, 4, 5 and 6, and the fact that a runtime error is thrown, make up language conformance; the codes of item 1, item 2 and item 7 are added by diagnostic conformance ([[ref:sec-conformance-levels]]).

Behavior that cannot be observed through these means is not specified. In particular, an implementation may compile a component to any code, may batch, cache or reorder work, and may represent the reactivity model in any way, provided the observable behavior is the one specified.

## Implementation-defined behavior {#sec-implementation-defined-behavior}

An aspect of behavior is **implementation-defined** when this document allows conforming implementations to differ in it. Every implementation-defined aspect is listed in Annex E, which has one clause per chapter (for the front matter, [[ref:sec-annex-e-00-front]]). The following are implementation-defined throughout this document:

- the text of generated JavaScript and CSS, and the module structure and internal modules of the runtime (`svelte/internal` and its subpaths);
- CSS scoping class names and the hashes they contain;
- comments that an implementation inserts into the DOM or into server-rendered HTML (for example hydration markers), and where it inserts them;
- the wording of diagnostic messages, and the positions reported with diagnostics;
- source maps;
- the timing of anything this document explicitly leaves unspecified.

The conformance suite never asserts an implementation-defined aspect. An aspect that a requirement of the reference level pins ([[ref:sec-conformance-levels-overrides]]) remains implementation-defined at the language and diagnostic levels, and only the tests of that level assert it.

## Undefined behavior {#sec-undefined-behavior}

The behavior of a use of a construct or of a public module is **undefined** when this document says so. For such a use this document places no requirement on the implementation: the use may be accepted or rejected, may throw any exception or none, may give any result, and may leave the implementation in any state, at every conformance level. Unlike an implementation-defined aspect, undefined behavior is not a choice among allowed behaviors, and a component that depends on it is not portable. This document declares behavior undefined sparingly: for uses that the types of the public interface exclude and for which the Svelte maintainers decided that no behavior is promised. Every use with undefined behavior is listed in [[ref:sec-annex-e-00-front-undefined]]. The conformance suite never exercises such a use.

## Defects of the reference implementation {#sec-observable-behavior-reference-defects}

Where the reference implementation behaves in a way that this document considers a defect (it contradicts the documentation, is inconsistent, or crashes), the clause concerned specifies the intended behavior and explains the divergence in a NOTE. The tests of such requirements are listed as expected failures of the reference implementation ([[ref:sec-conformance-test-suite]]).
