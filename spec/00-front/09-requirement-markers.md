---
id: sec-requirement-markers
title: Requirements and their tests
---

## Requirement markers {#sec-requirement-markers-syntax}

A testable normative statement of this document begins with a **requirement marker**, rendered as a badge carrying a **requirement id** such as `each.key.reuse`. Requirement ids are lower-case, dot-separated and globally unique; their first component names the area of the document that owns them. Each marked statement states exactly one requirement. Statements without a marker are either explanatory or are made precise by marked statements and algorithms elsewhere.

The key words MUST, MUST NOT, SHOULD, SHOULD NOT and MAY have the meaning of BCP 14 ([[ref:sec-normative-references-rfc2119]]) when written in capitals. NOTE and EXAMPLE paragraphs are informative. Grammar blocks preceded by the informative marker are informative ([[ref:sec-grammar-notation-productions]]). Everything else is normative.

A requirement that has several branches (for example one per error code, per binding, or per modifier) is exercised by at least one test per branch.

## Mapping requirements to tests {#sec-requirement-markers-tests}

Every requirement id is listed by at least one test of the conformance suite, in the test's `spec` list, and every test lists at least one requirement id. A test **exercises** the requirements it lists: if an implementation fails the test, it does not conform to at least one of them. Coverage of requirements by tests is checked by machine.

Each test is of one of the following kinds; the kind determines what an implementation must do to pass it. The table gives what a test checks at the reference level; at the language and diagnostic levels some of these assertions are relaxed, and a test may apply only from a given level on ([[ref:sec-conformance-test-suite-levels]]).

| Kind | Passes when |
|---|---|
| `compile` | the entry component compiles without a compile error, and, if the test lists warnings, the multiset of compile warning codes equals that list (an empty list means no warnings) |
| `compile-error` | compiling the entry component fails with a compile error whose code is the expected code |
| `compile-warning` | the entry component compiles, and the multiset of compile warning codes equals the expected list |
| `runtime` | in each applicable mode, the component behaves as the test asserts (below) |
| `ssr` | the server rendering of the component produces the expected HTML |

The kinds `compile`, `compile-error` and `compile-warning` compile only the entry file of the test, and always for the client target (`generate: 'client'`); they say nothing about server compilation.

A `runtime` test runs in up to three **modes**: `client` (`mount` into an empty target), `server` (`render`, comparing the body and, if the test gives one, the head), and `hydrate` (server rendering placed in the target, then `hydrate`). A **module test**, whose entry is a Svelte module (`main.svelte.js` or `main.svelte.ts`) rather than a component, runs in the client and server modes only, never in the hydrate mode; a `.svelte.ts` entry has its erasable TypeScript syntax removed before it is compiled. A runtime test may also assert the runtime error code that mounting, rendering or interaction throws, and the multiset of runtime warning codes emitted, for all modes or per mode. A runtime test that does not list runtime warnings asserts that none are emitted in the client and hydrate modes (at the diagnostic level, none with a code this document defines). Runtime warnings emitted in the server mode are checked only when the test lists them for that mode, or when the test is of kind `ssr`; otherwise they are not asserted.

HTML produced by an implementation is compared with expected HTML after normalization: comments are removed, runs of white space are collapsed, attributes are sorted, class names that the implementation identifies as CSS scoping classes are removed, text directly inside SVG elements other than `text` and `tspan` is removed, and empty `style` attributes are removed. Consequently, tests cannot observe comments in the DOM or in server-rendered HTML, insignificant white space, attribute order, scoping class names, text nodes directly inside SVG elements other than `text` and `tspan`, or the presence of an empty `style` attribute, and this document leaves these implementation-defined (Annex E) unless a clause states otherwise.

Tests use only the public modules of the runtime and documented compile options; they never inspect generated code.

## Tests of the front matter {#sec-requirement-markers-front}

The tests of the requirements of the front matter (areas `notation` and `conformance`) are in `tests/suite/00-front`. Most of them exercise the predefined nonterminals and external nonterminals through the constructs that use them; the construct itself is specified in its own clause.

- [[req:notation.tests.whitespace-insignificant]] Two components that differ only in the amount or kind of white space matched by `_` or `__`, and for which IsTypeScriptSource ([[ref:sec-istypescriptsource]]) gives the same result, MUST have the same observable behavior, unless an early error of a construct forbids white space at a position where they differ (for example `block_unexpected_character`, [[ref:notation.ws.optional]]), in which case the component with white space at that position is rejected.
