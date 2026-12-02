---
id: sec-diagnostic-codes
title: Diagnostic codes
---

This document identifies every diagnostic by a **code**. Codes are normative; the messages that accompany them are not (Annex E). The complete catalogue of codes is Annex C ([[ref:sec-annex-c-diagnostics]]); each code is defined by the clause that states when it is produced.

- [[req:conformance.diag.code-form]] Every code consists of a lower-case ASCII letter followed by lower-case ASCII letters, digits and `_` (the regular expression `^[a-z][a-z0-9_]*$`).

There are four kinds of diagnostics: compile errors, compile warnings, runtime errors and runtime warnings. In addition, a few clauses require development-mode diagnostics that are reported through other channels ([[ref:sec-diagnostic-codes-other]]).

That a compile error occurs, and that a runtime error is thrown, belong to the language level; codes, warnings and the requirements of this clause belong to the diagnostic level ([[ref:sec-conformance-levels-assignment]]). An implementation with language conformance therefore need not report codes at all, and need not report warnings.

## Codes not defined by this document {#sec-diagnostic-codes-implementation}

At the language and diagnostic levels, an implementation may report compile warnings and emit runtime warnings of its own, provided their codes are not codes that this document defines (Annex C): a warning with a code this document defines is reported exactly where this document requires it ([[ref:conformance.compiler.no-other-warnings]], [[ref:conformance.runtime.no-other-warnings]]). At the reference level, no such warning is reported ([[ref:conformance.compiler.no-implementation-warnings]], [[ref:conformance.runtime.no-implementation-warnings]]).

## Compile errors {#sec-diagnostic-codes-compile-errors}

A **compile error** is the rejection of a component or Svelte module by the compiler. It is either a syntax error ([[ref:sec-grammar-notation-syntax-errors]]) or an early error. When a component is rejected, no compiled output is produced.

- [[req:conformance.diag.compile-error]] A compile error MUST be reported in a way that allows its code to be determined. In the reference implementation, `compile` and `compileModule` throw an object whose `code` property is the code.

The syntax error codes used as defaults by the notation are:

| Code | Default use |
|---|---|
| `expected_token` | a required literal terminal is absent ([[ref:notation.syntax-error.expected-token]]); also a mismatched bracket during bracket matching |
| `expected_whitespace` | `__` is required and not present ([[ref:notation.syntax-error.expected-whitespace]]) |
| `expected_identifier` | `Identifier` is required and no identifier starts at the position ([[ref:notation.identifier.error-expected]]) |
| `unexpected_reserved_word` | a template reserved word is used where `Identifier` is required ([[ref:notation.identifier.error-reserved]]) |
| `expected_pattern` | `@Pattern` is required and the text cannot start a pattern ([[ref:notation.external.pattern.error-expected]]) |
| `js_parse_error` | the ECMAScript parser rejects embedded ECMAScript ([[ref:notation.syntax-error.js-parse-error]]); also a syntax error in a component without `lang="ts"` that parses as TypeScript ([[ref:notation.syntax-error.ts-retry]]) |
| `unterminated_string_constant` | a string or template literal is not closed during bracket matching ([[ref:notation.external.bracket-matching.unterminated-string]]) |
| `unexpected_eof` | the end of the source text is reached inside a construct, where the clause of the construct specifies it; also an unterminated bracket during bracket matching |

## Compile warnings {#sec-diagnostic-codes-compile-warnings}

A **compile warning** is a diagnostic reported for an accepted component or module. Compile warnings do not change the compiled output's behavior.

- [[req:conformance.diag.compile-warning]] A compile warning MUST be reported in a way that allows its code to be determined. In the reference implementation, the result of `compile` has a `warnings` array whose elements have a `code` property.

Compile warnings may be suppressed by the user, for example with `svelte-ignore` comments or the `warningFilter` compile option; the clauses that define those mechanisms specify the effect on the reported warnings ([[ref:sec-annex-c-diagnostics]]). Suppressed warnings are not reported.

## Runtime errors {#sec-diagnostic-codes-runtime-errors}

A **runtime error** is an exception thrown by the runtime, or by compiled code, because of a condition this document identifies, such as an invalid argument to a runtime function, a misuse of a lifecycle function, or an infinite update loop.

- [[req:conformance.diag.runtime-error]] A runtime error MUST be an object from which its code can be determined, in development mode and in production mode, whether it is thrown by the client runtime or by the server runtime.

> NOTE: In the reference implementation a runtime error is an `Error`. Errors thrown by the server runtime have `name` `'Svelte error'` and a `message` made of the code, a line feed, a message, a line feed and a URL ending in the code, in both modes. Errors thrown by the client runtime (and the runtime code shared by client and server) have that form in development mode; in production mode their `message` is only a URL that ends in the code. The representation is implementation-defined (Annex E).

A clause that requires a runtime error states whether it is required in both modes or only in development mode. A runtime error required only in development mode is part of the dev-diagnostics profile; in production mode the implementation may throw it, throw a different error, or not detect the condition.

## Runtime warnings {#sec-diagnostic-codes-runtime-warnings}

A **runtime warning** is a diagnostic emitted while code runs, for a condition that does not stop execution.

- [[req:conformance.diag.runtime-warning]] A runtime warning MUST be emitted by a call to `console.warn` from whose arguments its code can be determined. In the reference implementation, the first argument is, in development mode, a string starting with `%c[svelte] ` followed by the code; in production mode, it is a URL ending in the code.
- [[req:conformance.diag.runtime-warning.dev-only]] A runtime warning that a clause specifies as development-only MUST NOT be emitted in production mode.

A clause that requires a runtime warning states whether it is development-only. Warnings not so qualified are emitted in both modes.

> NOTE: For example, `state_snapshot_uncloneable` is development-only, while `hydration_mismatch` is emitted in both modes.

## Other development-mode diagnostics {#sec-diagnostic-codes-other}

Some diagnostics are neither thrown nor emitted with `console.warn`. They have a code, and the clause that requires them specifies how they are reported. The only such diagnostic is `node_invalid_placement_ssr` in server rendering of code compiled with `dev: true`: it is written to `console.error`, and the server rendering adds to its head output a `script` element that logs the same message on the client ([[ref:html.placement.ssr-dev]]). It is part of the dev-diagnostics profile, and it changes the `head` of the server rendering only in development mode. Being a diagnostic, it belongs to the diagnostic level, including the `script` element it adds to the head ([[ref:sec-conformance-levels-assignment]]).

> NOTE: The compile warning with the same code `node_invalid_placement_ssr` ([[ref:html.placement.block-warning]]) is a different diagnostic: a compile warning reported in both modes.
