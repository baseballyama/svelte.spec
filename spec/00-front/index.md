---
id: sec-introduction
title: Introduction
---

This document defines the Svelte 5 language: the syntax and static semantics of Svelte components (`.svelte` files) and Svelte modules (`.svelte.js` and `.svelte.ts` files), the observable runtime behavior of the code a compiler produces from them on the client and on the server, and the public runtime library modules (`svelte`, `svelte/reactivity`, `svelte/store`, and the others listed in [[ref:sec-scope]]).

It is written in the style of ECMA-262. Like ECMA-262 it is accompanied by a conformance test suite, in the style of test262, in which every normative requirement of this document is exercised by at least one test ([[ref:sec-requirement-markers]]).

## Purpose {#sec-introduction-purpose}

The purpose of this document is to define Svelte 5 precisely enough that an independent compiler and runtime can be built from it alone, and to make the definition checkable by machine:

- the grammar is written in a formal notation ([[ref:sec-grammar-notation]]) that is extracted from this document and run as a parser against the reference implementation;
- every normative requirement is marked ([[ref:sec-requirement-markers]]) and is covered by the conformance suite;
- core reactivity algorithms have formal models (Annex D).

The reference implementation is the npm package `svelte` at the version pinned by the repository that contains this document (5.59.2 for this edition). Where the documentation of Svelte and the behavior of the reference implementation differ, this document follows the reference implementation, except where a NOTE states that the reference behavior is considered a defect.

## Relationship to other specifications {#sec-introduction-relationship}

A Svelte component is a superset of an HTML fragment in which JavaScript expressions, control-flow blocks and directives are embedded. This document therefore builds on, and does not restate, the following specifications ([[ref:sec-normative-references]]):

- **ECMA-262** defines the syntax and semantics of every JavaScript expression, statement, pattern and module embedded in a component, and of the JavaScript that a component's script runs. This document adds runes (`$state`, `$derived`, `$effect`, `$props`, ...) as compile-time constructs whose syntax is ECMAScript call syntax and whose semantics this document defines. Abstract operations of ECMA-262 (SameValue, Call, ToString, ...) are used by name.
- **HTML** defines the elements, attributes, the parsing of character references, the void elements, and the rules for omitted end tags that the markup of a component follows. The markup grammar of this document is not the HTML tokenizer: it describes the language accepted by a Svelte compiler, which differs from HTML in several places (for example, attribute values may contain expression tags, and `{` starts a tag in text).
- **DOM** defines the tree that a component creates and mutates on the client. Runtime semantics are stated in terms of DOM operations (insert, remove, set an attribute, dispatch an event).
- **CSS** (Syntax, Selectors, Cascade) defines the style sheets of components. This document defines how selectors in a component's style sheet are scoped to the component.
- **WAI-ARIA** defines the roles and attributes that the accessibility warnings check.

## Organization of this document {#sec-introduction-organization}

The front matter ([[ref:sec-scope]], [[ref:sec-conformance]], [[ref:sec-normative-references]], [[ref:sec-terms-and-definitions]] and the notational conventions starting at [[ref:sec-grammar-notation]]) defines the vocabulary and notation used by the rest of the document.

The chapters that follow define, in order: the source text of components and modules and how a component's mode is determined; markup; scoping; the runes for state, derived values, effects and props; the reactivity model that all runtime semantics are built on; asynchronous rendering; control-flow blocks; template tags; bindings; events; transitions and animations; the other element directives; components; special elements; styling; server rendering and hydration; custom elements; custom renderers; and the standard library modules.

The annexes are: Annex A, the collected grammar (generated from the grammar blocks of this document); Annex B, legacy mode (normative); Annex C, the catalogue of diagnostics; Annex D, formal models (informative); and Annex E, the list of implementation-defined aspects.

> NOTE: Clause numbers are assigned when the document is rendered. Cross references in the source of this document use clause ids such as `sec-grammar-notation`.
