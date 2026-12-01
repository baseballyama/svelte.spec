---
id: sec-normative-references
title: Normative references
---

The following documents are referred to in the text in such a way that some or all of their content constitutes requirements of this document. For dated references, only the edition cited applies. For undated references, the latest edition of the referenced document (including any amendments) applies; where a behavior of the reference implementation depends on the edition, the edition is stated in the clause that relies on it.

## ECMAScript {#sec-normative-references-ecma262}

ECMA-262, *ECMAScript Language Specification*, 16th edition (ECMAScript 2025). [https://tc39.es/ecma262/2025/](https://tc39.es/ecma262/2025/)

The grammar of embedded JavaScript is the ECMAScript 2025 syntactic grammar ([[ref:sec-external-nonterminals]]). Runtime semantics refer to ECMA-262 abstract operations by name.

## HTML {#sec-normative-references-html}

WHATWG, *HTML Living Standard*. [https://html.spec.whatwg.org/multipage/](https://html.spec.whatwg.org/multipage/)

In particular: [void elements](https://html.spec.whatwg.org/multipage/syntax.html#void-elements), [optional tags](https://html.spec.whatwg.org/multipage/syntax.html#optional-tags), [named character references](https://html.spec.whatwg.org/multipage/named-characters.html#named-character-references), [the `template` element](https://html.spec.whatwg.org/multipage/scripting.html#the-template-element), [custom elements](https://html.spec.whatwg.org/multipage/custom-elements.html), [boolean attributes](https://html.spec.whatwg.org/multipage/common-microsyntaxes.html#boolean-attributes).

## Infra {#sec-normative-references-infra}

WHATWG, *Infra Living Standard*. [https://infra.spec.whatwg.org/](https://infra.spec.whatwg.org/)

In particular: [ASCII case-insensitive](https://infra.spec.whatwg.org/#ascii-case-insensitive) (used by the case-insensitive literals of [[ref:sec-grammar-notation-expressions]]), [ASCII whitespace](https://infra.spec.whatwg.org/#ascii-whitespace), and [code point](https://infra.spec.whatwg.org/#code-point).

## SVG and MathML {#sec-normative-references-svg-mathml}

- W3C, *Scalable Vector Graphics (SVG) 2*. [https://www.w3.org/TR/SVG2/](https://www.w3.org/TR/SVG2/)
- W3C, *MathML Core*. [https://www.w3.org/TR/mathml-core/](https://www.w3.org/TR/mathml-core/)

They define the SVG and MathML elements that a component may contain, which are created in the SVG namespace and the MathML namespace (the `namespace` compile option and `<svelte:options namespace>` select the namespace of the template, [[ref:sec-markup]]). Where an element is used in HTML syntax, the [foreign elements](https://html.spec.whatwg.org/multipage/syntax.html#foreign-elements) rules of the HTML Standard apply.

## DOM {#sec-normative-references-dom}

WHATWG, *DOM Living Standard*. [https://dom.spec.whatwg.org/](https://dom.spec.whatwg.org/)

In particular: [node trees](https://dom.spec.whatwg.org/#trees), [insert](https://dom.spec.whatwg.org/#concept-node-insert), [remove](https://dom.spec.whatwg.org/#concept-node-remove), [events and event dispatch](https://dom.spec.whatwg.org/#events), and [namespaces](https://dom.spec.whatwg.org/#namespaces).

## CSS {#sec-normative-references-css}

- W3C, *CSS Syntax Module Level 3*. [https://www.w3.org/TR/css-syntax-3/](https://www.w3.org/TR/css-syntax-3/)
- W3C, *Selectors Level 4*. [https://www.w3.org/TR/selectors-4/](https://www.w3.org/TR/selectors-4/)
- W3C, *CSS Cascading and Inheritance Level 5* (for `@layer` and cascade origin). [https://www.w3.org/TR/css-cascade-5/](https://www.w3.org/TR/css-cascade-5/)
- W3C, *CSS Nesting Module*. [https://www.w3.org/TR/css-nesting-1/](https://www.w3.org/TR/css-nesting-1/)
- W3C, *CSS Animations Level 1* (for `@keyframes` names). [https://www.w3.org/TR/css-animations-1/](https://www.w3.org/TR/css-animations-1/)

## Web Animations {#sec-normative-references-web-animations}

W3C, *Web Animations*. [https://www.w3.org/TR/web-animations-1/](https://www.w3.org/TR/web-animations-1/)

Transitions and animations are specified in terms of `Element.animate` and the animation objects it returns.

## Accessibility {#sec-normative-references-aria}

W3C, *Accessible Rich Internet Applications (WAI-ARIA) 1.2*. [https://www.w3.org/TR/wai-aria-1.2/](https://www.w3.org/TR/wai-aria-1.2/)

The accessibility warnings (`a11y_*`) use the roles, states and properties of WAI-ARIA 1.2, and the implicit role mapping of *HTML Accessibility API Mappings* ([https://www.w3.org/TR/html-aam-1.0/](https://www.w3.org/TR/html-aam-1.0/)).

## Unicode {#sec-normative-references-unicode}

The Unicode Standard and Unicode Standard Annex #31, *Unicode Identifiers and Syntax*. [https://www.unicode.org/reports/tr31/](https://www.unicode.org/reports/tr31/)

The properties `ID_Start` and `ID_Continue` and the General Category `Lu` are used by [[ref:sec-identifier]] and the external nonterminals. The version of Unicode is implementation-defined (Annex E).

## RFC 2119 and RFC 8174 {#sec-normative-references-rfc2119}

IETF, *Key words for use in RFCs to Indicate Requirement Levels* (BCP 14: RFC 2119 and RFC 8174). The key words MUST, MUST NOT, SHOULD, SHOULD NOT and MAY are interpreted as described there when, and only when, they appear in all capitals.

## Informative references {#sec-informative-references}

The following documents are referenced for information only:

- Microsoft, *TypeScript Language*. [https://www.typescriptlang.org/docs/](https://www.typescriptlang.org/docs/). The TypeScript syntax accepted in components whose script has `lang="ts"` is described informatively; the exact set of accepted TypeScript syntax is implementation-defined beyond what the conformance suite exercises ([[ref:sec-external-nonterminals-ecmascript-parser]]).
- The Svelte documentation, [https://svelte.dev/docs/svelte](https://svelte.dev/docs/svelte). It is a tutorial and reference for users, not a specification.
- ECMA-262 clause 5, *Notational Conventions*, whose conventions this document adapts ([[ref:sec-algorithm-conventions]]).
- B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*, POPL 2004, which defines the grammar formalism adapted in [[ref:sec-grammar-notation]].
