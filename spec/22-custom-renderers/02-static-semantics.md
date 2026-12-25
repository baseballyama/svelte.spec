---
id: sec-custom-renderer-static-semantics
title: Static semantics of custom renderer components
---

Some constructs only make sense with the DOM, and are rejected in custom renderer components. Conversely, the validations that encode rules of HTML do not apply to them, because their elements are not HTML elements. All rules of this clause apply only to custom renderer components; a DOM component is validated as specified elsewhere in this document, whether or not the feature is enabled.

## Static semantics: early errors {#sec-custom-renderer-early-errors}

It is a compile error with code `incompatible_with_custom_renderer` if a custom renderer component contains any of the following:

- [[req:renderer.restrict.bind-element]] a `bind:` directive ([[ref:sec-bind-directive]]) on a regular element or on `<svelte:element>`, including `bind:this`;
- [[req:renderer.restrict.transition]] a `transition:`, `in:` or `out:` directive ([[ref:sec-transition-directive]]);
- [[req:renderer.restrict.animate]] an `animate:` directive ([[ref:sec-animate-directive]]);
- [[req:renderer.restrict.on-directive]] an `on:` directive, in runes mode or in legacy mode (Annex B);
- [[req:renderer.restrict.special-elements]] a `<svelte:head>`, `<svelte:window>`, `<svelte:document>` or `<svelte:body>` element ([[ref:sec-special-elements]]);
- [[req:renderer.restrict.css-injected]] a `css` attribute on its `<svelte:options>` element. The `css: "injected"` compile option, in contrast, is accepted and ignored ([[ref:sec-custom-renderer-css]]);
- an HTML tag `{@html ...}` ([[ref:html-tag.custom-renderer]]).

These errors are reported when the construct is analyzed, in the order in which the compiler encounters the constructs; the `css` attribute is checked before the template.

- [[req:renderer.restrict.dom-components]] A DOM component MUST NOT be rejected with `incompatible_with_custom_renderer`, also when the feature is enabled.
- [[req:renderer.restrict.allowed]] The following MUST be accepted in custom renderer components: `bind:` on components (including `bind:this`), `use:` directives, attachments, `class:` and `style:` directives, `<svelte:element>`, `<svelte:boundary>`, every block and template tag other than `{@html ...}`, components, snippets, and legacy mode (without `on:`).

## Validations that do not apply {#sec-custom-renderer-relaxed-validation}

In a custom renderer component:

- [[req:renderer.static.no-a11y]] the compiler MUST NOT emit accessibility warnings (`a11y_*` codes) for its elements;
- [[req:renderer.static.no-placement]] the HTML content model is not enforced: the compiler MUST NOT throw `node_invalid_placement` for an element, a text node or an expression tag because of its parent element (for example `<a>` inside `<a>`, or text directly inside `<table>`), and MUST NOT emit the warning `node_invalid_placement_ssr` for an element whose placement is invalid through a block (for example `<div>` inside an `{#if}` block inside `<p>`);
- [[req:renderer.static.no-self-closing-warning]] the compiler MUST NOT emit `element_invalid_self_closing_tag` for a self-closing element;
- [[req:renderer.static.no-attribute-name-warnings]] the compiler MUST NOT emit `attribute_avoid_is` for an `is` attribute, nor `attribute_invalid_property_name` for attribute names such as `className` or `htmlFor`;
- [[req:renderer.static.textarea]] a `textarea` element is an ordinary element: it MUST NOT be an error (`textarea_invalid_content`) for it to have both a `value` attribute and children, and its children are rendered as its children, without the line feed that starts its content as written ([[ref:markup.whitespace.pre-newline]]).

> NOTE: The reference implementation keeps the leading line feed when an expression tag follows it, directly or after more text: `clean_nodes` (`3-transform/utils.js`) removes a first text node that is exactly one line feed only for `pre`, and for other text it relies on the HTML parser or on the template of the renderer, which do not see text next to an expression tag. This is a defect (Annex F); the test `22-custom-renderers/textarea-leading-line-feed` is an expected failure.

The restrictions of the markup that are part of parsing, such as the automatic closing of a `p` element by a following block-level start tag ([[ref:sec-elements]]), still apply: parsing does not depend on the renderer.

## CSS {#sec-custom-renderer-css}

The `<style>` element of a custom renderer component is analyzed and scoped as in any other component ([[ref:sec-scoped-styles]]).

- [[req:renderer.css.scoping-class]] The scoping class MUST be added to the `class` attribute of the elements that the style sheet may match, as for a DOM component, and is passed to the renderer as part of that attribute ([[ref:renderer.attr.class]]).
- [[req:renderer.css.not-injected]] The styles of a custom renderer component MUST NOT be injected into the document, even when the `css` compile option is `"injected"`: in that case the CSS is returned by the compiler as with `css: "external"`. This also holds for a custom renderer component compiled as a custom element ([[ref:renderer.ce.crossing]]): its styles are not injected into its shadow root.

> NOTE: The reference implementation injects the styles of a custom renderer component compiled as a custom element (styles are always injected for custom elements), and passes the node of the custom renderer at which the component is rendered to the DOM operation that finds the shadow root, which throws a `TypeError` when the custom element is created. This is a reference bug (the analysis added by sveltejs/svelte#19314, which ignores injected styles for custom renderer components because "their nodes aren't in the document", covers the `css` option but not custom elements; `inject_styles` in `2-analyze/index.js`, commit 8720544ff, still the same on main at bb1b2017a; the documentation states that the styles of custom renderer components are not injected; that the styles are not injected, rather than injected into the shadow root or the combination rejected, is inferred from this); the test `custom-element-style-not-injected` checks the intended behavior.
