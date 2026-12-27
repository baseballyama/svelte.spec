---
id: sec-component-custom-properties
title: Component custom properties
---

An attribute of a component (a `ComponentElement`, `svelte:component` or `svelte:self`, [[ref:sec-components]]) whose name starts with `--` is a **custom property attribute**. It is not a prop of the component: it sets a CSS custom property on a wrapper element around the content of the component.

## Runtime semantics: client {#sec-component-custom-properties-client}

When a component has at least one custom property attribute, it is rendered inside a **wrapper element**:

- if the namespace of the position of the component is SVG, a `g` element in the SVG namespace, without other attributes;
- otherwise, an element `svelte-css-wrapper`, in the namespace of the position (HTML, or MathML inside MathML content), whose `style` attribute initially is `display: contents`.

The namespace of the position is the namespace of the fragment that contains the component ([[ref:sec-namespaces]]), including the namespace inferred for a component root fragment: a component at the top level of a template whose other regular elements are all SVG elements (`<svg>...</svg><C --x="1" />`) is in an SVG position, and its wrapper is a `g` element.

> NOTE: When such a `g` wrapper is not inside an `svg` element, the server output `<g style="...">` is parsed by the HTML parser as an element in the HTML namespace, so it differs from the SVG `g` element that the client creates, and the reference reports `hydration_mismatch` when hydrating it.

The content of the component is rendered inside the wrapper element. A render effect ([[ref:sec-effects]]) keeps the custom properties up to date: for each custom property attribute, in order, if its value is `null`, `undefined` or the empty string, the property is removed from the wrapper's inline style (`style.removeProperty`); otherwise it is set to the value (`style.setProperty`). The effect re-runs when the values of the attributes change.

Two cases are implementation-defined (Annex E), on the client and in server rendering: a value that is an Object whose String is empty, such as `[]`, and a custom property attribute whose name contains a code point that is not an [ident code point](https://www.w3.org/TR/css-syntax-3/#ident-code-point), such as `--a&b`. The requirements below do not apply to them.

- [[req:css.custom-property.not-prop]] A custom property attribute MUST NOT be passed to the component as a prop.
- [[req:css.custom-property.wrapper]] A component with at least one custom property attribute, in HTML, MUST be rendered inside a `svelte-css-wrapper` element whose inline style has `display: contents` and the custom properties; a component without custom property attributes has no wrapper.
- [[req:css.custom-property.svg]] In SVG, the wrapper MUST be a `g` element whose inline style has the custom properties (and no `display`).
- [[req:css.custom-property.mathml]] In MathML content, the wrapper MUST be a `svelte-css-wrapper` element in the MathML namespace, with `display: contents` and the custom properties.
- [[req:css.custom-property.inherit]] The custom properties MUST be inherited by the content of the component, so that `var(--name)` in the component's styles resolves to the value passed.
- [[req:css.custom-property.dynamic]] When the value of a custom property attribute changes, the inline style of the wrapper MUST be updated.
- [[req:css.custom-property.dynamic-component]] For a dynamic component (a `ComponentElement` whose name refers to a reactive value, or `svelte:component`), the wrapper MUST stay in place when the rendered component changes, and the new component MUST be rendered inside it and inherit the custom properties.
- [[req:css.custom-property.nullish]] A custom property whose value is `null`, `undefined` or the empty string MUST NOT be set on the wrapper (and is removed if it was set before).

## Runtime semantics: server {#sec-component-custom-properties-server}

- [[req:css.custom-property.server]] Server rendering MUST output the wrapper element around the component's HTML: `<svelte-css-wrapper style="display: contents; ...">` in HTML and MathML positions, or `<g style="...">` in SVG positions, where `...` is `name: value;` for each custom property attribute whose value is not `null`, `undefined` or the empty string, in order, with the value escaped as an attribute value. White space around and between the declarations of the `style` attribute is not significant (Annex E): when no custom property is set, the reference outputs `style="display: contents; "`.

> NOTE: The wrapper element is an element of the DOM: it takes part in selector matching, so a `>` combinator does not match from an element outside the wrapper to the component's root elements.
