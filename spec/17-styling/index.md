---
id: sec-styling
title: Styling
---

A component may contain one top-level `style` element ([[ref:sec-style-element]]). Its content is the **style sheet of the component**. Unlike a `style` element in an HTML document, the style sheet of a component is **scoped**: by default its rules apply only to elements that the component itself renders. This chapter specifies:

- the syntax of the style sheet, as a parsing expression grammar whose goal symbol `Css` defines the external nonterminal `@StyleSheet` ([[ref:sec-style-sheet-syntax]]);
- the early errors for selectors that use the Svelte-specific pseudo-classes `:global(...)` and `:global`, and for misplaced nesting selectors and combinators ([[ref:sec-style-early-errors]]);
- the static analysis that decides, for each selector and each element of the template, whether the selector might apply to the element; this analysis determines which elements are styled and which selectors are reported as unused with the warning `css_unused_selector` ([[ref:sec-css-selector-analysis]]);
- the meaning of a scoped style sheet at runtime: which elements each rule matches, and with which specificity ([[ref:sec-scoped-styles]]);
- the scoping of `@keyframes` names ([[ref:sec-css-keyframes]]);
- how the style sheet reaches the document: returned as separate CSS, or injected by the component ([[ref:sec-css-output]]);
- `style` elements that are not at the top level, which are ordinary elements and are not scoped ([[ref:sec-nested-style-elements]]);
- CSS custom properties passed to components ([[ref:sec-component-custom-properties]]).

The CSS language itself (cascading, selector matching, specificity, at-rules, custom properties) is that of the CSS specifications ([[ref:sec-normative-references-css]]). This chapter defines only how a component's style sheet differs from the same style sheet placed in the document.

## Terms {#sec-styling-terms}

The **elements of a component** are the `RegularElement` and `svelte:element` nodes of its template, including those inside blocks and inside snippets declared in the component, but excluding elements of other components (even when the component passes them as children or snippets to another component), elements created by `{@html ...}` tags, and elements inside `svelte:head` ([[ref:sec-css-selector-analysis]] states the exact set). At runtime, an **element instance** of an element of a component is a DOM element created by a component instance for that element.

The **component scope** of a component that has a style sheet is an abstract marker, unique to that component (shared by all of its instances, distinct from the scope of every other component). An element instance **bears** the scope of a component when the component's analysis marks the corresponding element of the component as **scoped** ([[ref:sec-css-scoped-elements]]).

> NOTE: The reference implementation represents a component scope as a class name (such as `svelte-1x2y3z`) that it adds to the `class` attribute of the scoped elements, and represents a scoped selector by adding that class to it. The class name is implementation-defined (Annex E) and is removed from HTML before comparison by the conformance suite. Because the class name is part of the `class` attribute, attribute selectors on `class` that test its whole value see it: `[class="a"]` is used for `<p class="a">`, since the analysis compares the value in the template ([[ref:sec-attributemightmatch]]), but it never matches the element instance, whose value is `a svelte-1x2y3z`. Which attribute selectors on the attribute that represents the scope match an element instance that bears the scope is implementation-defined (Annex E); class selectors and attribute selectors with the `~=` matcher are not affected.
