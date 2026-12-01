---
id: sec-annex-e-styling
title: Styling
---

## Implementation-defined aspects of styling {#sec-annex-e-styling-list}

- The representation of a component scope: the name of the class that the implementation adds to scoped elements and to scoped selectors, how it is derived (the reference derives it from a hash of the style sheet text, or from the `cssHash` compile option), and where in the `class` attribute it appears ([[ref:sec-styling-terms]], [[ref:sec-scoped-styles]]).
- The text of the CSS returned by the compiler and of injected style sheets: white space, minification, comments, the comments that mark removed (unused or empty) rules, whether rules without an observable effect are removed, and source map comments ([[ref:sec-effective-style-sheet]], [[ref:sec-css-output]]).
- The scoped keyframes names ([[ref:sec-css-keyframes]]), and the result of scoping a keyframes at-rule whose name is a quoted string.
- How an injected style sheet is identified so that it is added only once (the reference uses an `id` attribute on the `style` element), and the position of the injected `style` element among other children of the `head` or shadow root ([[ref:sec-css-output-injected]]).
- Which code is reported when a style sheet has several syntax errors or early errors ([[ref:sec-style-sheet-syntax-errors]], [[ref:sec-style-early-errors-list]]).
- The wording of the messages of `css_empty_declaration`, `css_expected_identifier`, `css_global_block_invalid_combinator`, `css_global_block_invalid_declaration`, `css_global_block_invalid_list`, `css_global_block_invalid_modifier`, `css_global_block_invalid_modifier_start`, `css_global_block_invalid_placement`, `css_global_invalid_placement`, `css_global_invalid_selector`, `css_global_invalid_selector_list`, `css_nesting_selector_invalid_placement`, `css_selector_invalid`, `css_type_selector_invalid_placement` and `css_unused_selector` (the reference includes the text of the unused selector in the message of `css_unused_selector`), and the source positions attached to them.
