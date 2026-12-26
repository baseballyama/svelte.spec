---
id: sec-css-keyframes
title: Keyframes
---

The name of a `@keyframes` rule is global in CSS. In a component's style sheet, keyframes names are scoped to the component unless they opt out.

## Static semantics {#sec-css-keyframes-static}

A **keyframes at-rule** is an at-rule whose name, ASCII-lowercased and after removing a leading `-webkit-`, `-moz-`, `-o-` or `-ms-` prefix, is `keyframes` (at-rule names are ASCII case-insensitive in CSS, [CSS Syntax, at-rules](https://www.w3.org/TR/css-syntax-3/#at-rule)). The **name** of a keyframes at-rule is its prelude without comments and surrounding white space.

The **local keyframes names** of a component are the names of its keyframes at-rules, at any depth (including inside other at-rules and rules), except:

- names that begin with `-global-`;
- keyframes at-rules inside the block of a global block rule ([[ref:sec-global-blocks]]).

## Effective keyframes {#sec-css-keyframes-effective}

In the effective style sheet ([[ref:sec-effective-style-sheet]]):

1. The name of a keyframes at-rule whose name begins with `-global-` is that name without the `-global-` prefix, wherever the at-rule is (also inside a global block).
2. The name of a keyframes at-rule that is not inside the block of a global block rule and whose name is a local keyframes name is replaced by a **scoped keyframes name**: a name that is the same for every keyframes at-rule and reference with the same local name in the component, and that differs from that local name and from the scoped keyframes names of every other component that must have a different scope ([[ref:css.scope.per-component]]).
3. The names of other keyframes at-rules (inside global blocks, without the prefix `-global-`) are unchanged, also when the same name is a local keyframes name because a keyframes at-rule outside the global blocks has it.
4. In every declaration (in any rule, including global rules and rules in global blocks) whose property, ASCII-lowercased and without a vendor prefix, is `animation` or `animation-name`, each token of the value delimited by white space, `,`, `;`, `}`, a `!` that is not escaped, or a comment, outside strings and comments, that is equal to a local keyframes name is replaced by the corresponding scoped keyframes name. Other tokens, and names that are not local keyframes names (including the names of `-global-` keyframes), are unchanged.

- [[req:css.keyframes.scoped]] A keyframes at-rule of a component MUST be renamed to a scoped keyframes name that differs from the name written in the style sheet, so that it does not apply to animations of elements outside the component that use the written name.
- [[req:css.keyframes.reference]] In `animation` and `animation-name` declarations of the component's style sheet (with or without a vendor prefix, in any letter case), a reference to a local keyframes name MUST refer to the scoped keyframes name, whether the keyframes at-rule appears before or after the declaration. This includes a reference that is directly followed by `!important` or that is next to a comment, and a name that has a comment before it in the at-rule.
- [[req:css.keyframes.per-component]] Two components that define keyframes with the same name and must have different scopes ([[ref:css.scope.per-component]]) MUST get different scoped keyframes names.
- [[req:css.keyframes.global-prefix]] A keyframes at-rule whose name begins with `-global-` MUST define keyframes with the name without that prefix, inside a global block too, which animations anywhere in the document (including other components) can use.
- [[req:css.keyframes.global-block]] A keyframes at-rule inside a global block whose name does not begin with `-global-` ([[ref:css.keyframes.global-prefix]]) MUST keep its name, and references to that name are not rewritten, unless the name is also a local keyframes name (step 4).
- [[req:css.keyframes.unknown]] A reference to a name that is not a local keyframes name MUST be left unchanged.
- [[req:css.keyframes.vendor]] Vendor-prefixed keyframes at-rules (such as `@-webkit-keyframes`), and keyframes at-rules whose name is written in another letter case (such as `@KEYFRAMES`), MUST be scoped like `@keyframes`.
- [[req:css.keyframes.unused-exempt]] Selectors inside keyframes at-rules (`from`, `to`, percentages) MUST NOT be reported with `css_unused_selector`, and the keyframes at-rule is kept in the effective style sheet even if no element of the component uses it, except in the block of a rule that is removed ([[ref:sec-effective-style-sheet]], step 1).

> NOTE: The reference implementation compares the name of the at-rule case-sensitively (`is_keyframes_node` in `phases/css.js`), although it lowercases the property names `animation` and `animation-name`. For `@KEYFRAMES k { from { top: 0 } }`, which a browser reads as keyframes, it keeps the name `k` and treats `from` as a type selector: it reports `css_unused_selector` and comments the keyframe out, so the animation has no keyframes. This is a defect ([[ref:sec-annex-f-keyframes-case]]).

> NOTE: The value of a declaration is the text after its colon, so white space between the property name and the colon does not matter: in `p { animation :k 1s; }` the reference `k` refers to the scoped keyframes name. The reference implementation starts scanning the declaration one character after the end of the property name, assuming the colon is there; with white space before the colon and none after it, it reads `:k` as one token and leaves `k` unchanged, so the declaration refers to keyframes that do not exist. Svelte 4 rewrote the identifiers of the parsed declaration value (`Stylesheet.js`, which handled this case); the character scan was introduced by sveltejs/svelte#10432 (commit 49bfb6b1d641897631ca58d478104e6b4fb50874) to fix sveltejs/svelte#9879 and is unchanged on the main branch of sveltejs/svelte as of 2026-12-01. CSS allows white space before the colon of a declaration ([CSS Syntax, consume a declaration](https://www.w3.org/TR/css-syntax-3/#consume-declaration)). The test `17-styling/keyframes-reference-space-before-colon` is an expected failure of the reference.

> NOTE: The reference implementation skips only spaces between `@keyframes` and the name. With a tab or a line break there it inserts the prefix directly after `@keyframes`, so the at-rule is no keyframes at-rule any more ([[ref:sec-annex-f-keyframes-white-space]]). It also does not recognize strings when it scans `animation` and `animation-name` declarations, so it rewrites a word inside a string that is equal to a local keyframes name ([[ref:sec-annex-f-keyframes-string]]). Both are defects.

> NOTE: The reference implementation renames keyframes by prefixing the written name with the component's scope class name. Scoped keyframes names are implementation-defined (Annex E). It renames a quoted keyframes name (`@keyframes "k"`) by inserting the prefix before the quote, which produces an invalid at-rule that the browser ignores; quoted keyframes names are not portable and are not specified here.
