---
id: sec-style-early-errors
title: Global selectors and early errors
---

The style sheet of a component is scoped ([[ref:sec-scoped-styles]]). Two pseudo-classes that are not part of CSS opt out of scoping:

- `:global(...)`, with an argument list, marks the selectors of its argument list as global: they are matched against any element of the document, as if `:global(` and `)` were absent;
- a bare `:global` (without arguments) starts a **global block**. In `:global { ... }` and `X :global { ... }`, the rules nested in the block are global; in `X :global Y` (and `X :global.y`), the part of the complex selector after `:global` is global.

This clause defines the static properties of selectors that the rest of the chapter uses, and the early errors for misuse of these pseudo-classes, of the nesting selector `&`, and of leading combinators.

## Static semantics {#sec-global-selectors-static}

### IsUnscopedPseudoClass ( s ) {#sec-isunscopedpseudoclass}

```algorithm
IsUnscopedPseudoClass(s)
1. If s is not a pseudo-class selector, return false.
2. If s has no arguments, return true.
3. If every relative selector r of every complex selector of the arguments of s satisfies IsGlobalRelativeSelector(r), return true.
4. If the name of s is "has", "is" or "where", return false.
5. If the name of s is "not", return true if every complex selector of the arguments of s consists of exactly one relative selector, and false otherwise.
6. Return true.
```

An unscoped pseudo-class does not need the scope of the component to be meaningful: `:hover`, `:nth-child(2n)`, and `:not(.x)` are unscoped, while `:is(.x)`, `:has(.x)` and `:not(.a .b)` are scoped, because their arguments refer to other elements of the component.

### IsGlobalRelativeSelector ( r ) {#sec-isglobalrelativeselector}

```algorithm
IsGlobalRelativeSelector(r)
1. Let first be the first simple selector of r.
2. If first is not a pseudo-class selector named "global", return false.
3. If first has no arguments (it is a bare :global), return true.
4. Return true if every simple selector of r is a pseudo-element selector or satisfies IsUnscopedPseudoClass, and false otherwise.
```

`:global(.x)`, `:global(.x):hover` and `:global(.x)::before` are global relative selectors; `:global(.x).y` and `:global(.x):has(.y)` are not (the `.y` is scoped).

### Global blocks {#sec-global-blocks}

A relative selector **starts a global block** if its first simple selector is a bare `:global`. A rule is a **global block rule** if some relative selector of its selector list starts a global block (and the selector list has no early error below). A global block rule whose selector list consists of a single complex selector consisting of a single relative selector consisting of a single bare `:global` is a **lone global block** (`:global { ... }`).

In a complex selector of the selector list of a rule (not of pseudo-class arguments), every relative selector that follows a relative selector that starts a global block is **after a global block**.

### IsGlobalLikeRelativeSelector ( r ) {#sec-isgloballikerelativeselector}

```algorithm
IsGlobalLikeRelativeSelector(r)
1. If r is after a global block, return true.
2. If every simple selector of r is a pseudo-class or pseudo-element selector, and the first simple selector of r is the pseudo-class :host, or a pseudo-element named view-transition, view-transition-group, view-transition-old, view-transition-new or view-transition-image-pair, return true.
3. If r contains a pseudo-class selector named "root" and does not contain a pseudo-class selector named "has", return true.
4. Return false.
```

A global-like relative selector matches elements outside the component (`:root`, `:host`, view-transition pseudo-elements) and is never scoped. In `:root:has(.x)`, `.x` is scoped, so `:root:has(.x)` is not global-like ([[ref:sec-scoped-styles]]).

A complex selector is **global** if each of its relative selectors satisfies IsGlobalRelativeSelector or IsGlobalLikeRelativeSelector. A rule **has global selectors** if some complex selector of its selector list is global, and **has local selectors** if some complex selector of its selector list is not global.

## Static semantics: early errors {#sec-style-early-errors-list}

In this section, a complex selector is **in pseudo-class arguments** if it is an element of the arguments of a pseudo-class selector, and **at the top level** if it is an element of the selector list of a rule. Complex selectors in the arguments of a pseudo-element selector (such as `::slotted(> a)`) are not examined by the early errors of this section.

### Bare :global {#sec-style-early-errors-global-block}

For each complex selector of the selector list of a rule, and each relative selector r of it:

- [[req:css.global-block.modifier-start]] It is a compile error with code `css_global_block_invalid_modifier_start` if r starts a global block, r has more than one simple selector, r is the first relative selector of the complex selector, and the rule has no parent rule (`:global.x { ... }` at the top level).
- [[req:css.global-block.modifier]] It is a compile error with code `css_global_block_invalid_modifier` if r contains a bare `:global` and the first bare `:global` of r is not its first simple selector (`.x:global`, `.x:global:global`). Only the first bare `:global` of r is examined: when r starts with a bare `:global`, a later bare `:global` in r is not an error (`div :global:global`, `.x :global.y:global`).
> NOTE: The reference implementation removes only the first bare `:global` of r when it computes the effective selector, so the later `:global` remains in the CSS passed to the browser, which then ignores the rule. The effective style of such a rule is therefore not portable.

- [[req:css.global-block.combinator]] It is a compile error with code `css_global_block_invalid_combinator` if r starts a global block and its combinator is `>`, `+`, `~` or `||` (`.x > :global`).
- [[req:css.global-block.list]] It is a compile error with code `css_global_block_invalid_list` if r is a lone `:global` (its complex selector consists only of r, and r consists only of a bare `:global`) and the selector list has more than one complex selector (`:global, .x { ... }`).
- [[req:css.global-block.list-mixed]] It is a compile error with code `css_global_block_invalid_list` if the rule is a global block rule and some complex selector of its selector list has no relative selector that starts a global block (`.x :global, .y { ... }`). Selector lists in which every complex selector contains a bare `:global` (`:global .x, :global .y`) are allowed.
- [[req:css.global-block.declaration]] It is a compile error with code `css_global_block_invalid_declaration` if the rule is a lone global block whose selector list has exactly one complex selector and its block contains a declaration (`:global { color: red }`). A global block with a selector before `:global` (`.x :global { color: red }`) may contain declarations.

> NOTE: The reference implementation applies [[ref:css.global-block.list-mixed]] only to complex selectors that follow the first one that contains `:global`: it accepts `.y, .x :global { ... }` while it rejects `.x :global, .y { ... }`. This is a regression of sveltejs/svelte#15762 (commit a051f96ed607751f502dadcd9cbaff1bf880b15f), released in 5.27.0: before it, every selector list with a `:global` block and more than one complex selector was rejected, and it was meant to allow only lists in which every complex selector contains `:global`, as the documentation of the error says ("cannot be part of a selector list with entries that don't contain `:global`"). In the accepted order, `.y, .x :global { z { ... } }` leaves `z` unscoped inside `.y` too. It is unchanged on the main branch of sveltejs/svelte as of 2026-12-01. This specification requires both orders to be rejected; the test `17-styling/global-block-list-mixed-order` is an expected failure of the reference.

For each nesting selector `&`:

- [[req:css.global-block.nested-modifier-start]] It is a compile error with code `css_global_block_invalid_modifier_start` if the parent rule of the rule containing the nesting selector is a lone global block that has no parent rule (`:global { &.x { ... } }`). Inside a global block that has a selector before `:global` (`div :global { &.x { ... } }`), or inside a lone global block nested in another rule (`div { :global { &.x { ... } } }`), a nesting selector is allowed.

For each complex selector c in pseudo-class arguments:

- [[req:css.global-block.placement]] It is a compile error with code `css_global_block_invalid_placement` if the first relative selector of c that satisfies IsGlobalRelativeSelector starts with a bare `:global` (`:is(:global)`, `:has(a :global)`). `:global(...)` with arguments may be used inside pseudo-class arguments (`:is(:global(.a))`).

### :global(...) {#sec-style-early-errors-global-function}

For each complex selector c (at the top level or in pseudo-class arguments), let g be the first relative selector of c that satisfies IsGlobalRelativeSelector, if any.

- [[req:css.global.placement]] It is a compile error with code `css_global_invalid_placement` if g exists, the first simple selector of g has arguments, g is neither the first nor the last relative selector of c, and some relative selector after g does not satisfy IsGlobalRelativeSelector (`.a :global(.b) .c`). A sequence of global relative selectors may end the complex selector (`.a :global(.b) :global(.c)`), and a global relative selector may begin it (`:global(.a) .b`).

For each relative selector r and each simple selector s of r that is a `:global` pseudo-class (with or without arguments), at position i (counting from 0) in r:

- [[req:css.global.selector-list]] It is a compile error with code `css_global_invalid_selector_list` if s has arguments, the first simple selector of the first relative selector of the first complex selector of its argument list is a type selector (including `*`), and i is not 0 (`.foo:global(div)`).
- [[req:css.global.type-after]] It is a compile error with code `css_type_selector_invalid_placement` if the simple selector at position i + 1 of r is a type selector (`:global(.a)p`, `:global(.a)*`).
- [[req:css.global.selector]] It is a compile error with code `css_global_invalid_selector` if s has an argument list with more than one complex selector, and either c has more than one relative selector or r has more than one simple selector (`div :global(a, b)`, `:global(a, b):hover`). A `:global(...)` that is the whole complex selector may have several complex selectors in its argument list (`:global(a, b)`).

### The nesting selector {#sec-style-early-errors-nesting}

- [[req:css.nesting.placement]] It is a compile error with code `css_nesting_selector_invalid_placement` if a nesting selector `&` occurs (anywhere, including in pseudo-class arguments, but not in pseudo-element arguments) in a rule that has no parent rule, unless the selector list of the rule consists of exactly one complex selector whose first relative selector consists of exactly one simple selector, which is a `:global(...)` whose argument list's first complex selector's first relative selector begins with this nesting selector (`:global(&)`, `:global(&.x) div`).

> NOTE: A rule inside an at-rule inside a rule has a parent rule; `div { @media screen { & { ... } } }` is allowed, while `@media screen { & { ... } }` at the top level is not.

### Leading combinators {#sec-style-early-errors-combinator}

- [[req:css.selector.leading-combinator]] It is a compile error with code `css_selector_invalid` if the first relative selector of a complex selector has a combinator, the complex selector is not in pseudo-class arguments, and its rule has no parent rule (`> p { ... }` at the top level, also inside a top-level at-rule such as `@media` or `@keyframes`). A nested rule (`p { > span { ... } }`) and pseudo-class arguments (`:has(> span)`) may begin with a combinator.

When a style sheet has several early errors, the component is rejected with the code of one of them; which one is implementation-defined (Annex E).
