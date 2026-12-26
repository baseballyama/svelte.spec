---
id: sec-scoped-styles
title: Scoped styles
---

This clause specifies which elements the rules of a component's style sheet apply to once the style sheet is in the document ([[ref:sec-css-output]]). Each rule is replaced by an **effective rule**, obtained from the analysis results of [[ref:sec-css-selector-analysis]]; the effective rules are ordinary CSS and are interpreted as such by the document ([CSS Cascading and Inheritance](https://www.w3.org/TR/css-cascade-5/), [Selectors Level 4](https://www.w3.org/TR/selectors-4/)), where the class selector `.S` written below matches exactly the element instances that bear the component scope ([[ref:sec-css-scoped-elements]]).

## The effective style sheet {#sec-effective-style-sheet}

The **effective style sheet** of a component is obtained from its style sheet as follows.

1. Each top-level rule and each nested rule that is not nested in the block of a global block rule, and whose selector list has no used complex selector, is removed (with its block).
2. In each remaining selector list (except those of rules nested in the block of a global block rule), the complex selectors that are not used are removed. This applies to the arguments of `:is(...)`, `:where(...)` and `:has(...)` too, also in the selector list of a global block rule. The arguments of `:not(...)` are always used ([[ref:css.analysis.not]]), so none of them is removed.
3. Each rule that is a lone global block (`:global { ... }`) is replaced by the contents of its block.
4. Every other selector list of a rule is replaced by its **effective selector list** ([[ref:sec-effective-selector]]).
5. The content of `@keyframes` at-rules is unchanged, and their names are scoped as specified by [[ref:sec-css-keyframes]]. Declarations are unchanged except for `animation` and `animation-name` declarations ([[ref:sec-css-keyframes]]). Every other at-rule (`@media`, `@supports`, `@layer`, `@container`, `@font-face`, `@import`, `@page`, `@charset`, `@namespace`, and unknown at-rules) is kept, and the rules inside it are processed in the same way.

An implementation MAY additionally remove rules that have no observable effect (rules without declarations whose nested rules are all removed), MAY minify white space, and MAY keep unused rules as comments; none of this is observable.

- [[req:css.scope.unused]] An unused complex selector MUST NOT match any element: a rule applies only through its used complex selectors, even if an element later acquires the classes or attributes that the selector requires.
- [[req:css.scope.unused-removal]] Removing an unused complex selector from a selector list MUST NOT change the effect of the other complex selectors of the list or of the other rules of the style sheet: the rule applies through its used complex selectors, and the following rules apply as specified, whatever the form of the removed complex selector.

> NOTE: The reference implementation keeps removed selectors and rules as comments in CSS output that is not minified (with `css: "external"`, or in development mode). When the removed complex selector is the first of its selector list, is followed by a used one, and starts with `:global(...)`, the opening of its comment is lost (`:global(.y) i, span` becomes `.y i,*/ span.S`); when it is the last of its list, follows a used one, and ends with `:global(...)`, the closing is lost (`div, i:global(.y)` becomes `div.S /* (unused) i.y`). The CSS is then invalid: the rule is dropped, or the comment swallows the block of the rule and the following rules up to the next `*/`. `remove_global_pseudo_class` removes the text `:global(` and `)` with MagicString's `remove`, which also discards the comment text that the selector list visitor attached at those positions. The removal was written so by sveltejs/svelte#10482 (commit cec3540ac2); sveltejs/svelte#15762 (commit a051f96ed6) replaced `remove` by `update` for a bare `:global` "because there could be a closing unused comment at the end", but not for `:global(...)`. It is unchanged on the main branch of sveltejs/svelte as of 2026-12-03. The test `17-styling/scope-unused-global-in-list` is an expected failure of the reference.
- [[req:css.scope.at-rules]] Rules inside conditional group at-rules (`@media`, `@supports`, `@layer`, `@container`) MUST be scoped in the same way as top-level rules.
- [[req:css.scope.at-rules-other]] Every other at-rule, known or unknown, MUST be kept in the effective style sheet with its name and prelude, except in the block of a rule that is removed ([[ref:sec-effective-style-sheet]], step 1). Rules in its block (for example in `@starting-style`) are scoped in the same way as top-level rules; declarations and at-rules in its block (as in `@font-face` or `@page`) are unchanged. An at-rule without a block inside the block of a rule (`div { @apply --x; color: red; }`) is kept and does not affect the other declarations of the rule. The order in which `@layer` statements and `@layer` blocks, also empty ones, declare layers is kept.

> NOTE: The reference takes a rule for empty when its block contains nothing but at-rules with empty blocks, and removes it. For `p { @layer second { } }`, which declares the layer `second` ([CSS Cascading and Inheritance, layer ordering](https://www.w3.org/TR/css-cascade-5/#layer-ordering)), this changes the order of the layers. This is a defect ([[ref:sec-annex-f-css-empty-layer]]).

## Effective selectors {#sec-effective-selector}

### ScopeSelectorList ( list, state ) {#sec-scopeselectorlist}

The effective selector list of the selector list of a rule R is ScopeSelectorList(list, state), where state is a record whose field [[Bumped]] is true if some ancestor rule of R has local selectors ([[ref:sec-global-blocks]]), and false otherwise. ScopeSelectorList applies ScopeComplexSelector to each complex selector of list, in order, with the same state record.

### ScopeComplexSelector ( c, state ) {#sec-scopecomplexselector}

```algorithm
ScopeComplexSelector(c, state)
1. Let before be state.[[Bumped]].
2. For each relative selector r of c, in order, do
   a. If r satisfies IsGlobalRelativeSelector, then
      i. Let g be the first simple selector of r.
      ii. If g has arguments, replace g by the selectors of its argument list, unchanged.
      iii. Else (a bare :global), remove g; if the combinator of r is the descendant combinator, also remove that combinator, so that the remaining simple selectors of r (if any) are appended to the compound selector of the preceding relative selector; if the rule of c has a parent rule and r has no combinator, put a nesting selector & in the place of g.
      iv. Replace each other simple selector of r that is a :global(...) with arguments by the selectors of its argument list, unchanged.
      v. Continue with the next r.
   b. Replace each :global(...) simple selector of r by the selectors of its argument list, and remove each bare :global simple selector of r.
   c. If r is scoped ([[ref:sec-applyselector]]), r does not consist of a single :is(...) or :where(...) pseudo-class, and r contains no nesting selector, then
      i. If state.[[Bumped]] is false, let m be the class selector .S; otherwise let m be :where(.S).
      ii. Set state.[[Bumped]] to true.
      iii. If r contains a :root or :host pseudo-class or satisfies IsGlobalLikeRelativeSelector, continue with the next r.
      iv. If r, as it was before step b, contains a simple selector that is not a pseudo-class or pseudo-element selector (a :global(...) simple selector is a pseudo-class selector), add m to the compound selector of r (if the last such simple selector is * without a namespace, m replaces it). Otherwise, add m to the compound selector of r.
3. For each pseudo-class selector p in c named is, where, has or not that has arguments, apply ScopeSelectorList(the arguments of p, state).
4. Set state.[[Bumped]] to before.
```

The selectors in the arguments of `:global(...)` and of pseudo-element selectors are not scoped. Inside `:is`, `:where`, `:has` and `:not`, only the relative selectors that the analysis marked as scoped receive the scope requirement; for `:not`, these are only the relative selectors of argument selectors with more than one relative selector ([[ref:sec-relativeselectormightapply]]).

> NOTE: The reference implementation differs from step 2 in two points. It does not perform step 2.a.iv, so `:global(.a):global(.b)` becomes `.a:global(.b)`, which no browser accepts ([[ref:sec-annex-f-css-global-several]]). In step 2.c.iii it only leaves out a `:root` or `:host` that is itself in the place where the scope requirement would be added, so `:root.dark:has(p)` becomes `:root.dark.S:has(p:where(.S))`, which never matches ([[ref:sec-annex-f-css-root-scoped]]). The tests `17-styling/global-fn-several`, `global-root-class-has` and `global-root-class-in-not` are expected failures.

> EXAMPLE: With scope class `.S`: `p` becomes `p.S`; `div p` becomes `div.S p:where(.S)`; `div > *` becomes `div.S > :where(.S)`; `p :global(.x)` becomes `p.S .x`; `:global(.x) p` becomes `.x p.S`; `div :global.x` becomes `div.S.x`; `p:is(.a, .b)` becomes `p.S:is(.a:where(.S), .b:where(.S))`; `p:not(.c)` becomes `p.S:not(.c)`; `:root p` becomes `:root p.S`; `:root:global(.x):has(p)` becomes `:root.x:has(p:where(.S))`; `:root.dark:has(p)` becomes `:root.dark:has(p:where(.S))`; `:global(.a):global(.b)` becomes `.a.b`; `div { p { ... } }` becomes `div.S { p:where(.S) { ... } }`.

## Runtime semantics {#sec-scoped-styles-runtime}

- [[req:css.scope.only-own-elements]] A rule of a component's style sheet whose effective selector contains the scope requirement in its subject compound selector MUST NOT apply to elements rendered by other components (including child components and parents), nor to elements created by `{@html ...}`.
- [[req:css.scope.own-elements]] Such a rule MUST apply to every element instance of the component that matches its effective selector, in every instance of the component, including elements in blocks, in snippets (wherever the snippet is rendered) and in the children passed to other components.
- [[req:css.scope.per-component]] Two different components compiled with `filename` options that name different files relative to the `rootDir` option (and without a `cssHash` option) MUST have different scopes: a selector of one component never matches an element of the other on account of the scope requirement, even if their style sheets are identical. The scopes of other components may be equal: which components without a `cssHash` option then share a scope, and the effect of a collision when the implementation derives the scope from a hash, are implementation-defined (Annex E).

> NOTE: The scope is derived from the compile inputs, not from the identity of the component. With the default `cssHash`, the reference derives it from the `filename` option, or from the text of the style sheet when no filename is given. Two components compiled with the same `filename`, or both without one and with identical style sheets, get the same scope, and the selectors of each then match the scoped elements of the other. How the scope is derived is implementation-defined (Annex E).
- [[req:css.scope.descendant]] In a scoped complex selector, every relative selector that receives the scope requirement ([[ref:sec-scopecomplexselector]], step 2.c), not only the subject, MUST be matched by an element that bears the component scope: `div p` does not match a `p` of the component whose only `div` ancestor belongs to another component.
- [[req:css.scope.specificity]] A complex selector with a relative selector that receives the scope requirement as the class selector `.S` ([[ref:sec-scopecomplexselector]], step 2.c) MUST have the specificity of the selector as written plus (0,1,0), regardless of how many of its relative selectors receive the scope requirement; a selector in which no relative selector is scoped, or whose only scope requirements are inside `:where(...)`, keeps its specificity. The selector as written is taken without the unused complex selectors that [[ref:sec-effective-style-sheet]] removes from its pseudo-class arguments (`p:is(#unused, .a)` counts as `p:is(.a)`). A scope requirement in the arguments of `:is(...)`, `:has(...)` or `:not(...)` is the subject of [[ref:css.scope.specificity-is]].
- [[req:css.scope.specificity-nested]] A nested rule whose ancestor rule has local selectors MUST NOT receive an additional (0,1,0): its specificity is that of CSS nesting applied to the effective selectors.
- [[req:css.scope.specificity-is]] For `:is(...)`, `:has(...)` and `:not(...)`: when the (0,1,0) is already added outside the pseudo-class, the scope requirements inside MUST NOT increase the specificity. Otherwise (for a relative selector consisting only of `:is(...)`, or a pseudo-class in a relative selector that contains `&`), the (0,1,0) MUST be added once to each argument with a scoped relative selector (unless the first one contains `:root` or `:host`, [[ref:css.global.root]]), and the pseudo-class counts as its most specific argument, as usual: `:is(p, .a)` has the specificity (0,2,0). Each such pseudo-class of a complex selector counts (`:is(p) :is(span)` has the specificity (0,2,2)).
- [[req:css.scope.where]] A relative selector consisting only of `:where(...)` MUST NOT receive the scope requirement itself; its argument selectors do, inside the zero-specificity `:where`, so the effective selector has the specificity of the selector as written.

### :global {#sec-scoped-styles-global}

- [[req:css.global.fn]] A relative selector that satisfies IsGlobalRelativeSelector MUST be matched without the scope requirement, as if `:global(` and `)` were absent: `:global(body)` matches the document body, and `div :global(strong)` matches any `strong` element inside a `div` of the component.
- [[req:css.global.fn-compound]] `:global(...)` inside a compound selector that does not satisfy IsGlobalRelativeSelector, that is, together with another simple selector that is neither a pseudo-element selector nor an unscoped pseudo-class (`p:global(.x)`, `:global(.x).y`), MUST be replaced by its argument, the compound selector remaining scoped. There is an exception for a compound selector of only pseudo-classes and pseudo-elements that starts with `:global(...)` (`:global(.x):has(p)`): in the selector list of a rule it does not receive the scope requirement, and only the selectors in the arguments of its other pseudo-classes are scoped, so it matches an element of another component that contains a `p` of this one. A compound selector in which `:global(...)` comes first and is followed only by pseudo-element selectors and unscoped pseudo-classes (`:global(.x):hover`, `:global(.x)::before`) is global ([[ref:css.global.fn]]).
- [[req:css.global.fn-list]] A complex selector that is a single `:global(...)` whose argument list has several complex selectors MUST match each of them, globally.
- [[req:css.global.block]] The rules in the block of a lone global block (`:global { ... }`) MUST be global: they apply to any matching element of the document, without the scope requirement.
- [[req:css.global.block-prefixed]] The rules in the block of a global block rule `X :global { ... }` MUST be matched as CSS nesting rules of `X`, where `X` is scoped and the nested selectors are not.
- [[req:css.global.block-inline]] In a complex selector `X :global Y` of the selector list of a rule, `Y` and everything after it MUST be matched without the scope requirement, while `X` is scoped; `X :global.y` means `X.y`. In the arguments of a pseudo-class, where a bare `:global` is allowed only after a `:global(...)` ([[ref:css.global-block.placement]]), it starts no global block: it is removed, the other simple selectors of its compound selector are not scoped, and the relative selectors after it are scoped as usual (`p:is(:global(.a) :global .b)` requires the `.b` to be an element of the component).
- [[req:css.global.block-nested]] A bare `:global` at the start of a nested rule (`div { :global.x { ... } }`, `div { :global { ... } }`) MUST refer to the parent rule's elements without scoping what follows it: `div { :global.x { ... } }` matches the scoped `div` elements that have class `x`.
- [[req:css.global.root]] `:root`, `:host` and the view-transition pseudo-elements MUST NOT receive the scope requirement: a relative selector that contains `:root` or `:host`, or that is global-like, has none, whatever its other simple selectors are (`:root.dark:has(p)`, `.dark:root:has(p)`) and also in the arguments of a pseudo-class (`p:not(:root.dark .a)`). In `:root p`, `p` is scoped; in `:root:has(p)`, `p` is scoped and the selector gains no specificity from scoping.
- [[req:css.global.nested-rules]] Rules nested in the block of a rule whose selector list is global (`:global(.x) { p { ... } }`) MUST be scoped as usual: a complex selector that might match an element of the component has the scope requirement, with the (0,1,0) added unless another ancestor rule has local selectors ([[ref:css.scope.specificity-nested]]). A complex selector that is used only because IsNestedInGlobalParent ([[ref:sec-prunestylesheet]]) is true for it has no scoped relative selector: `:global(.x) { & em { ... } }` in a component without `em` elements applies to every `em` inside an element with class `x`.

### Nesting {#sec-scoped-styles-nesting}

- [[req:css.nesting.scope]] A relative selector that contains a nesting selector `&` MUST NOT receive the scope requirement: it is matched through the parent rule's effective selector (`p { &:hover { ... } }` matches hovered scoped `p` elements).
- [[req:css.nesting.implicit]] A nested rule without `&` MUST be matched as a descendant of the parent rule's elements, as in CSS nesting, with its own selectors scoped.
