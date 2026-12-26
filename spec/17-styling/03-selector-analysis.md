---
id: sec-css-selector-analysis
title: Selector analysis
---

The compiler decides statically, for every complex selector of the style sheet and every element of the component, whether the selector **might apply** to the element. The analysis is meant to over-approximate: in most cases it assumes that a selector might apply whenever it cannot prove the contrary. It is not exact in either direction, and the algorithms below are normative where they differ from what can happen at runtime (see the NOTE below). Its results are observable in three ways:

- a complex selector that might apply to no element and is not global is **unused**: it is reported with the warning `css_unused_selector` ([[ref:sec-css-unused-selector]]) and it never matches at runtime ([[ref:css.scope.unused]]);
- an element to which some selector might apply is **scoped**: its element instances bear the component scope ([[ref:sec-css-scoped-elements]]), and only such element instances can be matched by the scoped parts of selectors ([[ref:sec-scoped-styles]]);
- a relative selector that took part in a match is **scoped**: the effective selector requires the element it matches to bear the component scope ([[ref:sec-effective-selector]]).

> NOTE: The analysis treats some selectors as matching no element although they can match an element instance of the component in some render, so they are reported as unused and removed. This follows from the algorithms below, which the reference implementation shares: a boolean attribute matches only a selector without a value (`<input disabled>` and `input[disabled=""]`, step 1.f of [[ref:sec-attributemightmatch]]); PossibleAttributeValues is exact only per white-space-separated word, so for operators other than `~=` a value mixing text and expressions can be missed (`<p title="y {a ? 'x' : 'z'}">` and `p[title="y x"]`); a component is transparent to AncestorElements and renders its children at most once, in place, for PossibleElementSiblings (`<div><C><p class="b"></p></C></div>` and `:global(.a) > .b`, where C may wrap its children in an element with class `a`; `<C><i></i></C>` and `i + i`, where C may render its children twice; likewise for a snippet that is passed to C, as in `<C>{#snippet r()}<i></i>{/snippet}</C>`); an element with a `slot` attribute in the children of a component is assumed to be rendered at its place among the children or not at all, whereas the component may place the named slot next to its default slot or elsewhere in its own markup (`<C><i slot="x"></i><p></p></C>` and `i + p`, where C renders `<slot name="x" /><slot />`; the reference implementation does not share this case: it searches the children passed to each slot separately, which errs in other renders, [[ref:sec-annex-f-css-slot-group]]); a compound selector with `:root` or `:global(...)` and `:has(...)` before a combinator is compared only with the elements of the component, so `:root:has(b) p` is unused for `<b></b><p></p>`, where the `p` has no element parent, while it is used if both are in a `div` ([[ref:sec-annex-f-unclear]]); and the argument of `:global(...)` in a compound selector of its own is matched against the elements of the component (step c.ii of [[ref:sec-relativeselectormightapply]]), so `:global(.a .b) > .c` is unused for `<div class="b"><p class="c"></p></div>` while `:global(.a) .b > .c` is used. Conversely, the analysis keeps some selectors that can never match, such as selectors on the `class` attribute that the scope makes unmatchable ([[ref:sec-styling-terms]]).

## The analyzed template {#sec-css-analysis-template}

The analysis works on the template of the component as a tree of nodes ([[ref:sec-markup]]). The **analyzed elements** of a component are all `RegularElement` and `svelte:element` nodes of its template, in any position: inside elements, blocks, snippets, `svelte:boundary`, the children of components, and so on, except that PruneStyleSheet never compares an element inside `svelte:head` with a selector (step 2.a.iv of [[ref:sec-prunestylesheet]]). Components, render tags, `{@html ...}` tags and text are not elements; nothing inside an `{@html ...}` tag or another component's template is analyzed.

- [[req:css.analysis.child-component]] Elements rendered by another component (including a child component used in the template) MUST NOT be analyzed elements; a selector that only such elements could match is unused.
- [[req:css.analysis.html-tag]] Elements created by `{@html ...}` MUST NOT be analyzed elements.
- [[req:css.analysis.svelte-head]] Elements inside `svelte:head` MUST NOT be compared with a selector by step 2.a.iv of [[ref:sec-prunestylesheet]]. If `svelte:head` contains no snippet block and no render site of a snippet of the component, no selector is used because of an element inside it, and none of these elements bears the component scope.
- [[req:css.analysis.snippet]] Elements inside a snippet declared in the component MUST be analyzed elements, whether or not the snippet is rendered.
- [[req:css.analysis.boundary-snippet]] A `svelte:boundary` MUST be a render site of the `failed` and `pending` snippets declared directly in it, so that the ancestors and siblings of the boundary are possible ancestors and siblings of the elements of these snippets.

> NOTE: If `svelte:head` renders a snippet of the component or declares one, its elements can still be found as ancestors or siblings of the elements of the snippet: in `{#snippet s()}<p></p>{/snippet}<svelte:head><noscript>{@render s()}</noscript></svelte:head>`, `noscript p` is used and the `noscript` element bears the scope, but the selector `noscript` alone is unused.

The **path** of a node is the list of its ancestors in the template, the root first. The **element parent** of a node is its nearest ancestor that is an element, or none. Each snippet block has a set of **render sites**: the render tags `{@render f()}`, components and `svelte:boundary` elements that may render it, as follows.

- A render tag whose callee is an identifier bound to a snippet declared in the component may render that snippet. A render tag whose callee is an identifier that is not bound, is bound by an import, or is a prop, renders no snippet of the component. Any other render tag may render every snippet of the component.
- A component (including `svelte:component` and `svelte:self`) is **unresolved** if it has a spread attribute, a `bind:` directive, or an attribute whose value is a single expression tag (`name={e}`, or `name="{e}"` with nothing else in the quotes) where e is neither a literal nor an identifier that is unbound, bound by an import, a prop (including a rest prop), or bound to a snippet declared in the component. Only these attributes are examined: attributes with a text value, with a value mixing text and expression tags (`title="x{n}"`), or without a value, and directives other than `bind:`, do not make a component unresolved. A component that is not unresolved may render exactly the snippets referenced by its single-expression-tag attributes whose expression is an identifier bound to a snippet, and the snippets declared directly in its children. An unresolved component may render every snippet of the component.
- A `svelte:boundary` may render the snippets named `failed` and `pending` that are declared directly in it, and the snippets of the component that its `failed` and `pending` attributes refer to by an identifier.

### AncestorElements ( node, adjacentOnly, seen ) {#sec-ancestorelements}

```algorithm
AncestorElements(node, adjacentOnly, seen)
1. Let result be a new empty list.
2. For each ancestor a in the path of node, from the nearest to the root, do
   a. If a is a snippet block, then
      i. If seen does not contain a, then
         1. Append a to seen.
         2. For each render site s of a, append the elements of AncestorElements(s, adjacentOnly, seen) to result.
      ii. Return result.
   b. If a is a RegularElement or a svelte:element, then
      i. If a is an option element and there is a select element s in the path of node before a, and either adjacentOnly is false or result is empty, then
         1. Let sc be the first selectedcontent element in s and its descendants, in document order, if any.
         2. If sc exists and adjacentOnly is true, return « sc, a ».
         3. If sc exists, append sc to result.
      ii. Append a to result.
      iii. If adjacentOnly is true, return result.
3. Return result.
```

Components and blocks are transparent: an element passed as a child of a component has the elements around the component as ancestors.

> NOTE: A `selectedcontent` element displays a clone of the content of the selected `option`, so the elements inside an `option` are also treated as descendants of the `selectedcontent` element of the same `select`.

### DescendantElements ( node, adjacentOnly, seen ) {#sec-descendantelements}

```algorithm
DescendantElements(node, adjacentOnly, seen)
1. Let result be a new empty list.
2. Let Visit(n) be the following steps: for each child c of n (for a block, the nodes of all its fragments), in order:
   a. If c is a RegularElement or a svelte:element, append c to result, and, if adjacentOnly is false, perform Visit(c).
   b. Else if c is a render tag, then for each snippet sn that c may render and that seen does not contain, append sn to seen and perform Visit(the body of sn).
   c. Else perform Visit(c).
3. Perform Visit(node).
4. If node is a selectedcontent element and there is a select element s in its path, then for each option element o inside s, in document order, perform Visit(o).
5. Return result.
```

### PossibleElementSiblings ( node, direction, adjacentOnly ) {#sec-possibleelementsiblings}

PossibleElementSiblings returns a mapping from nodes (elements, render tags, components, `slot` elements and `{@html ...}` tags) to one of **definitely** or **probably**. direction is ~forward~ (following siblings) or ~backward~ (preceding siblings).

```algorithm
PossibleElementSiblings(node, direction, adjacentOnly, seen)
1. Let result be a new empty mapping. Let current be node.
2. Repeat, for each fragment F that contains current, from the innermost outwards:
   a. For each node n of F after current (if direction is ~forward~) or before current (if ~backward~), nearest first, do
      i. If n is a RegularElement, unless n has a slot attribute and the node that owns F is a component, set result[n] to definitely; if adjacentOnly is true, return result.
      ii. Else if n is an if, each, await or key block, a svelte:boundary, a slot element, or a component (a ComponentElement, svelte:component or svelte:self), then
         1. If n is a slot element or a component, set result[n] to probably.
         2. Let m be NestedSiblings(n, direction, adjacentOnly) and merge m into result.
         3. If adjacentOnly is true, n is not a component, and m has a definitely entry, return result.
      iii. Else if n is a svelte:element or an {@html ...} tag, set result[n] to probably.
      iv. Else if n is a render tag, set result[n] to probably, and merge NestedSiblings(sn, direction, adjacentOnly) into result for each snippet sn that n may render.
   b. Let current be the node that owns F.
   c. If current is a component, svelte:component or svelte:self, continue with the next fragment outwards.
   d. If current is a snippet block, then
      i. If seen contains current, return result. Append current to seen.
      ii. For each render site s of current, merge PossibleElementSiblings(s, direction, adjacentOnly, seen) into result; if adjacentOnly is true, current has exactly one render site, and that merge contained a definitely entry, return result.
   e. If current is not an if, each, await or key block, a svelte:boundary or a slot element, return result.
   f. If current is an each block and F is its body, merge NestedSiblings(current, direction, adjacentOnly) into result.
3. Return result.
```

When two mappings are merged, a node keeps the stronger of its two values (definitely is stronger than probably).

> NOTE: The reference implementation treats only a ComponentElement as a component in step 2.a.ii, in NestedSiblings and in step 4.c.i of ApplyCombinator: a `svelte:component` or `svelte:self` sibling is skipped entirely. As a result, in `<div><svelte:component this={C} /><p class="a">x</p></div>`, the selector `:global(.x) + p.a` is reported as unused and removed, although an element with class `x` rendered by `C` can precede the `p`. The content of such a component is skipped too, so with `<svelte:component this={C}><i class="q">1</i></svelte:component><p>x</p>` the selector `.q + p` is removed as well. This is the same false positive as sveltejs/svelte#15523, which sveltejs/svelte#15630 (commit e035e2838faf26da476e73831fb0e555464bf1d1) fixed for ComponentElements only; the sibling search already treats the three forms alike when they enclose the node (step 2.c, sveltejs/svelte#14456, commit c4ac0e01e). It is unchanged on the main branch of sveltejs/svelte as of 2026-12-01. This specification requires all three forms to be treated alike; the tests `17-styling/analysis-sibling-svelte-component` and `analysis-sibling-svelte-component-runtime` are expected failures of the reference.

> NOTE: Step 2.a.i skips an element with a `slot` attribute only in the children of a component, which pass it to a slot of the component instead of rendering it in place. Under a custom element or a regular element the attribute is an ordinary attribute ([[ref:legacy.slot-attr.early.placement]]) and the element is a sibling like any other. The reference implementation skips every element with a `slot` attribute (`css-prune.js`, since sveltejs/svelte#5427), so in `<my-el><i slot="x"></i><p></p></my-el>` the selector `i + p` is reported as unused and removed, although the `i` precedes the `p`. This is a defect of the reference ([[ref:sec-annex-f-css-slot-attribute]]); the tests `17-styling/analysis-sibling-slot-attribute-custom-element` and `analysis-sibling-slot-attribute-custom-element-runtime` are expected failures.

```algorithm
NestedSiblings(n, direction, adjacentOnly)
1. Let fragments be: for an each block, its body and its {:else} fragment (absent if none); for an if block, its consequent and its alternate (absent if none); for an await block, its pending, then and catch fragments (each absent if none); for a key block or a slot element, its content; for a svelte:boundary, its content without the `failed` and `pending` snippets, and the body of each snippet it may render; for a snippet block, its body (if it was not already visited); for a component, its children and the bodies of the snippets it may render.
2. Let exhaustive be true if n is not a svelte:boundary, a slot element or a snippet block, and false otherwise.
3. Let result be a new empty mapping.
4. For each fragment F of fragments, do
   a. If F is absent, set exhaustive to false and continue.
   b. Let m be the mapping obtained by scanning the nodes of F starting from the first (direction ~forward~) or the last (~backward~): a RegularElement is definitely (and ends the scan if adjacentOnly is true), except that, when n is a component, a RegularElement with a slot attribute is probably and does not end the scan (it is passed to a slot of n, not rendered at its place among the children, as in step 2.a.i of PossibleElementSiblings); a svelte:element and an {@html ...} tag are probably; a render tag contributes NestedSiblings of each snippet it may render; a component (a ComponentElement, svelte:component or svelte:self) is probably and contributes its NestedSiblings with every value set to probably (it may render nothing), and does not end the scan; a block contributes its NestedSiblings (and ends the scan if adjacentOnly is true and that contains a definitely entry).
   c. If m has no definitely entry, set exhaustive to false.
   d. Merge m into result.
5. If exhaustive is false, set every value of result to probably.
6. Return result.
```

> NOTE: In NestedSiblings, the reference implementation skips components: a component inside a block, or inside the children of another component, contributes no sibling. As a result, in `<div>{#if show}<C><i>i</i></C>{/if}<p>p</p></div>` the selector `i + p` is reported as unused and removed, although C can render its children so that the `i` precedes the `p`; the same holds for `<C><C><b>b</b></C></C><span>s</span>` and `b + span`. sveltejs/svelte#15630 (commit e035e2838faf26da476e73831fb0e555464bf1d1) made components possible siblings and added their children to NestedSiblings, but not to the scan of the fragments (`loop_child` in `css-prune.js`). It is unchanged on the main branch of sveltejs/svelte as of 2026-12-03. This specification requires components to be scanned; the tests `17-styling/analysis-sibling-component-in-block` and `analysis-sibling-component-in-block-runtime` are expected failures of the reference.

> NOTE: Step 4.b treats an element with a `slot` attribute in the children of a component like step 2.a.i of PossibleElementSiblings does: it is passed to a slot of the component, so it does not end the scan. The reference implementation counts it as an adjacent sibling (`loop_child` in `css-prune.js` has no check of the attribute), so in `<C><div class="b"></div><b slot="x">t</b></C><p>p</p>`, with C rendering only its default slot, the selector `.b + p` is reported as unused and removed although the `div` precedes the `p`. This is a defect of the reference ([[ref:sec-annex-f-css-slot-nested]]), found by the Lean model of Annex D.8; this specification had the same step until it was corrected. The tests `17-styling/analysis-sibling-slot-attribute-component-children` and `analysis-sibling-slot-attribute-component-children-runtime` are expected failures.

## Matching {#sec-css-analysis-matching}

### PruneStyleSheet ( styleSheet, elements ) {#sec-prunestylesheet}

```algorithm
PruneStyleSheet(styleSheet, elements)
1. For each relative selector r of the selector list of a rule of styleSheet, at any depth (including relative selectors in the arguments of pseudo-classes), if r satisfies IsGlobalRelativeSelector or IsGlobalLikeRelativeSelector, mark every complex selector in the arguments of the simple selectors of r, at any depth, as used. Mark every complex selector in the arguments of a :not pseudo-class of r, at any depth, as used. For each complex selector c of such a selector list or of such arguments, if every relative selector of c satisfies IsGlobalRelativeSelector or IsGlobalLikeRelativeSelector, mark c as used.
2. For each rule R of styleSheet, at any depth (inside at-rules, including @keyframes, and inside the blocks of other rules), except rules nested in the block of a global block rule, do
   a. For each complex selector c of the selector list of R, do
      i. Let selectors be MatchingSelectors(c).
      ii. If EveryIsGlobal(selectors, 0, the length of selectors, R) is true, mark c as used.
      iii. If IsNestedInGlobalParent(c, R) is true, mark c as used.
      iv. For each element e of elements, if e is not inside svelte:head and ApplySelector(selectors, R, e, ~backward~, 0, the length of selectors) is true, mark c as used.
3. Return unused.
```

Step 1 does not depend on the elements of the component: the arguments of a global or global-like relative selector (`:root:is(.a)`, `:host:not(.b)`, `p :global:is(.c)`) are matched against elements outside the component, so they are never unused. The arguments of `:not(...)` and the global complex selectors in arguments, such as `:global(.x)` in `:is(:global(.x), .y)`, are never unused either, also where the steps below do not compare them with an element.

> NOTE: The reference implementation marks the arguments of `:not(...)` as used only when it compares the compound selector with an element of the component. In `:is(:global(.x)):not(.zzz) span`, with a `span` that has no ancestor in the component, it does not, and it writes the selector as `:is(.x):not() span.S`: in a browser this is invalid and the rule is dropped. This is a defect ([[ref:sec-annex-f-css-not-unreached]]); the test `17-styling/analysis-not-unreached` is an expected failure.

```algorithm
IsNestedInGlobalParent(c, R)
1. If R has no parent rule, return false. Let P be the parent rule of R.
2. Let r be the first relative selector of c. If the first simple selector of r is not a nesting selector, return false.
3. Let next be the second simple selector of r, if any. If next exists, is a pseudo-class selector, and does not satisfy IsUnscopedPseudoClass, return false.
4. Return true if some complex selector of the selector list of P consists of exactly one relative selector and that relative selector satisfies IsGlobalRelativeSelector, and false otherwise.
```

A nested rule that starts with `&` (optionally followed by a simple selector that is not a scoped pseudo-class) inside a rule with a global selector is used whatever the elements of the component are: in `:global(.foo) { &.bar { ... } }` and `:global(.foo) { & .bar { ... } }`, the nested selectors are never reported, and they apply to matching elements anywhere in the document unless a relative selector of them is scoped by a match (`.bar` receives the scope requirement only if some element of the component might match it). `:global(.foo) { &:is(.q) { ... } }` is not covered by this rule.

Every call is evaluated for its effects: ApplySelector marks the elements and relative selectors that take part in a match as scoped, and marks complex selectors in arguments as used, even when an enclosing call returns false.

### MatchingSelectors ( c ) {#sec-matchingselectors}

```algorithm
MatchingSelectors(c)
1. Let selectors be Truncate(c).
2. If the rule of c has a parent rule, selectors is not empty, and no relative selector of selectors contains a nesting selector (at any depth, including inside pseudo-class arguments), then
   a. If the first element of selectors has no combinator, replace it with a copy whose combinator is the descendant combinator.
   b. Prepend a relative selector consisting of a single nesting selector to selectors.
3. Return selectors.
```

```algorithm
Truncate(c)
1. Let i be the index of the last relative selector r of c that is not global-like (IsGlobalLikeRelativeSelector), does not start a global block, and does not satisfy IsGlobalRelativeSelector. If there is none, return an empty list.
2. Let selectors be the relative selectors of c up to and including index i.
3. Replace each element r of selectors that contains a :root pseudo-class and is not global-like by a copy of r whose simple selectors are only the :has pseudo-class selectors of r.
4. Return selectors.
```

Trailing global relative selectors do not constrain the elements of the component: in `p :global(.x)`, only `p` is matched against the component.

### ApplySelector ( selectors, rule, element, direction, from, to ) {#sec-applyselector}

```algorithm
ApplySelector(selectors, rule, element, direction, from, to)
1. If from ≥ to, return false.
2. If direction is ~forward~, let r be selectors[from], restFrom be from + 1 and restTo be to; otherwise let r be selectors[to - 1], restFrom be from and restTo be to - 1.
3. Let matched be RelativeSelectorMightApply(r, rule, element, direction) and, if that is true, ApplyCombinator(r, selectors, restFrom, restTo, rule, element, direction).
4. If matched is true, then
   a. If r does not consist of a :global pseudo-class (with or without arguments) followed only by pseudo-class and pseudo-element selectors, mark r as scoped.
   b. Mark element as scoped.
5. Return matched.
```

### ApplyCombinator ( r, selectors, from, to, rule, node, direction ) {#sec-applycombinator}

```algorithm
ApplyCombinator(r, selectors, from, to, rule, node, direction)
1. If direction is ~forward~, let combinator be the combinator of selectors[from] if from < to, or none otherwise; else let combinator be the combinator of r.
2. If combinator is none, return true.
3. If combinator is the descendant combinator or >, then
   a. Let adjacent be true if combinator is >.
   b. If direction is ~forward~, let candidates be DescendantElements(node, adjacent, an empty list); else let candidates be AncestorElements(node, adjacent, an empty list).
   c. Let matched be true if ApplySelector(selectors, rule, p, direction, from, to) is true for some p of candidates (evaluating it for every p).
   d. If matched is false, direction is ~backward~, (adjacent is false or candidates is empty), and EveryIsGlobal(selectors, from, to, rule) is true, set matched to true.
   e. Return matched.
4. If combinator is + or ~, then
   a. Let siblings be PossibleElementSiblings(node, direction, combinator is +, an empty list).
   b. Let matched be false.
   c. For each node s of siblings (evaluating every s):
      i. If s is a render tag, a slot element or a component, then if to - from is 1 and selectors[from] satisfies IsGlobalRelativeSelector, set matched to true.
      ii. Else if ApplySelector(selectors, rule, s, direction, from, to) is true, set matched to true.
   d. If matched is false, direction is ~backward~, node has no element parent, and EveryIsGlobal(selectors, from, to, rule) is true, set matched to true.
   e. Return matched.
5. Return true. (The column combinator || is not analyzed.)
```

### EveryIsGlobal ( selectors, from, to, rule ) {#sec-everyisglobal}

EveryIsGlobal returns true if, for every index i with from ≤ i < to, IsGlobalForMatching(selectors[i], rule) is true.

```algorithm
IsGlobalForMatching(r, rule)
1. If r satisfies IsGlobalRelativeSelector or IsGlobalLikeRelativeSelector, return true.
2. Let explicitlyGlobal be false.
3. For each simple selector s of r, do
   a. Let list be none, canBeGlobal be false and owner be rule.
   b. If s is an :is(...) or :where(...) pseudo-class with arguments, set list to its arguments.
   c. Else if s is any other pseudo-class selector, set canBeGlobal to IsUnscopedPseudoClass(s).
   d. If s is a nesting selector, set owner to the parent rule of rule and list to the selector list of owner.
   e. Let hasGlobal be true if list is not none and some complex selector of list consists only of relative selectors q with IsGlobalForMatching(q, owner) true.
   f. If hasGlobal is true, set explicitlyGlobal to true.
   g. If hasGlobal is false and canBeGlobal is false, return false.
4. Return explicitlyGlobal.
```

### RelativeSelectorMightApply ( r, rule, element, direction ) {#sec-relativeselectormightapply}

```algorithm
RelativeSelectorMightApply(r, rule, element, direction)
1. For each simple selector s of r, in order, do
   a. If s is a :has(...) pseudo-class with arguments, then
      i. Let includeSelf be true if some rule q among rule and its ancestor rules has a relative selector p in its selector list with IsGlobalForMatching(p, q) true, or the outermost of those rules has, in its selector list, a :root pseudo-class or a :global(...) pseudo-class with arguments.
      ii. Let matched be false.
      iii. For each complex selector c of the arguments of s, do
           1. Let t be Truncate(c). If t is empty, mark c as used, set matched to true and continue.
           2. If includeSelf is true and ApplySelector(t with the combinator of its first element removed, rule, element, ~forward~, 0, |t|) is true, mark c as used and set matched to true.
           3. Let u be « a relative selector consisting of the universal selector », followed by t, where the first element of t is given the descendant combinator if it has no combinator.
           4. If ApplySelector(u, rule, element, ~forward~, 0, |u|) is true, mark c as used and set matched to true.
      iv. If matched is false, return false.
   b. Else if s is an An+B selector or a percentage, do nothing.
   c. Else if s is a pseudo-class selector, then
      i. If its name is "host" or "root", return false.
      ii. If its name is "global" and it has arguments and r has exactly one simple selector, return ApplySelector(the relative selectors of the first complex selector of its argument list, rule, element, ~backward~, 0, their number).
      iii. If its name is "global" and it has no arguments, return true.
      iv. If its name is "not" and it has arguments, then mark every complex selector in its arguments (at any depth) as used; for each complex selector c of its arguments that has more than one relative selector, mark every relative selector of Truncate(c) as scoped, and mark element and each of its element ancestors (by repeatedly taking the element parent) as scoped.
      v. If its name is "is" or "where" and it has arguments, then
         1. Let matched be false.
         2. For each complex selector c of the arguments, let t be Truncate(c); if t is empty, or ApplySelector(t, rule, element, ~backward~, 0, |t|) is true, mark c as used and set matched to true; otherwise, if c has more than one relative selector, mark c as used, mark every element of t as scoped and set matched to true.
         3. If matched is false, return false.
   d. Else if s is a pseudo-element selector, do nothing.
   e. Else if s is an attribute selector, then unless the element's name is details or dialog (ASCII case-insensitively) and the name of s is open (ASCII case-insensitively), if AttributeMightMatch(element, the name of s, the value of s or null, the matcher of s or null, ci) is false, return false, where ci is true if the flags of s, in ASCII lowercase, contain i, or do not contain s and the name of s, in ASCII lowercase, is one of the attributes whose values the HTML Standard compares ASCII case-insensitively in attribute selectors ([Case-sensitivity of selectors](https://html.spec.whatwg.org/multipage/semantics-other.html#case-sensitivity-of-selectors)): accept, accept-charset, align, alink, axis, bgcolor, charset, checked, clear, codetype, color, compact, declare, defer, dir, direction, disabled, enctype, face, frame, hreflang, http-equiv, lang, language, link, media, method, multiple, nohref, noresize, noshade, nowrap, readonly, rel, rev, rules, scope, scrolling, selected, shape, target, text, type, valign, valuetype, vlink.
   f. Else if s is a class selector, if AttributeMightMatch(element, "class", the name of s, "~=", false) is false, return false.
   g. Else if s is an id selector, if AttributeMightMatch(element, "id", the name of s, "=", false) is false, return false.
   h. Else if s is a type selector, if its name is not "*", element is not a svelte:element, and the name of element and the name of s are not ASCII case-insensitively equal, return false. (The namespace prefix is ignored.)
   i. Else if s is a nesting selector, then
      i. Let parent be the parent rule of rule and matched be false.
      ii. For each complex selector c of the selector list of parent, if ApplySelector(MatchingSelectors(c), parent, element, direction, 0, its length) is true, or every relative selector q of c satisfies IsGlobalForMatching(q, parent), mark c as used and set matched to true.
      iii. If matched is false, return false.
2. Return true.
```

Pseudo-classes other than those above (`:hover`, `:first-child`, `:nth-child(...)`, ...) and pseudo-elements never prevent a match.

### AttributeMightMatch ( element, name, expected, operator, ci ) {#sec-attributemightmatch}

```algorithm
AttributeMightMatch(element, name, expected, operator, ci)
1. For each attribute or directive a of element, in source order, do
   a. If a is a spread attribute, or a spread attribute of element follows a, return true.
   b. If a is a bind: directive whose name and name are ASCII case-insensitively equal, return true.
   c. If a is a style: directive and name is "style" (ASCII case-insensitively), return true.
   d. If a is a class: directive and name is "class" (ASCII case-insensitively), then if operator is not "~=" or the name of a is expected, return true; otherwise continue with the next a.
   e. If a is not an attribute, or its name and name are not ASCII case-insensitively equal, continue with the next a.
   f. If a has no value (a boolean attribute), then if operator is null, return true; otherwise, if name is "class" or "style" (ASCII case-insensitively), continue with the next a; otherwise return false.
   g. If expected is null, return true.
   h. If the value of a is a single text chunk with text v, then let m be TestAttribute(operator, expected, ci, v); if m is false and name is "class" or "style" (ASCII case-insensitively), continue with the next a; otherwise return m.
   i. Let values be PossibleAttributeValues(a). If values is unknown, return true.
   j. If TestAttribute(operator, expected, ci, v) is true for some v of values, return true.
2. Return false.
```

```algorithm
TestAttribute(operator, expected, ci, v)
1. If ci is true, set expected and v to their ASCII lowercase.
2. If operator is "=", return whether v is expected.
3. If operator is "~=", return whether expected is one of the strings obtained by splitting v at each white space code point.
4. If operator is "|=", return whether v followed by "-" starts with expected followed by "-".
5. If operator is "^=", "$=" or "*=", return whether v starts with, ends with, or contains expected, respectively.
```

> NOTE: The expected value passed to AttributeMightMatch for an attribute selector is its value as defined in [[ref:sec-style-sheet-abstract-syntax]], with the quotes already removed. The reference implementation removes quotes a second time, and does so incorrectly: when the value (without its quotes) begins with `"`, or begins and ends with `'`, it drops the first and last code points of the value. So `span[title='"q"']` is reported as unused and removed although `<span title='"q"'>` matches it in a browser. The second removal is a leftover of Svelte 4, whose CSS parser produced string values that included their quotes (sveltejs/svelte commit d2f5296bd9d05c88f162ccc7843d2470a8954576); since sveltejs/svelte commit fe8a9ce31d5fb662b3953b318621ea364992e014 the style sheet reader removes them. It is unchanged on the main branch of sveltejs/svelte as of 2026-12-01. This specification requires the value to be used as written; the tests `17-styling/analysis-attribute-quote-in-value` and `analysis-attribute-quote-in-value-runtime` are expected failures of the reference.

### PossibleAttributeValues ( a ) {#sec-possibleattributevalues}

The possible values of an expression e (for a `class` attribute, isClass is true) are computed by Gather(e, isClass, nested = false), which returns a set of strings or unknown:

```algorithm
Gather(e, isClass, nested)
1. If e is a literal, return « its value ».
2. If e is a conditional expression a ? b : c, return the union of Gather(b, isClass, nested) and Gather(c, isClass, nested).
3. If e is a logical expression a && b, then
   a. Let left be Gather(a, isClass, nested) and let falsy be: if left is unknown, the strings "", "false", "NaN" and "0"; otherwise the values of left that are falsy ([ToBoolean](https://tc39.es/ecma262/#sec-toboolean) returns false) and are neither null nor undefined.
   b. If isClass is true and nested is true, set falsy to the empty set.
   c. Return the union of falsy and Gather(b, isClass, nested).
4. If e is a logical expression a || b or a ?? b, return the union of Gather(a, isClass, nested) and Gather(b, isClass, nested).
5. If isClass is true and e is an array expression, return the union of Gather(x, isClass, true) for every element x of e.
6. If isClass is true and e is an object expression, then if every property is a non-computed property whose key is an identifier or a literal, return the set of the key names (as strings); otherwise return unknown.
7. Return unknown.
```

A union is unknown as soon as one of its operands is unknown; step 3.a is the only place where an unknown result of a part (the left operand of `&&`) gives a known set. A falsy value of step 3.a is a primitive value; an object with an [[IsHTMLDDA]] internal slot (`document.all`), which is also falsy, is not a value of a literal and does not occur. PossibleAttributeValues(a) combines the possible values of the chunks of the value of a (a text chunk has its text as its only possible value):

```algorithm
PossibleAttributeValues(a)
1. Let possible be an empty set and prev an empty list.
2. For each chunk k of the value of a, in order, do
   a. Let current be the possible values of k. If current is unknown, return unknown.
   b. If prev is not empty, then
      i. Let ws be the values of current that start with white space and rest the other values.
      ii. If rest is not empty, then
          1. If ws is not empty, add every value of prev to possible.
          2. Set prev to the list of p + v for every p of prev and every v of rest.
          3. For each v of ws: if v ends with white space, add v to possible; otherwise append v to prev. If some v of ws ends with white space, append " " to prev.
          4. Continue with the next chunk.
      iii. Add every value of prev to possible and set prev to an empty list.
   c. For each v of current: if v ends with white space, add v to possible; otherwise append v to prev.
   d. If prev has fewer elements than current, append " " to prev.
   e. If prev has more than 20 elements, return unknown.
3. Add every value of prev to possible and return possible.
```

> NOTE: This computation is a conservative approximation of the class lists that the attribute can produce at runtime. For example, `class="y {a ? 'x' : 'z'}"` might match `.x`, `.y` and `.z` but not `.w`, and `class="y{a ? 'x' : 'z'}"` might match `.yx` and `.yz`. It is exact only per white-space-separated word, which suits class selectors and the `~=` matcher; for other matchers it can miss values (`title="y {a ? 'x' : 'z'}"` can be `y x`, which is not one of its possible values).

> NOTE: In step 2.b.ii.3 the reference implementation does not append the space that step 2.d appends in the other case, so the text after a value that ends with white space is lost: `<p class="a{u ? 'b' : ' '}c">` can have the classes `a` and `c`, but `.c` is reported as unused and removed. This is a defect ([[ref:sec-annex-f-css-possible-values-space]]); the tests `17-styling/analysis-class-concat-space` and `analysis-class-concat-space-runtime` are expected failures.

- [[req:css.analysis.type]] A type selector MUST be treated as possibly matching an element whose name is ASCII case-insensitively equal to it, every element for `*`, and every `svelte:element`; and as not matching other elements.

> NOTE: The reference implementation compares names, and values that are compared case-insensitively, after `toLowerCase`, which also maps U+212A KELVIN SIGN to `k`, so it keeps the selector `\212a bd` for a `kbd` element without a warning although it never matches. This is a defect ([[ref:sec-annex-f-css-ascii-case]]); the test `17-styling/analysis-ascii-case` is an expected failure.

- [[req:css.analysis.class-static]] A class selector MUST be treated as not matching an element whose `class` attribute is static text that does not contain the class, and that has no `class:` directive with that name and no spread attribute.
- [[req:css.analysis.attribute-value-escapes]] The value of an attribute selector, written as a string or as an identifier, MUST be compared with its escapes replaced ([[ref:sec-style-sheet-syntax-identifiers]]): `[title='\61']` might match an element with `title="a"`.
- [[req:css.analysis.escapes]] Type, class, id and attribute names of selectors MUST be compared by the value of their identifier ([[ref:sec-style-sheet-syntax-identifiers]]), with escapes replaced: `.a\:b` might match `class="a:b"` and `.\63 ` might match `class="c"`, and `[data\-x]` might match an element with a `data-x` attribute.

> NOTE: The reference implementation decodes hexadecimal escapes in all names, but replaces non-hexadecimal escapes (`\-`) by the escaped character only in type, class and id selectors. In the name of an attribute selector it keeps the backslash, so `p[data\-x]` is reported as unused and removed although it matches `<p data-x="1">` in a browser. A false `css_unused_selector` caused by an escape was fixed as a bug for hexadecimal escapes, in attribute names too, by sveltejs/svelte#15976 (commit 4875cd6e67f82bd8da2fbe0679586c0e0113df96); the other escapes of attribute names are unchanged on the main branch of sveltejs/svelte as of 2026-12-01. The tests `17-styling/analysis-attribute-name-escape` and `analysis-attribute-name-escape-runtime` are expected failures of the reference.

- [[req:css.analysis.class-dynamic]] A class selector MUST be treated as possibly matching an element whose `class` attribute value has possible values containing the class, or unknown possible values.
- [[req:css.analysis.class-directive]] A class selector `.x` MUST be treated as possibly matching an element with a `class:x` directive, whatever the `class` attribute of the element is (`<p class class:x>` too).
- [[req:css.analysis.class-object-array]] For a `class` attribute whose value is an object or array expression, the keys of the object and the possible values of the array elements MUST be the possible classes; a falsy left operand of `&&` inside an array does not contribute.
- [[req:css.analysis.attribute-values-falsy]] For an expression `a && b` in an attribute value, outside an array of a `class` attribute, the possible values MUST include each falsy value of `a` that Gather knows and that is neither null nor undefined, converted to a string: `title={0 && 'x'}` might be `"0"` or `"x"`.

> NOTE: The reference implementation converts a literal to a string before step 3.a of Gather tests whether it is falsy, so of the falsy literals only `""` is kept: `<p title={0 && 'x'}>` renders `title="0"`, but `p[title="0"]` is reported as unused and removed (likewise `false && 'x'` and `p[title="false"]`). Step 3.a was added by sveltejs/svelte#14714 (commit 015210a1a8a230383303a2c3aa044916a49d2681, svelte 5.16.0), whose comment says that the left operand is included when it is falsy, and which keeps the falsy values that are not nullish; the literal case predates it. Before it, such an expression was unknown, so the selector was used. It is unchanged on the main branch of sveltejs/svelte as of 2026-12-03. The tests `17-styling/analysis-gather-and-falsy-literal` and `analysis-gather-and-falsy-literal-runtime` are expected failures of the reference.

- [[req:css.analysis.spread]] A class, id or attribute selector MUST be treated as possibly matching an element that has a spread attribute, wherever the spread attribute is among the attributes of the element.

> NOTE: The reference implementation examines the attributes in source order and stops at the first attribute with the name of the selector, so a spread attribute after it is not reached: `<p id="y" {...props}>` with `props.id` equal to `"x"` renders `id="x"`, but `#x` is reported as unused and removed. Only `class` and `style` continue past a static value that does not match, to reach their directives. Svelte 4 returned true for an element with a spread attribute before it examined the other attributes; the single loop of `attribute_matches` in `css-prune.js` replaced that at the start of Svelte 5 (sveltejs/svelte commit fe8a9ce31d5fb662b3953b318621ea364992e014). It is unchanged on the main branch of sveltejs/svelte as of 2026-12-03. The tests `17-styling/analysis-attribute-spread-after` and `analysis-attribute-spread-after-runtime` are expected failures of the reference.
- [[req:css.analysis.id]] An id selector MUST be treated as matching only elements whose `id` attribute might equal it.
- [[req:css.analysis.attribute]] An attribute selector MUST be treated as possibly matching only according to AttributeMightMatch: a boolean attribute matches only a selector without a value, and values are compared with the matcher's operator.
- [[req:css.analysis.attribute-case]] Attribute values MUST be compared ASCII case-insensitively when the selector has the `i` flag, or when it has no `s` flag and the attribute is one of those that the HTML Standard lists in [Case-sensitivity of selectors](https://html.spec.whatwg.org/multipage/semantics-other.html#case-sensitivity-of-selectors) (for example `type` and `lang`); otherwise case-sensitively (for example `role`). The flags are ASCII case-insensitive: `[title="a" I]` is `[title="a" i]`.

> NOTE: The reference implementation recognizes only the lower-case flags: `[title="aB" I]` is reported as unused and removed for `<p title="Ab">`, and `[type="aB" S]` is kept for `<p type="Ab">`. This is a defect ([[ref:sec-annex-f-css-attr-flag-case]]); the tests `17-styling/analysis-attribute-flag-upper-case` and `analysis-attribute-flag-upper-case-s` are expected failures.

> NOTE: The reference implementation uses another list of attributes, although its code cites the same section of the HTML Standard. It lacks attributes of the HTML Standard's list (`lang`, `hreflang`, `accept`, `checked`, `disabled`, `media`, `multiple`, `readonly`, `selected` and others), so `p[lang="EN"]` is reported as unused and removed although it matches `<p lang="en">` in a browser; and it has attributes that the HTML Standard compares case-sensitively (`role`, `hidden`, `autocomplete`, `crossorigin`, `loading` and others), so `span[role="BUTTON"]` is kept without a warning although it never matches `<span role="button">`. The list was added by sveltejs/svelte#17712 (commit 60a425193, svelte 5.51.3, issue sveltejs/svelte#17207), which describes it as "sourced from the HTML spec" and aims at matching like the browser; it is unchanged on the main branch of sveltejs/svelte as of 2026-12-03. The tests `17-styling/analysis-attribute-case-html-list` and `analysis-attribute-case-html-list-runtime` are expected failures of the reference.
- [[req:css.analysis.attribute-open]] An `[open]` attribute selector MUST be treated as possibly matching every element whose name in the template is `details` or `dialog` (ASCII case-insensitively), whatever the attributes of the element are: the user agent sets and removes the attribute. A `svelte:element` is not such an element, whatever its tag name is at runtime; for it, the selector is compared with its attributes ([[ref:sec-annex-f-unclear]]).
- [[req:css.analysis.attribute-directives]] A `bind:` directive MUST be treated as possibly providing the attribute of the same name, compared ASCII case-insensitively, unless an attribute whose name differs from it only in letter case precedes it, whose value then decides (step 1 of [[ref:sec-attributemightmatch]]; the HTML parser keeps the first of two such attributes). A `style:` directive MUST be treated as possibly providing the `style` attribute, whatever the `style` attribute of the element is (`<p style style:color="red">` too).

> NOTE: The reference implementation compares the name of a `bind:` directive exactly, so `[VALUE="q"]` is reported as unused and removed for `<input bind:value={v} />` ([[ref:sec-annex-f-css-attr-bind-case]], test `17-styling/analysis-attribute-bind-name-case`), and it does not look beyond a `class` or `style` attribute without a value, so `.x` is reported as unused and removed for `<p class class:x={true}>` ([[ref:sec-annex-f-css-boolean-class]], tests `17-styling/analysis-class-directive-boolean-class`, `analysis-class-directive-boolean-class-runtime` and `analysis-style-directive-boolean-style`). Both are defects.

- [[req:css.analysis.pseudo]] Pseudo-classes other than `:global`, `:has`, `:is`, `:where`, `:not`, `:root` and `:host`, and pseudo-elements, MUST NOT prevent a selector from being treated as matching.
- [[req:css.analysis.descendant]] For descendant and child combinators, the ancestors of an element MUST be its element ancestors in the template, looking through blocks and components, and continuing from every render site of a snippet that contains the element.
- [[req:css.analysis.sibling]] For `+` and `~` combinators, the siblings of an element MUST be determined by PossibleElementSiblings: elements in blocks may or may not be present, an element in an each block may be preceded and followed by elements of other iterations, and render tags and components may contribute elements.
- [[req:css.analysis.sibling-boundary]] The content of a `svelte:boundary` MUST be searched for siblings like the content of a block, from outside the boundary and from inside it: in `<p></p><svelte:boundary><span class="b"></span></svelte:boundary>`, `p + .b` might apply to the `span`.
- [[req:css.analysis.sibling-html]] An `{@html ...}` tag MUST be treated as a possible sibling with unknown content, like a component: `:global(.x) + p` might apply to a `p` after the tag. A selector whose part before the combinator is not global is not affected, because the content of the tag is not scoped.
- [[req:css.analysis.has]] A `:has(...)` pseudo-class MUST be treated as matching an element when one of its argument selectors might match a descendant (or, for a relative argument, a sibling) of the element; when the selector is inside a global context (such as `:root:has(...)` or `:global(...):has(...)`), the element itself is also considered.
- [[req:css.analysis.is-where]] An `:is(...)` or `:where(...)` pseudo-class MUST be treated as matching when one of its argument selectors might match the element, or is global, or is a complex selector with more than one relative selector.
- [[req:css.analysis.not]] A `:not(...)` pseudo-class MUST NOT prevent a selector from being treated as matching, and the selectors in its arguments are never unused.
- [[req:css.analysis.nesting]] A nested rule MUST be matched as if its selector were preceded by the selectors of its parent rule: an explicit nesting selector stands for the parent rule's selectors, and a selector without a nesting selector is treated as a descendant of them.
- [[req:css.analysis.nesting-global-parent]] A complex selector c of a nested rule for which IsNestedInGlobalParent(c, R) is true MUST be treated as used, even if no element of the component might match it, so it is not reported and, unless a rule around it is removed because none of its complex selectors is used, is kept in the effective style sheet.

## Scoped elements {#sec-css-scoped-elements}

- [[req:css.scope.mark]] An element instance MUST bear the component scope if and only if PruneStyleSheet marked the corresponding element as scoped. Other element instances, including elements of the component that no selector might match, MUST NOT bear it.

The scope of an element instance is fixed: it is not affected by changes of its attributes at runtime, by spread attributes, or by `class` values that are not strings.

- [[req:css.scope.mark-stable]] An element instance that bears the component scope MUST keep bearing it when its `class` attribute changes, including when it is set from a spread attribute or a `class:` directive.

## Unused selectors {#sec-css-unused-selector}

A complex selector is **used** if PruneStyleSheet marked it as used. The complex selectors of rules nested in the block of a global block rule are neither used nor unused: they are not analyzed.

### Static semantics: warnings {#sec-css-unused-selector-warnings}

The compiler visits the style sheet in source order, skipping the content of `@keyframes` at-rules (with or without a vendor prefix, such as `@-webkit-keyframes`), the arguments of pseudo-element selectors, the arguments of pseudo-classes other than `:is` and `:where`, and the blocks of global block rules (whose selector lists are visited).

- [[req:css.unused.warning]] The compiler MUST emit a warning with code `css_unused_selector` for each visited complex selector that is not used, unless the complex selector is an argument of a pseudo-class and the complex selector containing that pseudo-class is not used.
- [[req:css.unused.global]] A global complex selector MUST NOT be reported, and `:global(...)` in a complex selector that also has scoped parts does not by itself make the complex selector used.
- [[req:css.unused.list-entry]] Each complex selector of a selector list (of a rule, or of an `:is(...)` or `:where(...)` in a used complex selector) that is not used MUST be reported with a warning of its own, whether or not the other complex selectors of the list are used. (The others can still change whether it is used: `p:has(p)` is not used for `<p>x</p>`, but it is in `:root, p:has(p)`, which puts the rule in a global context, step 1.a.i of [[ref:sec-relativeselectormightapply]].)
- [[req:css.unused.in-is]] A complex selector in the arguments of `:is(...)` or `:where(...)` that might match no element, in the sense of [[ref:css.analysis.is-where]], MUST be reported, provided the complex selector containing the pseudo-class is used.
- [[req:css.unused.global-arguments]] A complex selector in the arguments of a simple selector of a relative selector that satisfies IsGlobalRelativeSelector or IsGlobalLikeRelativeSelector, at any depth, MUST NOT be reported (step 1 of [[ref:sec-prunestylesheet]]): `.a` in `:root:is(.a) p` and `.c` in `p :global:is(.c) span` are not reported, whatever the elements of the component.
- [[req:css.unused.ignore]] If the comment before the top-level `style` element, as defined below, names `css_unused_selector` ([[ref:sec-annex-c-diagnostics]]), the compiler MUST NOT emit `css_unused_selector` for the style sheet.

The **comment before the style element** is the comment that ScriptIgnoreComment finds for the top-level `style` element instead of a `script` element ([[ref:sec-scriptignorecomment]]), if it is a `svelte-ignore` comment ([[ref:sec-svelte-ignore]]): it precedes the element with only white-space text between them. Any other node between them (another comment, non-white-space text, an expression tag, an element) means there is no such comment. A top-level `script` element is not such a node: the comment also counts if scripts stand between them, provided that there is white space immediately before the `style` element. The codes it names are SvelteIgnoreCodes(comment, runes) ([[ref:sec-svelte-ignore]]), evaluated once for the style sheet: in legacy mode the dashed legacy code `css-unused-selector` also names `css_unused_selector`, and in runes mode it is reported once with `legacy_code` ([[ref:markup.ignore.legacy-code]]) and names nothing.

> NOTE: Unlike other warnings, `css_unused_selector` cannot be suppressed with a CSS comment inside the style sheet.
