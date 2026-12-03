---
id: sec-annex-d-style
title: Lean model of styling
---

The library `SvelteStyle` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models chapter 17 ([[ref:sec-styling]]) from the point where a style sheet has been read: the selectors of a style sheet and their matching on a document, the template as the selector analysis sees it ([[ref:sec-css-analysis-template]]), the selector analysis and PruneStyleSheet ([[ref:sec-css-selector-analysis]], [[ref:sec-prunestylesheet]]), the `css_unused_selector` warnings ([[ref:sec-css-unused-selector-warnings]]), effective selectors ([[ref:sec-effective-selector]]) and the effective style sheet ([[ref:sec-effective-style-sheet]]). It proves that scoping preserves matching, that `:global` escapes the scope and the analysis, and that pruning is sound on a fragment of templates and selectors, assuming for attribute values with expressions that PossibleAttributeValues over-approximates them. An executable, `svelte-model css`, runs the model, and a generator produces conformance tests from it that observe scoping through computed styles. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-style-files}

| File | Content |
|---|---|
| `SvelteStyle/Selector.lean` | combinators, matchers, simple, relative and complex selectors (`Simple`, `Rel`, `Cx`), the static predicates of [[ref:sec-global-selectors-static]] (IsUnscopedPseudoClass, IsGlobalRelativeSelector, global blocks, IsGlobalLikeRelativeSelector), CSS text |
| `SvelteStyle/Dom.lean` | the abstract document (`Info`, `Tree`, positions `Pos` as a zipper), Selectors Level 4 matching (`mS`, `mCmp`, `mRels`, `matchesWith`, `matchCx`) with a scope requirement, opaque pseudo-classes (`Opq`), and the HTML Standard's list of attributes whose values are compared case-insensitively (`htmlCiAttributes`, `htmlAttrCi`), which the analysis uses too |
| `SvelteStyle/Template.lean` | the analyzed template (`Node`, `Attr`, `AVal`, `Chunk`, `GExpr`), contexts (`TFrame`, `TRef`), the analyzed elements (`elements`), Gather and PossibleAttributeValues, and the concrete render used by the executable |
| `SvelteStyle/Analysis.lean` | AncestorElements, DescendantElements, PossibleElementSiblings and NestedSiblings, AttributeMightMatch, IsGlobalForMatching, EveryIsGlobal, Truncate, MatchingSelectors, ApplySelector, ApplyCombinator, RelativeSelectorMightApply, and the marks (`Marks`) |
| `SvelteStyle/Scope.lean` | ScopeComplexSelector and ScopeSelectorList (`scopeCx`, `scopeList`) |
| `SvelteStyle/Sheet.lean` | style sheet items, PruneStyleSheet (`prune`, with or without the marking `staticUsed`), the warnings (`warnItems`), the effective style sheet with nesting resolved (`effective`), the document of the concrete render and the rules that apply to its elements |
| `SvelteStyle/Command.lean` | the subcommand `css` ([[ref:sec-annex-d-style-executable]]) |
| `SvelteStyle/Semantics.lean` | the possible renders of a template (`Rend`, `Renders`) with JavaScript as a parameter (`AttrOracle`), the hypothesis `PAVSound` on PossibleAttributeValues, the hypothesis `GatherSound` on the oracle, and `pavSound_single` |
| `SvelteStyle/Lemmas.lean` | lemmas on `mS`, `mCmp` and `mRels` |
| `SvelteStyle/ScopeProofs.lean` | `scope_matches`, `scope_global_eq`, `global_matches` |
| `SvelteStyle/PruneProofs.lean` | `prune_sound`, `prune_sound_gather`, `prune_sound_scoped`, `global_used` and their lemmas |
| `SvelteStyle/Examples.lean` | `#guard` checks of the analysis, of effective selectors and of `css`, a possible render (`t1_renders`) and an application of `prune_sound` with all its hypotheses discharged, the counterexamples of [[ref:sec-annex-d-style-not-proved]], and the effect of `staticUsed` |
| `SvelteStyle/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem |
| `tools/gen-lean-style-tests.js` | the test generator ([[ref:sec-annex-d-style-tests]]) |
| `tests/suite/90-formal-style/` | the generated tests |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models. `SvelteStyle` imports `SvelteCore` (for the command registry) and changes nothing in it; it does not yet read `SvelteCore`'s style sheet syntax (`Css`), so the executable takes the model's own JSON.

## The model {#sec-annex-d-style-model}

**Selectors.** A complex selector (`Cx`) is a list of relative selectors (`Rel`), each with an optional combinator and a compound selector, a list of simple selectors (`Simple`): `&`, type (with namespace), id, class, attribute (name, matcher, value, flags), pseudo-class and pseudo-element (with optional arguments), An+B, percentage, and `scope`, the scope requirement `.S` that effective selectors add ([[ref:sec-styling-terms]]), which does not occur in a style sheet. Complex and relative selectors carry ids, so that the analysis can mark them as used and scoped.

**Documents and matching.** A document is a tree of elements (`Tree`), each with a name, attributes, an optional source (the element of the template it is an instance of) and whether it bears the scope. `mRels o req rels k p` matches the first `k` relative selectors with the last at position `p`, right to left, following the combinators; `req r q` is a requirement on the element `q` matched by `r`, used for the scope. Type selectors and attribute names are compared ASCII case-insensitively, and attribute values ASCII case-insensitively for the flag `i`, or without the flag `s` for the attributes that the HTML Standard lists (`htmlAttrCi`, [[ref:sec-normative-references-html]]); attribute selectors follow Selectors Level 4 (an empty value matches nothing for `~=`, `^=`, `$=` and `*=`); `:is`, `:where` and `:global(...)` match when an argument matches, `:not` when none does, `:has` when an argument, anchored at the element, matches; `:root` matches the document element; `:host` and `&` match nothing (nested rules are desugared before matching). Every other pseudo-class and pseudo-element is opaque: an arbitrary predicate `Opq`, and every theorem holds for every interpretation.

**Template.** The analyzed template is a tree of regular elements (with ids), `svelte:element`, blocks with alternative fragments (if, await, key), each blocks with a body and an optional `{:else}`, components with children, `{@html ...}` tags and text. Attributes are attributes with no value, a text value or chunks of text and expressions, `class:` and `style:` directives, `bind:` directives and spread attributes. An expression is seen through its form for Gather (`GExpr`). An element is referred to with its context (`TRef`), the list of fragments around it.

**Analysis.** The algorithms of [[ref:sec-css-selector-analysis]] are transcribed step by step. Their recursion is bounded by a fuel; out of fuel every function answers true (might apply), which only makes the analysis more permissive. PruneStyleSheet returns the marks: the used complex selectors, the scoped elements and the scoped relative selectors. By default the model also marks as used the complex selectors in the arguments of the simple selectors of a global or global-like relative selector, whatever the template (`staticUsed`, as the reference implementation does in its analysis phase). Step 1 of [[ref:sec-prunestylesheet]] was added for this finding, so `prune sheet t fuel true` (the default, `staticMarks: true` in the executable) is PruneStyleSheet as specified, and `prune sheet t fuel false` is PruneStyleSheet without step 1. The difference is observable: for `<p>t</p>` with `:root:is(.a) p { ... }`, PruneStyleSheet without step 1 would require a `css_unused_selector` warning for `.a`; the specification ([[ref:css.unused.global-arguments]]), the reference and the model by default report none (`Examples.lean`, test `17-styling/analysis-global-like-arguments`).

**Possible renders.** `Rend O target ts` relates a node or fragment of the template to the element trees it can produce: an element produces one element instance whose source is the element with its context, whose attributes are allowed by the template (`AttrsOK`: each attribute has a value of the first template attribute with its name, `""` for a boolean attribute, and the values of expressions are given by the oracle `O`), and which may bear the scope or not; `svelte:element` produces nothing or an instance with any name; a block with alternative fragments produces one of them; an each block produces its `{:else}` fragment or one or more iterations. JavaScript is a parameter: `AttrOracle` says which String values an expression can have.

## Theorems {#sec-annex-d-style-theorems}

**Scoping preserves matching** ([[ref:sec-scopecomplexselector]], [[ref:css.global.fn-compound]]). For a complex selector of a rule without a parent rule whose relative selectors are in the fragment `Rel.scopeFrag` (a global relative selector starts with `:global(...)` around one compound selector; any other has no `:is`, `:where`, `:has` or `:not` with arguments):

```lean
theorem scope_matches (o : Opq α) (sc : List Nat) (b : Bool) (c : Cx)
    (hf : ∀ r ∈ c.rels, r.scopeFrag = true) (p : Pos α) :
    matchCx o (scopeCx sc false b c) p = matchesWith o (scopeReq sc) c p
```

The effective selector matches an element exactly when the selector, with each `:global(...)` read as its argument, matches it with every relative selector that receives the scope requirement matched by an element that bears the scope; for every set of scoped relative selectors, every specificity state, every interpretation of the opaque pseudo-classes and every document. Which relative selectors receive the requirement (`needsScope`: marked as scoped, not global, not a single `:is` or `:where`, no `&`, not a compound of pseudo-classes starting with `:root` or `:host`) is the decision of ScopeComplexSelector itself, not an independent property: the theorem shows that where the scope is inserted, and how `:global(...)` is unwrapped, do not change matching beyond requiring the scope on exactly those relative selectors.

**`:global` escapes the scope** ([[ref:css.global.fn]]). If every relative selector of `c` is global, each `:global(B)` around one compound selector `B`, then `scopeCx sc false b c = ⟨c.id, c.rels.map Rel.unglobal⟩` (`scope_global_eq`): the effective selector has no scope requirement, whatever was marked; and

```lean
theorem global_matches (o : Opq α) (sc : List Nat) (b : Bool) (c : Cx)
    (hg : ∀ r ∈ c.rels, r.isGlobal = true ∧ r.globalCompound = true) (p : Pos α) :
    matchCx o (scopeCx sc false b c) p = matchCx o c p
```

**`:global` escapes the analysis** ([[ref:sec-css-unused-selector]], [[ref:sec-isglobalrelativeselector]]). A complex selector of a rule at the top level of the style sheet whose relative selectors are all global is used, for every template, every fuel, and with or without the marking `staticUsed`:

```lean
theorem global_used (t : List Node) (sheet : List Item) (sel : List Cx) (block : List Item)
    (hrule : Item.rule sel block ∈ sheet) (c : Cx) (hc : c ∈ sel)
    (hg : ∀ r ∈ c.rels, r.isGlobal = true) (fuel : Nat) (sx : Bool) :
    c.id ∈ (prune sheet t fuel sx).used
```

**Pruning is sound** ([[ref:sec-prunestylesheet]]), on a fragment and under a hypothesis on attribute values. Let `c` be a complex selector of a rule at the top level of the style sheet whose relative selectors are compounds of type, id, class and attribute selectors joined by descendant and child combinators (`PlainRels`), none of them after a global block (the analysis compares attribute values with the case sensitivity of HTML, `htmlAttrCi`, so every attribute selector is in the fragment). Let `t` be a template whose elements have only attributes with values (no directives, no spread attributes, no boolean attributes), and `O` an oracle such that, for every attribute value with expressions, every value of the chunks that satisfies a test of AttributeMightMatch is matched by a value of PossibleAttributeValues (`AttrsHyp`, `PAVSound`). `PAVSound` is a property of PossibleAttributeValues and the oracle together, not a hypothesis on JavaScript alone, and it is false for some templates under an oracle faithful to ECMAScript (the first and third counterexamples of [[ref:sec-annex-d-style-not-proved]]); so for attribute values with expressions, `prune_sound` rests on this premise. Let `F` be a possible render of `t`, placed under an element `top` that is not part of it. If `c` matches an element of that document with each of its relative selectors matching an element instance of the render (an element that bears the scope or has a source), then PruneStyleSheet marks `c` as used, for every fuel and with or without `staticUsed`: it is kept, and no `css_unused_selector` warning is reported for it.

```lean
theorem prune_sound (O : AttrOracle) (o : Opq TRef) (t : List Node) (sheet : List Item)
    (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hpl : PlainRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHyp O (elements t))
    (F : List (Tree TRef)) (hF : Renders O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (prune sheet t fuel sx).used
```

The premise is discharged by a hypothesis on the oracle alone where PossibleAttributeValues is exact enough: `GatherSound O isClass g` says that every value the oracle gives the expression `g` is one of the values Gather computes for it, when they are known. An oracle faithful to ECMAScript satisfies it for literals, conditional expressions, `||`, `??` and expressions that Gather does not know, but not for every `&&` (Gather step 3.a). `pavSound_single` proves `PAVSound` from `GatherSound` for attributes whose value is a single expression, and

```lean
theorem prune_sound_gather (O : AttrOracle) (o : Opq TRef) (t : List Node) (sheet : List Item)
    (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hpl : PlainRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hA : ∀ x ∈ elements t, attrsCore x.node.attrs = true ∧
      ∀ n cs, Attr.attr n (.chunks cs) ∈ x.node.attrs →
        ∃ g rt, cs = [.expr g rt] ∧ GatherSound O (ciEq n "class") g)
    (F : List (Tree TRef)) (hF : Renders O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (prune sheet t fuel sx).used
```

is `prune_sound` for such templates (text values and values without expressions need no hypothesis).

`prune_sound_scoped` combines `prune_sound` with `scope_matches`: under the same hypotheses, if the effective selector of `c` in which every relative selector receives the scope requirement matches an element of the document, `c` is used. The proof rests on three facts about possible renders: the source of every element instance is an analyzed element; the source of the parent of an element instance is the element parent of its source, and the sources of its ancestors are the element ancestors of its source (`rend_good`, `good_anc_src`), so AncestorElements over-approximates the ancestors of a render; and AttributeMightMatch is true for every attribute value that satisfies the test of an attribute selector (`attributeMightMatch_sound`). ApplySelector answers true when it runs out of fuel, and the theorems are stated for every fuel.

The hypotheses can be met together: `Examples.lean` proves that `<div><p class="b"></p></div>` has a possible render (`t1_renders`) and applies `prune_sound` to it with `div > p`, discharging every hypothesis, for every fuel.

### Not proved {#sec-annex-d-style-not-proved}

- **Soundness beyond the fragment.** `prune_sound` does not cover sibling combinators, pseudo-classes (`:is`, `:where`, `:not`, `:has`, `:global(...)` inside a compound), nested rules, `svelte:head`, snippets, components and `{@html ...}` tags (templates containing them have no possible render in `Rend`, so the theorem says nothing about them), directives, spread and boolean attributes, attribute selectors on which the two case lists disagree, and documents with several instances of the component.
- **Attribute values with expressions.** Soundness for them is assumed (`PAVSound`), not proved, except for values that are a single expression, under `GatherSound`. In particular it is not proved for `~=` (for which PossibleAttributeValues is meant to be exact per word) on values mixing text and expressions.
- **The analysis is not sound beyond it.** The analysis does not over-approximate in general. `Examples.lean` evaluates each of the following with the model, and each was reported unused by the reference implementation (svelte 5.59.2) although the selector matches an element instance of the component in some render. Each was resolved as follows:
  - PossibleAttributeValues for operators other than `~=`: `<p title="y {a ? 'x' : 'z'}">` with `p[title="y x"]` ([[ref:sec-possibleattributevalues]], [[ref:sec-attributemightmatch]] step 1.j). Specified behavior: [[ref:sec-css-selector-analysis]] no longer claims that the analysis over-approximates and lists this case in a NOTE.
  - The case of attribute values ([[ref:css.analysis.attribute-case]]): the list of step e of [[ref:sec-relativeselectormightapply]] was not the HTML Standard's; `<p lang="en">` with `p[lang="EN"]` is unused, but a browser compares `lang` case-insensitively (also `hreflang`, `media`, `accept`, `checked`, `disabled`, ...; conversely the list has `role`, `hidden`, `autocomplete`, ..., which HTML compares case-sensitively). A defect of the reference: step e now uses the HTML Standard's list ([[ref:sec-annex-f-css-attr-case]]), and so does the model (`Examples.lean` checks that `p[lang="EN"]` is used).
  - Boolean attributes: `<input disabled>` with `input[disabled=""]` (step 1.f). Specified behavior, listed in the NOTE of [[ref:sec-css-selector-analysis]].
  - Gather step 3.a: `title={0 && "x"}` renders `title="0"`, but `p[title="0"]` is unused. A defect of the reference: Gather keeps the values of literals, and step 3.a keeps every falsy value that is not nullish ([[ref:css.analysis.attribute-values-falsy]], [[ref:sec-annex-f-css-gather-falsy]]).
  - `:global(...)` with a complex argument (step c.ii of [[ref:sec-relativeselectormightapply]]): `<div class="b"><p class="c"></p></div>` with `:global(.a .b) > .c`, while `:global(.a) .b > .c` is used. Specified behavior, listed in the NOTE.
  - Components that render their children twice: `<C><i></i></C>` with `i + i`. Specified behavior, listed in the NOTE.
  - NestedSiblings skips components inside blocks ([[ref:sec-possibleelementsiblings]]): `{#if x}<C><i></i></C>{/if}<p></p>` with `i + p`. A defect of the reference: NestedSiblings now scans components ([[ref:sec-annex-f-css-sibling-nested]]).
  - AncestorElements is transparent for components with `>`: `<div><C><p class="b"></p></C></div>` with `:global(.a) > .b`. Specified behavior ([[ref:css.analysis.descendant]]), listed in the NOTE.
  - `{@html ...}` may render siblings: `<div>{@html s}<p></p></div>` with `:global(.x) + p`. Specified behavior, listed in the NOTE.
  - A spread attribute after an attribute of the same name: `<p id="y" {...{id:'x'}}>` with `#x` (outside the fragment of `prune_sound`). A defect of the reference: step 1.a of [[ref:sec-attributemightmatch]] now returns true when a spread attribute follows ([[ref:css.analysis.spread]], [[ref:sec-annex-f-css-spread-after]]).
- **Other findings.** Attribute selectors on `class` see the scope class in the reference implementation (`[class="a"]` is used for `<p class="a">` but never matches); which of them match a scoped element instance is now implementation-defined ([[ref:sec-styling-terms]]), and the generator avoids `class` in attribute selectors. For a compound selector of pseudo-classes that starts with `:root` or `:host` and contains `:global(...)` (`:root:global(.x):has(p)`), the reference decides whether to add the scope from the simple selectors before `:global(...)` is unwrapped; step 2.c.iii of [[ref:sec-scopecomplexselector]] now does the same (test `17-styling/global-root-global-compound`). Two differences are not observable and were left as they are: the reference's `is_outer_global` is also true for a bare `:global` followed by simple selectors that are not pseudo-classes (step 4.a of [[ref:sec-applyselector]]), which Truncate removes before ApplySelector sees them; and the reference's IsGlobalForMatching is true for a relative selector without simple selectors ([[ref:sec-everyisglobal]]), which does not occur.
- **Fuel.** The analysis of the model is bounded by a fuel; no lemma shows that some fuel gives the result of the unbounded algorithms of [[ref:sec-css-selector-analysis]], or that `defaultFuel` suffices for a given style sheet and template. The soundness theorems hold for every fuel because running out of fuel answers true.
- **The CSS text.** The theorems are about selectors as values; the printing of effective selectors and the commenting out of unused selectors in the CSS output ([[ref:sec-css-output]]) are not proved.
- **The marks of scoped elements.** No theorem relates the scoped elements of the marks to the elements that a used selector matches.

## The executable {#sec-annex-d-style-executable}

`svelte-model css` reads an object `{template, sheet, scope?, staticMarks?}` (or an array of them), where `template` is a list of `Node` and `sheet` a list of `Item` in the JSON of their Lean declarations, and `staticMarks` (default true) says whether PruneStyleSheet adds the marking `staticUsed` ([[ref:sec-annex-d-style-model]]), and writes for each an object with:

- `used`, `scopedElements`, `scopedRelatives`: the marks of PruneStyleSheet;
- `warnings`: the number of `css_unused_selector` warnings;
- `effective`: the selector lists of the effective rules, with nesting resolved, printed with the class `scope` (default `S`) for the scope;
- `applied`: for each element instance of the concrete render of the template (the fragment `pick` of each block, `count` iterations of each each block, `rt` values for expressions and spread attributes, a component rendering its children once), in document order, its element id, whether it bears the scope, and the properties of the effective rules that match it.

## Generated tests {#sec-annex-d-style-tests}

`node tools/gen-lean-style-tests.js` writes 144 tests into `tests/suite/90-formal-style/` (kind `runtime`, modes `client` and `hydrate`: server rendering has no computed styles), 16 in each of nine families: `compound`, `descendant`, `siblings`, `mixed`, `dynamic`, `components`, `global`, `pseudo` and `nesting`. Each test is a component with a random template (elements respecting phrasing content, if, each and key blocks, `svelte:element`, a child component that renders its children, static, dynamic and boolean attributes, `class:` directives) and random rules, each with one declaration of its own non-inherited property, plus a `.probe` rule. The test mounts the component and checks, for every element of the target in document order, which of the properties apply (`getComputedStyle`) and whether the element bears the scope (adding the class `probe` makes the `.probe` rule apply only to elements that bear it), and the `css_unused_selector` warnings. Neither the scope class nor the CSS text is asserted. `--seed` and `--count` select the components, `--model` is the command that runs the model (default `formal/lean/.lake/build/bin/svelte-model`, to which `css` is appended), and `--check` compares a fresh generation with the files in place. The tests run with `node tests/harness/run.js suite/90-formal-style`.

Against svelte 5.59.2, 141 tests pass. `global-005`, `global-009` and `global-014` fail because of a defect of the reference in the CSS output ([[ref:sec-annex-f-css-unused-global]]), and are expected failures in client and hydrate mode: when the selector list of a rule mixes used and unused complex selectors and an unused one starts with `:global(...)` and is first, or ends with `:global(...)` and is last, the comment that removes it is not opened or not closed. `<div>x</div><style>div, p:global(.x) { color: red; } span { color: blue }</style>` compiles to `div.svelte-70s02x /* (unused) p.x { color: red; } /* (unused) span { color: blue }*/`, so the rule and the rules after it up to the next `*/` are lost; `:global(.x) p, div` loses the opening `/*` and gives `.x p,*/ div.svelte-70s02x { ... }`, whose selector is invalid, so the rule is dropped (in `global-005`, `.a + p.b > p,*/ .svelte-70s02x.b {...}`). The unused selector itself does not become live. This violates [[ref:css.scope.unused-removal]]; the hand-written test `17-styling/scope-unused-global-in-list` shows both forms. The defect is also present on the main branch of sveltejs/svelte (commit b3d8f3e68).

The values of attributes and attribute selectors in the generated tests are lowercase, so the case lists of the analysis and of HTML ([[ref:sec-annex-d-style-not-proved]]) agree on them.

## Simplifications {#sec-annex-d-style-simplifications}

- **Input.** The model starts from its own selector and template syntax, not from `SvelteCore`'s style sheet syntax; the generator writes both the component source and the model's input. Ids of complex and relative selectors are assumed unique.
- **Template.** Snippets and render tags, `svelte:head`, `svelte:boundary`, the special elements, `select` and `option` handling in AncestorElements, and `svelte:self` are not modelled. A component is one node with children; the analysis treats it as the specification says, and the concrete render renders its children once.
- **Values.** Gather sees an expression through its form (`GExpr`); every other expression is unknown. The concrete render uses a given String for each expression (`rt`).
- **Documents.** Text nodes, namespaces and the case of attribute names other than ASCII case-insensitive comparison are not modelled; attribute values are compared as in an HTML document (`htmlAttrCi`), and documents of other kinds (SVG and MathML elements, XML documents) are not modelled; pseudo-classes other than the logical ones, `:root` and `:host` are opaque.
- **PruneStyleSheet.** The marking `staticUsed` is step 1 of [[ref:sec-prunestylesheet]]; the model can leave it out (`sx = false`, [[ref:sec-annex-d-style-model]]), and the theorems hold with and without it.
- **Changes of the specification not yet in the model.** After the findings above, the specification changed in five places. The model follows two of them: step 1.a of [[ref:sec-attributemightmatch]] returns true when a spread attribute follows the attribute (`attributeMightMatch` is true when the element has a spread attribute, and `attributeMightMatchList` is the loop of the other steps), and step e of [[ref:sec-relativeselectormightapply]] uses the HTML Standard's list (`htmlAttrCi`). It does not follow the other three yet: Gather keeps the values of literals and step 3.a keeps every falsy value that is not nullish (the model's literals are strings, and only `""` is falsy); NestedSiblings scans components (`scanOne` gives them nothing, where it should give `.comp` as probably and their NestedSiblings, without ending the scan); and step 2.c.iii of [[ref:sec-scopecomplexselector]] looks at the simple selectors before `:global(...)` is unwrapped (`addScope` is applied to the unwrapped list). The generated tests contain none of the three cases (no `&&`, no component in a block or in the children of a component scanned by a sibling combinator that depends on it, no `:root`), so they do not depend on them. The theorems are stated for the model as it is.
- **Style sheets.** At-rules are kept with their blocks (keyframes are not analyzed, as [[ref:sec-css-keyframes-static]] says); keyframe names, `@container` and `@media` conditions, custom properties ([[ref:sec-component-custom-properties]]) and the CSS output text are not modelled.
- **Fuel.** The analysis is bounded by a fuel (400 by default); out of fuel it answers true. That some fuel reaches the result of the unbounded algorithms is not proved.
- **Possible renders.** `Rend` has no rules for components, `{@html ...}` tags and the special elements, and lets every element instance bear the scope or not.
- **Attribute values.** The soundness theorem assumes `PAVSound`, a property of PossibleAttributeValues and the oracle; it is derived from a hypothesis on the oracle only for values that are a single expression (`pavSound_single`).
