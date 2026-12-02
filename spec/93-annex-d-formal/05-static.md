---
id: sec-annex-d-static
title: Lean model of the static semantics
---

The library `SvelteStatic` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models the static semantics of components: the scopes and bindings of [[ref:sec-scoping]], mode determination ([[ref:sec-mode-determination]]), the placement and arguments of runes ([[ref:sec-runes-early-errors]], [[ref:sec-isvalidstateruneplacement]], [[ref:sec-props-rune-early-errors]]), the classification of `$` references ([[ref:sec-classifydollarreferences]]), and the early errors and compile warnings of the template chapters that the model decides. Its main function, `check`, maps a component of the abstract syntax of `SvelteCore` to the list of its diagnostics, each a code of Annex C with the span of the node it is reported for. The library states and proves basic properties of the model, and an executable differential test compares `check` with the codes that the reference test suite expects. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-static-files}

| File | Content |
|---|---|
| `SvelteStatic/Syntax.lean` | the oracle `JsStatic`, its data form `StaticTable`, and `CheckOptions` |
| `SvelteStatic/Diagnostic.lean` | the decided codes (`Code`), their severities, and diagnostics |
| `SvelteStatic/Scope.lean` | bindings, frames, scope chains (`Env`), `resolve` (ResolveBinding) and the relation `Resolves` |
| `SvelteStatic/Analysis.lean` | the scope tree of a component, the fragments of JavaScript with their scope chains and places, the references and their bindings, GetRuneName, IsStoreSubscription, FreeRuneReference and DetermineComponentMode |
| `SvelteStatic/Checks.lean` | the checks, one function per group of clauses, and `check` |
| `SvelteStatic/Command.lean` | the subcommand `check` of `svelte-model` |
| `SvelteStatic/Theorems.lean` | the theorems of [[ref:sec-annex-d-static-theorems]] |
| `SvelteStatic/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem |
| `tools/lean-check/convert.js` | the front end of the differential test: a component as `check` input, and `metaPlaceholderSource` ([[ref:sec-annex-d-static-differential]]) |
| `tools/lean-check/run.lean` | a fallback runner of `check` through `lake env lean --run` |
| `tools/lean-check-diff.js` | the differential test ([[ref:sec-annex-d-static-differential]]) |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models (for a helper, the clause whose notion it computes, or [[ref:sec-annex-d-static-executable]] for the data forms). `SvelteStatic` adds nothing to `SvelteCore`.

## JavaScript {#sec-annex-d-static-javascript}

JavaScript is not formalized ([[ref:sec-annex-d-core-javascript]]). `check` takes the syntax oracle `JsSyntax` of `SvelteCore` (shapes, declarations with their forms and function depths, references with their roles, top-level `await`) and a second oracle, `JsStatic`, for the ECMAScript facts that the rune and store rules need and that `JsSyntax` does not give:

- `boundNames`: the BoundNames of a pattern, a parameter list or a lexical declaration, in source order (the names that a context pattern, a snippet parameter list, a `@const` pattern or a declaration tag declares, [[ref:sec-template-declarations]]);
- `site`: the syntactic context of a free reference (`RefSite`): the member accesses and calls that start at it (the keypath of [[ref:sec-getrunename]], with, for a call, which arguments are spread elements, whether the call is optional, and whether an argument contains `await`), the parent of the outermost expression so reached (a variable declarator with its kind, its binding target and whether it is at the top level of its fragment; a class field; an assignment; an expression statement; a default value in a pattern, with the initializer of the declarator whose object pattern contains it; an argument of a call, not of a `new` expression; and so on), and, for a reference `$s`, whether `s` resolves to a binding declared inside the same fragment ([[ref:sec-classifydollarreferences]] step e).

The answers are syntax: which node is the parent, and its syntactic attributes (the operator of an assignment, whether a class field is static). What depends on scopes and runes is decided by the model from them: for example, whether the initializer of the declarator of a default value is a `$props()` call ([[ref:bindable.early.location]]) is GetRuneName of that initializer in the scope of the fragment, not an answer of the oracle. The placement rules of the runes ([[ref:sec-isvalidstateruneplacement]], [[ref:sec-props-rune-early-errors]]) are therefore stated over the syntactic parent that the oracle reports.

Both oracles are parameters of the model, never axioms: every theorem holds for every oracle. Two conventions fix how a fragment answers them:

- **Statement fragments.** The script of a component is one fragment per top-level statement. The references of a fragment include the references to names that other top-level statements of the same script declare; `check` resolves them in the scope chain of the script, where these names are declared.
- **Patterns.** The shape of a binding pattern is the shape of the corresponding literal (the cover grammar of ECMA-262): an object pattern has the shape of an object literal, an array pattern of an array literal, a pattern with a default value of an assignment with `=`, and a rest element of a spread element. The rules of [[ref:sec-props-rune-early-errors]] read the pattern of a `$props()` declaration this way.

## Model {#sec-annex-d-static-model}

**Scopes.** A scope chain (`Env`) is a list of frames, innermost first; a frame is the kind of its scope and its bindings, in the order of [[ref:sec-scope-tree]] and [[ref:sec-template-declarations]]. `resolve env n` is ResolveBinding ([[ref:sec-resolvebinding]]): the first frame, from the inside, that declares `n` decides. The relation `Resolves env n b` states the same declaratively. The analysis builds the module scope, the instance scope (whose parent is the module scope), the root template scope, and a scope for each fragment of the template, each `#each` body, each snippet, and each clause of an `#await` block, and gives every fragment of JavaScript its scope chain and its place (module script, instance script or template).

**Mode.** `determineMode` is DetermineComponentMode ([[ref:sec-determinecomponentmode]]): the `runes` option of `<svelte:options>` or of the compile options, and otherwise runes mode exactly when the instance script or the template has a top-level `await` or a free reference is a rune reference ([[ref:sec-freerunereference]]). `isStoreSubscription` is IsStoreSubscription ([[ref:sec-isstoresubscription]]) and `isStoreCandidate` is IsStoreSubscriptionCandidate ([[ref:sec-isstoresubscriptioncandidate]]).

**Expressions of any depth.** TypeScript erasure (`eraseTs`), the keypath of GetRuneName (`calleePath`) and the root of a `bind:` member chain (`memberRoot`) follow the syntax oracle to any depth. They recurse on the length of the source text of the expression, which is longer than that of its operand for every answer an ECMAScript parser gives; an answer whose operand is not shorter ends the recursion.

**Checks.** `check` is the concatenation of the checks of the groups below, each a list comprehension over the bindings, references, fragments or nodes of the component. It lists every early error that the component violates, not only one: the specification lets an implementation report any one of several applicable codes ([[ref:sec-diagnostic-codes]], and the NOTE of [[ref:sec-runes-early-errors]]). Where the specification orders the checks, the later errors are not listed when an earlier one applies: the steps of ClassifyDollarReferences for one name, each of which throws ([[ref:sec-classifydollarreferences]]); the spread check of a call of `$props`, `$props.id`, `$bindable`, `$host` or `$inspect.trace`, which precedes the other checks of the call ([[ref:props.early.spread-precedence]]); and the argument check of `$host`, which precedes its placement check ([[ref:host.early.arguments]]).

| Group | Clauses |
|---|---|
| duplicate declarations, reserved names, `$`-prefixed globals, `arguments` | [[ref:sec-scopes-early-errors]], [[ref:sec-checkdeclaredname]] |
| store subscriptions and their conflicts with snippets | [[ref:sec-classifydollarreferences]] |
| imports and exports, `$$props`, `$:` in runes mode | [[ref:sec-mode-early-errors]] |
| rune names, arguments and placement; `$props` patterns | [[ref:sec-runes-early-errors]], [[ref:sec-isvalidstateruneplacement]], [[ref:sec-props-rune-early-errors]] |
| assignments and bindings to constants, each items and snippet parameters | [[ref:sec-scopes-early-errors]] |
| `await` and `experimental.async` | [[ref:sec-mode-early-errors]] |
| elements, attributes, directives, blocks and special elements, and the placement, number and content of `<svelte:options>` | the early errors and warnings of chapters 09 to 17, [[ref:options.element.duplicate]], [[ref:options.element.placement]], [[ref:options.element.content]] |
| script attributes and `<svelte:options>` warnings, `non_reactive_update` | Annex C |

Warnings honor `svelte-ignore` comments ([[ref:sec-svelte-ignore]], [[ref:sec-svelteignorecodes]]) in the template.

## Coverage {#sec-annex-d-static-coverage}

The model decides 92 codes of Annex C ([[ref:sec-diagnostics-catalogue-compile-errors]], [[ref:sec-diagnostics-catalogue-compile-warnings]]), listed in `Code`: 79 compile errors and 13 compile warnings. For a decided code, `check` reports it exactly where the model's clauses require it. A code that is not decided is never reported; whether a component has such an error is not modelled. Not decided are:

- the syntax errors and the supplemental syntax of the grammar chapters (the library `SvelteSyntax`, [[ref:sec-annex-d-syntax]]);
- the validation of compile options and of `<svelte:options>` values;
- the codes about CSS, accessibility (`a11y_*`), the placement of HTML elements (`node_invalid_placement`), the names and targets of `bind:` directives (`bind_invalid_name`, `bind_invalid_target`), TypeScript features, `state_referenced_locally`, `element_implicitly_closed`, and the legacy codes of [[ref:sec-annex-b-legacy]] other than those in `Code`;
- every code that depends on more than one component file.

## The executable {#sec-annex-d-static-executable}

`svelte-model check` ([[ref:sec-annex-d-core-executable]]) reads one object, or an array of objects, with the fields `component` (a `SvelteCore.Component`), `syntax` (a `SyntaxTable`), `static` (a `StaticTable`) and `options` (`runes`, `customElement`, `experimentalAsync`), and writes, for each, the mode and the diagnostics (`code`, `severity`, `span`).

`tools/lean-check/convert.js` produces this input. It parses the component with the reference parser (`parse` of `svelte/compiler`, modern AST), not with the Lean parser, because `SvelteSyntax` produces parse trees, not the abstract syntax. It converts the tree to `SvelteCore.Component`, and computes the oracle tables with its own ECMAScript scope analysis over the ESTree of each fragment: declarations, references with their roles, bound names, reference sites and the shapes of expressions and patterns. The tables are data: what the analysis computes is ECMA-262, not the analysis of the reference compiler.

## Differential test {#sec-annex-d-static-differential}

`node tools/lean-check-diff.js` (after `lake build`) runs `check` on every test of `tests/suite` of kind `compile-error`, `compile-warning` or `compile` whose input is in the formalized subset: a single `main.svelte`, compile options among those `check` reads or that do not affect the static semantics, and a source text that the reference parser accepts.

The reference parser raises `svelte_meta_duplicate`, `svelte_meta_invalid_placement` and `svelte_meta_invalid_content` itself, before there is an AST, so a test that expects one of these codes cannot be converted directly. For such a source, `metaPlaceholderSource` writes the tag names `svelte:window`, `svelte:document`, `svelte:body`, `svelte:head` and `svelte:options` with `-` instead of `:` (the same length, so no position changes), the reference parser reads them as regular elements, and the converter turns them back into the special elements. The model then decides the code from the abstract syntax.

The comparison of codes does not depend on the order of the diagnostics, because the specification does not order early errors:

- `compile-error` with a decided code: `check` must report that code among its errors;
- `compile-error` with a code that is not decided: `check` must report no error;
- `compile-warning` and `compile`: the decided warnings of `check` must be the expected decided warnings, as a multiset;
- `compile` without expected warnings: `check` must report no error.

For an agreeing `compile-error` test, the other decided errors that `check` reports are listed (`--verbose`) as additional errors, since the reference reports only one error and cannot confirm them. The run also prints the score of a model that reports nothing, which agrees with every test that expects no decided code.

When this clause was written, 1,964 tests were in the subset (37 of them through placeholder elements) and 1,950 agreed: 702 with a decided error code, 261 with an error code that is not decided, 958 with warnings, and 29 accepted components. A model that reports nothing would agree with 1,187 of them, so the evidence is in the 702 decided error codes (of 713 tests that expect one) and in the warnings that tests expect. Every one of the 92 decided codes is expected by at least one test in the subset. 14 agreeing tests have additional errors; each is a separate rule that the component also violates (for example an `export let` of a `$derived` in runes mode, which violates [[ref:source.export.let-runes]] and [[ref:source.export.derived]], or a second misplaced `svelte:window`, which is both duplicated and misplaced). The run takes about 10 seconds with the executable and 25 seconds with the fallback runner. The 14 disagreements are the simplifications marked "(differential)" below.

## Theorems {#sec-annex-d-static-theorems}

Every theorem is checked by the kernel and listed in `SvelteStatic/Axioms.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. They hold for every oracle. They are of four kinds.

**Properties stated in the terms of the specification**, independent of how `check` is written:

- **Scope resolution** ([[ref:sec-resolvebinding]]). `resolve_iff : resolve env n = some b ↔ Resolves env n b`, where `Resolves` is ResolveBinding as a relation, step by step; uniqueness, `Resolves.unique`; totality, `resolve_total`; innermost wins, `resolve_innermost : resolve env n = some b ↔ ∃ pre fr post, env = pre ++ fr :: post ∧ (∀ f ∈ pre, f.lookup n = none) ∧ fr.lookup n = some b`; `resolve_name`, `resolve_eq_none_iff`, `resolve_append_of_none`; and a `Decidable` instance for `∃ b, Resolves env n b`. These are about resolution in any scope chain.
- **The scope tree** ([[ref:sec-scope-tree]]). These connect the scope chains that the analysis builds to the scope tree. `visitNodes_nested` (by induction over all the visit functions): the scope of every fragment nested in a fragment is a proper descendant of that fragment's scope. `fragVisits_env`: the chain of every fragment of the template ends with the template, instance and module scopes. `fragOccs_env`: every JavaScript fragment is evaluated in the module scope (a statement of the module script), in the instance scope (a statement of the instance script), or in a proper descendant of the instance scope (a fragment of the template). `template_resolve`: a reference in the template that no enclosing template scope declares resolves as in the instance scope ([[ref:scope.shadowing]], [[ref:scope.instance-shadows-module]]).
- **Store subscriptions and the mode** ([[ref:sec-isstoresubscription]], [[ref:sec-isstoresubscriptioncandidate]]). `isStoreSubscription_eq_candidate`: when the runes option is not false, IsStoreSubscription and IsStoreSubscriptionCandidate classify every rune name alike. `legacy_dollar_isStoreSub`: in legacy mode (whether the runes option is false or absent), every dollar reference is a store subscription.
- **Early errors, end to end.** `check_constTag_state` ([[ref:state.placement.const-tag]]): in runes mode, `check` reports `state_invalid_placement` for a `$state(...)` or `$derived(...)` call that is the initializer of a `{@const}` tag. `check_assign_constant` ([[ref:scope.assign.const]], [[ref:scope.assign.import]]): `check` reports `constant_assignment` for every assignment or update whose target resolves to a constant binding. `check_assign_eachItem` ([[ref:scope.assign.each-item]]): in runes mode, `check` reports `each_item_invalid_assignment` for every assignment or update of an each item.

**Lemmas for one step of an algorithm**, stated over the model's functions and the oracle's syntactic facts: `determineMode_option_true` and `determineMode_option_false`; `checkDeclaredName_exempt`, `_dollar`, `_prefix`, `_plain`, one per step of [[ref:sec-checkdeclaredname]]; `isStoreSubscription_runes_false`, `_not_rune`, `_undeclared`, and `resolve_instanceScopeEnv`; `validStatePlacement_iff` (the valid parents of [[ref:sec-isvalidstateruneplacement]], for a parent that the oracle reports), `validStatePlacement_constTag` (step 2.a: the same declarator is valid outside a `{@const}` tag and not inside one), `placementCode_constTag`, `runeDiags_call` (the placement rule of a rune applies to every direct call of it); `argsAllowed_state`, `argsAllowed_derived`, `argsAllowed_inspect` (the table of [[ref:sec-runes-early-errors]]); `assignCode_constant`, `assignCode_bind_constant`, `assignCode_snippetParam`, `assignCode_eachItem_runes`, `assignCode_eachItem_legacy`, with `isLetPropsId_eq_false` and `constantForm_ne`; `NestedIn.cons`, `NestedIn.here`, `attrFrags_env`, `nodeFrags_env`; and `mem_check_of_checkRunes`, `mem_check_of_checkAssignments`.

**Restatements of a definition.** `checkAssignments_iff`, `checkGlobalRefs_iff`, `checkArguments_iff` and `determineMode_runes_iff` unfold the definition of a check or of `determineMode`. They document what the definition says in the form of the requirement, but they are not independent evidence: their right-hand sides use the model's own functions and the oracle's answers.

**Trivial facts.** `Rejects` (some diagnostic of `check` is an error) and "`check` reports the code c" are decidable, because `check` is a total, terminating function, and `rejects_iff_errors : Rejects syn st o c ↔ errors (check syn st o c) ≠ []`.

Not proved: that `check` agrees with the prose of the clauses whose checks have no end-to-end theorem (most of chapters 09 to 17, the runes other than the cases above, props, imports and exports). These are transcriptions that cite their clauses, and the differential test samples them. Properties of the oracles themselves are not proved, since JavaScript is not modelled.

`lake env leanchecker --fresh SvelteStatic` replays in the kernel every declaration of the library and of all its imports, and succeeds; so does `lake env leanchecker` (without `--fresh`) on every submodule of `SvelteStatic`. With Lean 4.36.0, `leanchecker` without `--fresh` on the root modules `SvelteStatic` and `SvelteCore` usually stops with a segmentation fault (`EXC_BAD_ACCESS` in `lean_name_eq`, called from `Lean.findOLean` in `readIRPartsOfMod` while the imports are loaded, before any declaration is checked), and occasionally succeeds on the same files. It is a fault of the importer, not a rejection by the kernel.

## Simplifications {#sec-annex-d-static-simplifications}

- **JavaScript.** The facts about JavaScript come from the oracles. Where a rule needs the scope analysis inside a fragment (duplicate declarations inside a function, bindings of class expressions), the model only sees what `JsSyntax.declarations` reports with its depth; duplicate declarations inside function bodies and the names of class expressions are not checked (differential: 4 tests of `03-scoping`).
- **Shapes in the front end.** The converter reports the shapes of the operands of an expression or pattern to a depth of 3 (4 for the target and initializer of a top-level declarator), and the object of a member access, the callee of a call and the operand of a TypeScript wrapper at any depth. No decided rule reads an operand deeper than that.
- **Identifier names.** `isIdentifierName` ([[ref:store.sub.global]]) accepts every code point outside ASCII as an identifier code point, instead of the Unicode ID_Start and ID_Continue properties of ECMA-262.
- **Comments in scripts.** `svelte-ignore` comments inside JavaScript are not modelled; only template comments silence warnings (differential: `04-state/warn-non-reactive-update-ignored`).
- **`await` in `bind:` functions.** An `await` inside the getter or setter of a function binding (`bind:value=` with two functions) is not seen by the model, which takes the binding's functions as opaque (differential: 7 tests of `08-async` and `11-bindings`).
- **`svelte:element` with an interpolated `this`.** The front end reconstructs `this` from the expression of the reference parser and loses an attribute value with more than one expression (differential: `16-special-elements/element-this-two-expressions`).
- **Legacy slots.** The rules of [[ref:sec-annex-b-legacy]] for `slot` elements and `slot` attributes are not modelled, so the model may report another error for such a component (differential: `91-legacy/slot-early-bind`).
- **Module-visible snippets.** Snippets that are visible in the module scope are not declared there.
- **Positions.** Spans are those of the nodes the front end reports; positions are implementation-defined ([[ref:sec-diagnostic-codes]]), and the test compares codes only.

Where the reference compiler and the specification differ, the model follows the specification. For example, a `$state(...)` call that is the default value of a property of an each block's context pattern (`{#each xs as { a = $state(0) }}`) is a rune call whose parent is not a valid placement ([[ref:sec-runes-early-errors]], [[ref:sec-isvalidstateruneplacement]]), so `check` reports `state_invalid_placement`; the reference compiler does not check rune calls in context patterns and accepts it.
