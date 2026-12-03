---
id: sec-annex-d-static
title: Lean model of the static semantics
---

The library `SvelteStatic` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models the static semantics of components: the scopes and bindings of [[ref:sec-scoping]], mode determination ([[ref:sec-mode-determination]]), the placement and arguments of runes ([[ref:sec-runes-early-errors]], [[ref:sec-isvalidstateruneplacement]], [[ref:sec-props-rune-early-errors]]), the classification of `$` references ([[ref:sec-classifydollarreferences]]), the early errors and compile warnings of the template chapters and of the static rules of legacy mode ([[ref:sec-annex-b-legacy]]) that the model decides. Its main function, `check`, maps a component of the abstract syntax of `SvelteCore` to the list of its diagnostics, each a code of Annex C with the span of the node it is reported for. `early` composes `check` with the parser of `SvelteSyntax` ([[ref:sec-annex-d-syntax]]), so that the early phase is modelled from the source text. The library states and proves properties of the model, and an executable differential test compares `check` with the codes that the reference test suite expects. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-static-files}

| File | Content |
|---|---|
| `SvelteStatic/Syntax.lean` | the oracle `JsStatic`, its data form `StaticTable`, and `CheckOptions` |
| `SvelteStatic/Diagnostic.lean` | the decided codes (`Code`), their severities, and diagnostics |
| `SvelteStatic/Scope.lean` | bindings, frames, scope chains (`Env`), `resolve` (ResolveBinding) and the relation `Resolves` |
| `SvelteStatic/Analysis.lean` | the scope tree of a component, the implicit declarations of reactive statements, the snippets visible in the module scope, the fragments of JavaScript with their scope chains and places, the references and their bindings, the names of class expressions, GetRuneName, IsStoreSubscription, FreeRuneReference, DetermineComponentMode, identifier names and ScriptIgnoreComment |
| `SvelteStatic/Graph.lean` | cycles of a finite graph of names (step 3 of [[ref:sec-orderreactivestatements]]) and the proof that `hasCycle` decides them |
| `SvelteStatic/Checks.lean` | the checks, one function per group of clauses, and `check` |
| `SvelteStatic/FromSource.lean` | `early`: preprocessing, the grammar, the construction of the abstract syntax, and `check` ([[ref:sec-annex-d-static-from-source]]) |
| `SvelteStatic/Command.lean` | the subcommand `check` of `svelte-model` |
| `SvelteStatic/Theorems.lean`, `SvelteStatic/RuleTheorems.lean` | the theorems of [[ref:sec-annex-d-static-theorems]] |
| `SvelteStatic/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem |
| `tools/lean-check/convert.js` | the answers of the JavaScript oracles, and a component as `check` input from the reference parser ([[ref:sec-annex-d-static-differential]]) |
| `tools/lean-check/run.lean` | a fallback runner of `check` through `lake env lean --run` |
| `tools/lean-check-diff.js` | the differential test ([[ref:sec-annex-d-static-differential]]) |
| `tools/gen-lean-static-tests.js`, `tests/suite/90-formal-static` | the tests generated from the model ([[ref:sec-annex-d-static-tests]]) |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models (for a helper, the clause whose notion it computes, or [[ref:sec-annex-d-static-executable]] for the data forms). `SvelteStatic` adds nothing to `SvelteCore`. It imports `SvelteSyntax` only in `FromSource.lean`.

## JavaScript {#sec-annex-d-static-javascript}

JavaScript is not formalized ([[ref:sec-annex-d-core-javascript]]). `check` takes the syntax oracle `JsSyntax` of `SvelteCore` (shapes, declarations with their forms and function depths, references with their roles, top-level `await` expressions) and a second oracle, `JsStatic`, for the ECMAScript facts that the rules need and that `JsSyntax` does not give:

- `boundNames`: the BoundNames of a pattern, a parameter list or a lexical declaration, in source order (the names that a context pattern, a snippet parameter list, a `@const` pattern or a declaration tag declares, [[ref:sec-template-declarations]]); for an expression statement that assigns with `=` to an identifier or a destructuring pattern, the identifiers of the left-hand side (the candidates of the implicit declarations of a reactive statement, [[ref:sec-legacy-reactive-implicit]]);
- `site`: the syntactic context of a free reference (`RefSite`): the member accesses and calls that start at it (the keypath of [[ref:sec-getrunename]], with, for a call, which arguments are spread elements, whether the call is optional, and whether an argument contains `await`), the parent of the outermost expression so reached (a variable declarator with its kind, its binding target and whether it is at the top level of its fragment; a class field; an assignment; an expression statement; a default value in a pattern, with the initializer of the declarator whose object pattern contains it; an argument of a call, not of a `new` expression; and so on), for a reference `$s`, whether `s` resolves to a binding declared inside the same fragment ([[ref:sec-classifydollarreferences]] step e), and whether the reference is the target of an assignment with `=`, directly or through member expressions (the references that are not dependencies, [[ref:sec-legacy-reactive-dependencies]]);
- `dollarLabels`: the statements labelled `$` inside a fragment ([[ref:legacy.reactive.invalid-placement]]);
- `ignores`: the JavaScript comments that precede a node or an enclosing node of its fragment ([[ref:markup.ignore.script]]);
- `idStart`, `idContinue`: the Unicode properties ID_Start and ID_Continue of a code point outside ASCII ([[ref:sec-external-unicode]]);
- `classNames`: the names of the class expressions of a fragment that do not resolve to a binding declared inside the fragment ([[ref:scope.dollar.class-expression]]); whether a name starts with `$` is decided by the model;
- `declScope`: which scope of its fragment declares a binding, with the parameters of a function in a scope apart from its body ([[ref:scope.duplicate]]);
- `arrowBodyAwait`: whether the body of an arrow function contains an `await` expression outside nested functions ([[ref:bind.early.await]]);
- `forAwait`: whether a fragment contains a `for await` statement outside functions ([[ref:source.tla.for-await]]). It is separate from `JsSyntax.topLevelAwait`, which sees `AwaitExpression`s only, so that `for await` does not affect the mode ([[ref:mode.for-await]]);
- `assignTargets`: the identifiers anywhere in a fragment, including inside nested functions, that are targets of an assignment expression (the identifiers of its left-hand side, not those inside member expressions) or of an update expression (the identifier operand, or the root identifier of a member expression operand), whether they are free references of the fragment or resolve inside it. The head of a `for`-`in` or `for`-`of` statement is not an assignment expression. These are the assignments of [[ref:sec-legacy-reactive-dependencies]], which [[ref:sec-orderreactivestatements]] matches by name.

The answers are syntax and ECMA-262 scope analysis inside one fragment: which node is the parent, and its syntactic attributes (the operator of an assignment, whether a class field is static). What depends on the scopes of the component, on runes or on the `$` prefix is decided by the model from them: for example, whether the initializer of the declarator of a default value is a `$props()` call ([[ref:bindable.early.location]]) is GetRuneName of that initializer in the scope of the fragment; whether the name of a class expression is checked (it starts with `$`) and its code are decided by resolving it in the scope chain of its fragment; and an assignment target that is a free reference counts for a reactive statement only when it resolves to a binding of the component or is a store subscription.

Both oracles are parameters of the model, never axioms: every theorem holds for every oracle. Two conventions fix how a fragment answers them:

- **Statement fragments.** The script of a component is one fragment per top-level statement. The references of a fragment include the references to names that other top-level statements of the same script declare; `check` resolves them in the scope chain of the script, where these names are declared.
- **Patterns.** The shape of a binding pattern is the shape of the corresponding literal (the cover grammar of ECMA-262): an object pattern has the shape of an object literal, an array pattern of an array literal, a pattern with a default value of an assignment with `=`, and a rest element of a spread element. The rules of [[ref:sec-props-rune-early-errors]] read the pattern of a `$props()` declaration this way.

## Model {#sec-annex-d-static-model}

**Scopes.** A scope chain (`Env`) is a list of frames, innermost first; a frame is the kind of its scope and its bindings, in the order of [[ref:sec-scope-tree]] and [[ref:sec-template-declarations]]. `resolve env n` is ResolveBinding ([[ref:sec-resolvebinding]]): the first frame, from the inside, that declares `n` decides. The relation `Resolves env n b` states the same declaratively. The analysis builds the module scope, the instance scope (whose parent is the module scope, and which contains the implicit declarations of the reactive statements, [[ref:sec-legacy-reactive-implicit]]), the root template scope, and a scope for each fragment of the template, each `#each` body, each snippet, and each clause of an `#await` block, and gives every fragment of JavaScript its scope chain and its place (module script, instance script or template). The module script also sees the top-level snippets for which IsExportableSnippet holds ([[ref:sec-isexportablesnippet]], [[ref:snippet.export.module-visible]]).

**Mode.** `determineMode` is DetermineComponentMode ([[ref:sec-determinecomponentmode]]): the `runes` option of `<svelte:options>` or of the compile options, and otherwise runes mode exactly when the instance script or the template has a top-level `await` expression or a free reference is a rune reference ([[ref:sec-freerunereference]]). `isStoreSubscription` is IsStoreSubscription ([[ref:sec-isstoresubscription]]) and `isStoreCandidate` is IsStoreSubscriptionCandidate ([[ref:sec-isstoresubscriptioncandidate]]).

**Expressions of any depth.** TypeScript erasure (`eraseTs`), the keypath of GetRuneName (`calleePath`) and the root of a `bind:` member chain (`memberRoot`) follow the syntax oracle to any depth. They recurse on the length of the source text of the expression, which is longer than that of its operand for every answer an ECMAScript parser gives; an answer whose operand is not shorter ends the recursion.

**Checks.** `check` is the concatenation of the checks of the groups below (`Ctx.base`), each a list comprehension over the bindings, references, fragments or nodes of the component, and of `checkClassNames`, without the warnings that `svelte-ignore` comments suppress. It lists every early error that the component violates, not only one: the specification lets an implementation report any one of several applicable codes ([[ref:sec-diagnostic-codes]], and the NOTE of [[ref:sec-runes-early-errors]]). Where the specification orders the checks, the later errors are not listed when an earlier one applies: the steps of ClassifyDollarReferences for one name, each of which throws ([[ref:sec-classifydollarreferences]]); the spread check of a call of `$props`, `$props.id`, `$bindable`, `$host` or `$inspect.trace`, which precedes the other checks of the call ([[ref:props.early.spread-precedence]]); and the argument check of `$host`, which precedes its placement check ([[ref:host.early.arguments]]). The order of the checks of `<svelte:options>` ([[ref:options.element.check-order]]) is at the reference level, and `check` lists all of them.

| Group | Clauses |
|---|---|
| duplicate declarations (also in function bodies), reserved names, `$`-prefixed globals, `arguments` | [[ref:sec-scopes-early-errors]], [[ref:sec-checkdeclaredname]] |
| the names of class expressions | [[ref:scope.dollar.class-expression]] |
| store subscriptions and their conflicts with snippets | [[ref:sec-classifydollarreferences]] |
| imports and exports (with module-visible snippets), `$$props`, `$:` in runes mode | [[ref:sec-mode-early-errors]], [[ref:snippet.export.invalid]] |
| rune names, arguments and placement; `$props` patterns | [[ref:sec-runes-early-errors]], [[ref:sec-isvalidstateruneplacement]], [[ref:sec-props-rune-early-errors]] |
| assignments and bindings to constants, each items and snippet parameters | [[ref:sec-scopes-early-errors]] |
| `await`, `for await` and `experimental.async`, including `await` in function bindings | [[ref:sec-mode-early-errors]], [[ref:source.tla.for-await]], [[ref:bind.early.await]], [[ref:async.enable.illegal-directive]] |
| elements, attributes (and their duplicates), directives, blocks and special elements; the placement, number, content and attributes of `<svelte:options>` | the early errors and warnings of chapters 09 to 17, [[ref:attr.duplicate]], [[ref:source.static-attribute.duplicate]], [[ref:options.element.duplicate]], [[ref:options.element.placement]], [[ref:options.element.content]], [[ref:options.element.attribute-kind]], [[ref:options.element.unknown-attribute]], [[ref:options.element.tag]], the value rules of [[ref:sec-staticoptionvalue]] |
| legacy mode: `slot` elements and attributes, `svelte:fragment`, `let:`, `svelte:self`, `svelte:component`, reactive statements (placement, module dependencies, cycles), unused `export let`; `slot_snippet_conflict` in both modes | [[ref:sec-annex-b-legacy]] |
| script attributes and `<svelte:options>` warnings, `non_reactive_update` | Annex C |

Warnings honor `svelte-ignore` comments ([[ref:sec-svelte-ignore]], [[ref:sec-svelteignorecodes]]) in the template and in the scripts: the comments that precede a JavaScript node or an enclosing one ([[ref:markup.ignore.script]]), and the comment that ScriptIgnoreComment returns for a script ([[ref:sec-scriptignorecomment]]). Errors and the warnings of the parser are never suppressed ([[ref:markup.ignore.parse-warnings]]).

**Names of class expressions.** For each name of `JsStatic.classNames` that starts with `$`, `checkClassNames` evaluates the groups again for the component with one additional reference with that name at that position, in the scope chain of its fragment, and reports the errors at its span, or `dollar_prefix_invalid` when there are none ([[ref:scope.dollar.class-expression]]). The mode of that component is the one DetermineComponentMode gives with the additional reference (`modeWith`): without a `runes` option, a name such as `$state` that is a free rune reference ([[ref:sec-freerunereference]]) puts it in runes mode, so `const c = class $state {};` alone gets `rune_missing_parentheses`. The class name is not a reference of the component itself, so the mode that `check` reports for the component is not changed.

**Reactive statements.** The assignments of a reactive statement are the names of its `assignTargets` that resolve to a binding (of the component, or declared inside the statement); its dependencies are its free references that resolve to a binding of the component or are store subscriptions, except those that `RefSite.eqTarget` excludes. A reference inside a nested function to a binding declared inside the statement is not a dependency, since it does not resolve to a binding of the component. `reactiveEdges` is step 2 of [[ref:sec-orderreactivestatements]] over these, and `Graph.hasCycle` decides step 3.

## Coverage {#sec-annex-d-static-coverage}

The model decides 123 codes of Annex C ([[ref:sec-diagnostics-catalogue-compile-errors]], [[ref:sec-diagnostics-catalogue-compile-warnings]]), listed in `Code`: 106 compile errors and 17 compile warnings. For a decided code, `check` reports it exactly where the model's clauses require it. A code that is not decided is never reported; whether a component has such an error is not modelled. Not decided are:

- the syntax errors of the grammar chapters (they are the codes of `SvelteSyntax`, [[ref:sec-annex-d-syntax]]; `early` reports them, but `check` does not);
- the validation of compile options, of the `customElement` attribute of `<svelte:options>` ([[ref:sec-svelte-options-custom-element]]) and of the `experimental.customRenderer` option ([[ref:options.element.custom-renderer-disabled]]);
- the codes about CSS, accessibility (`a11y_*`), the placement of HTML elements (`node_invalid_placement`), the names and targets of `bind:` directives (`bind_invalid_name`, `bind_invalid_target`), TypeScript features, `state_referenced_locally`, `element_implicitly_closed`, the words of `svelte-ignore` comments that are not warning codes (`unknown_code`, `legacy_code`), and the codes of [[ref:sec-annex-b-legacy]] other than those in `Code`;
- every code that depends on more than one component file, and the rules for modules (`.svelte.js`).

`checkAll` decides most of these codes besides those of `check` ([[ref:sec-annex-d-static-codes]]).

## From the source text {#sec-annex-d-static-from-source}

`early input ts refs X XTs syn st o` is the early phase of a source text: the code points of [[Source]] after preprocessing ([[ref:sec-preprocesscomponentsource]]), the construction of the abstract syntax from the match of the grammar of the specification (`SvelteSyntax.Build.construct`, [[ref:sec-grammar-notation-abstract-syntax]]), and `check` of that abstract syntax; when the grammar does not match, the syntax error with its code (`SvelteSyntax.Errors.syntaxError`, [[ref:sec-grammar-notation-syntax-errors]]). `X` and `XTs` are the answers of the external nonterminals, and `syn` and `st` the answers of the JavaScript oracles; all of them are parameters. `early` is the composition of the commands `ast` and `check` of `svelte-model`, which the differential test runs one after the other.

## The executable {#sec-annex-d-static-executable}

`svelte-model check` ([[ref:sec-annex-d-core-executable]]) reads one object, or an array of objects, with the fields `component` (a `SvelteCore.Component`), `syntax` (a `SyntaxTable`), `static` (a `StaticTable`; a field that the input leaves out is empty) and `options` (`runes`, `customElement`, `experimentalAsync`), and writes, for each, the mode and the diagnostics (`code`, `severity`, `span`).

`tools/lean-check/convert.js` computes the oracle tables with its own ECMAScript scope analysis over the ESTree of each fragment that the reference parser (`parse` of `svelte/compiler`, modern AST) produces: declarations with their scopes, references with their roles and sites, bound names, labels, comments, the names of class expressions, `await` in arrow functions, `for await`, the targets of assignment and update expressions, the Unicode properties of the code points of the source, and the shapes of expressions and patterns. The tables are data: what the analysis computes is ECMA-262, not the analysis of the reference compiler. It also converts the tree of the reference parser to a `SvelteCore.Component`, which the differential test uses with `--front svelte`.

## Differential test {#sec-annex-d-static-differential}

`node tools/lean-check-diff.js` runs `check` on every test of `tests/suite` of kind `compile-error`, `compile-warning` or `compile` whose input is in the formalized subset: a single `main.svelte`, compile options among those `check` reads or that do not affect the static semantics, and a test that is not of the reference level (the model decides diagnostics up to the diagnostic level, [[ref:sec-conformance-levels]]). With `--strict` (as in CI), a disagreement fails the run. With the default front end (`--front lean`), the abstract syntax is the one that `svelte-model ast` constructs from the Lean parse of the source text, and a source text that the Lean grammar rejects is compared through its syntax error; the answers of the JavaScript oracles come from convert.js and are re-keyed to the fragments of the Lean abstract syntax. With `--front svelte`, the abstract syntax comes from convert.js, and only source texts that the reference parser accepts are in the subset (with `metaPlaceholderSource`, which writes `svelte:window`, `svelte:document`, `svelte:body`, `svelte:head` and `svelte:options` as `svelte-window` and so on, of the same length, for a source that the reference parser rejects with `svelte_meta_duplicate`, `svelte_meta_invalid_placement` or `svelte_meta_invalid_content` before there is an AST).

The comparison of codes does not depend on the order of the diagnostics, because the specification does not order early errors:

- `compile-error` with a decided code: `check` must report that code among its errors;
- `compile-error` with a code that is not decided: `check` must report no error;
- `compile-warning` and `compile`: the decided warnings of `check` must be the expected decided warnings, as a multiset;
- `compile` without expected warnings: `check` must report no error.

For an agreeing `compile-error` test, the other decided errors that `check` reports are listed (`--verbose`) as additional errors, since the reference reports only one error and cannot confirm them. The run also prints the score of a model that reports nothing, which agrees with every test that expects no decided code.

When this clause was last updated, with the Lean front end, 2,708 tests were in the subset and all agreed (11 tests of the reference level were left out). The figures that follow are from an earlier run, with 2,704 tests in the subset. 270 of them are generated tests of [[ref:sec-annex-d-static-tests]] (the other generated tests have a second component file), which agree by construction; the figures below are for the other 2,434 tests (counted with `--filter 90-formal-static` and subtracted). All 2,434 agreed: 905 with a decided error code, 324 with an error code that is not decided, 491 `compile-warning` tests, 679 `compile` tests with warnings and 35 without. A model that reports nothing would agree with 1,448 of them. For 180 of the 2,434 tests, the reference parser rejects the source text, so they run with empty oracle tables (no JavaScript facts); for some of them `check` reports additional errors about expressions it cannot see (for example `bind_invalid_expression` for a binding whose shape is unknown). 31 agreeing tests have additional errors. With `--front svelte`, 2,498 tests were in the subset (245 generated, 2,253 others) and all agreed. The run takes about two minutes with the fallback runners (`--interpret`).

## Theorems {#sec-annex-d-static-theorems}

Every theorem (87) is checked by the kernel and listed in `SvelteStatic/Axioms.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. They hold for every oracle. They are of five kinds.

**Properties stated in the terms of the specification**, independent of how `check` is written:

- **Scope resolution** ([[ref:sec-resolvebinding]]). `resolve_iff : resolve env n = some b ↔ Resolves env n b`, where `Resolves` is ResolveBinding as a relation, step by step; uniqueness, `Resolves.unique`; totality, `resolve_total`; innermost wins, `resolve_innermost : resolve env n = some b ↔ ∃ pre fr post, env = pre ++ fr :: post ∧ (∀ f ∈ pre, f.lookup n = none) ∧ fr.lookup n = some b`; `resolve_name`, `resolve_eq_none_iff`, `resolve_append_of_none`; and a `Decidable` instance for `∃ b, Resolves env n b`. These are about resolution in any scope chain.
- **The scope tree** ([[ref:sec-scope-tree]]). These connect the scope chains that the analysis builds to the scope tree. `visitNodes_nested` (by induction over all the visit functions): the scope of every fragment nested in a fragment is a proper descendant of that fragment's scope. `fragVisits_env`: the chain of every fragment of the template ends with the template, instance and module scopes. `fragOccs_env`: every JavaScript fragment is evaluated in the module scope (a statement of the module script), in the instance scope (a statement of the instance script), or in a proper descendant of the instance scope (a fragment of the template). `template_resolve`: a reference in the template that no enclosing template scope declares resolves as in the instance scope ([[ref:scope.shadowing]], [[ref:scope.instance-shadows-module]]).
- **Store subscriptions and the mode** ([[ref:sec-isstoresubscription]], [[ref:sec-isstoresubscriptioncandidate]]). `isStoreSubscription_eq_candidate`: when the runes option is not false, IsStoreSubscription and IsStoreSubscriptionCandidate classify every rune name alike. `legacy_dollar_isStoreSub`: in legacy mode (whether the runes option is false or absent), every dollar reference is a store subscription.
- **Cycles of a graph** ([[ref:sec-orderreactivestatements]] step 3). `Graph.hasCycle_iff : hasCycle E = true ↔ ∃ a, Relation.TransGen (Edge E) a a`, with `Graph.mem_closure : (a, b) ∈ closure E ↔ Relation.TransGen (Edge E) a b`: the saturation that `hasCycle` computes is the transitive closure of the edges. These hold for every list of edges.
- **The early phase from the source text** ([[ref:sec-annex-d-static-from-source]]). For every answer `X` of the external nonterminals that respects [[ref:sec-external-nonterminals-conventions]]: `early_syntaxError_iff : (∃ e, early input ts refs X XTs syn st o = .syntaxError e) ↔ ¬ ∃ Γ, Match grammar (sourceOf input) X (.ref goal) 0 [] (some ((sourceOf input).size, Γ))`; `early_checked`: if `early … = .checked c ds`, then `ds = check syn st o c`, `c` is the construction, and the grammar matches the whole source text; `early_rejects_iff`: for a source text that the grammar matches, the construction succeeds and `early` is `check` of it. The content of these theorems is `Build.construct_iff`, `Build.construct_sound` and `Build.construct_total` of `SvelteSyntax`: a syntax error exactly when the grammar does not match. The part of `early_rejects_iff` about rejection holds by the definition of `Early.rejects` (`Iff.rfl`). They do not prove that the construction yields the abstract syntax of the specification (beyond what `SvelteSyntax` proves about it) or that `check` follows the prose; `ts` ([TS]) is a parameter ([[ref:sec-annex-d-static-simplifications]]).

**End-to-end statements about `check`**, each for every oracle, whose hypotheses are facts about the component and the oracles' answers:

- `check_constTag_state` ([[ref:state.placement.const-tag]]): in runes mode, `check` reports `state_invalid_placement` for a `$state(...)` or `$derived(...)` call that is the initializer of a `{@const}` tag.
- `check_assign_constant` ([[ref:scope.assign.const]], [[ref:scope.assign.import]]): `check` reports `constant_assignment` for every assignment or update whose target resolves to a constant binding.
- `check_assign_eachItem` ([[ref:scope.assign.each-item]]): in runes mode, `check` reports `each_item_invalid_assignment` for every assignment or update of an each item.
- `check_function_duplicate` ([[ref:scope.duplicate]]): two bindings of one scope in a function body with the same name, neither a `var`, give `declaration_duplicate` for the later one (relative to the oracle's `declarations` and `declScope`).
- `check_attribute_duplicate` ([[ref:attr.duplicate]], [[ref:bind.early.duplicate]], [[ref:style.duplicate]], [[ref:component.attr.duplicate]]): two compared items of a start tag with the same name give `attribute_duplicate` for the later one.
- `check_reactive_cycle` ([[ref:legacy.reactive.cycle]]): in legacy mode, if the graph `reactiveEdges` has a cycle (`∃ a, TransGen (Edge reactiveEdges) a a`), `check` reports `reactive_declaration_cycle`; `checkLegacy_cycle_iff` is the converse for the group of legacy rules. `mem_reactiveEdges` states that the edges are exactly those of step 2 of [[ref:sec-orderreactivestatements]] over `Ctx.assignments` and `Ctx.dependencies`; these two are the model's reading of [[ref:sec-legacy-reactive-dependencies]] over the oracle's `assignTargets`, references and `RefSite.eqTarget` (see **Reactive statements** in [[ref:sec-annex-d-static-model]]), so the cycle theorems are correct with respect to the specification only as far as that reading and the oracle are.

**Statements by construction.** These are stated over the model's own functions, or have hypotheses that are the body of a check; they document what the definitions say, but are not independent evidence:

- `check_classRef` ([[ref:scope.dollar.class-expression]]): for every fragment and every name of `JsStatic.classNames` of it that starts with `$`, `check` reports an error at the name. That some error is reported holds by construction (`classNameDiags` falls back to `dollar_prefix_invalid`); which code it is, is not stated. With `checkClassNames_classRef` and `mem_classNameDiags`.
- `check_forAwait` ([[ref:source.tla.for-await]]): its hypotheses are an item of the instance script (`instItems` of the model) and the oracle's `forAwait`.
- `check_bind_arrow_await` ([[ref:bind.early.await]], [[ref:async.enable.illegal-directive]]): its hypotheses are a binding of the model's list, the shape of its expression and the oracle's `arrowBodyAwait`, which together are the condition of `checkAwait`.
- `errors_check : errors (check syn st o c) = errors ((mkCtx syn st o c).base ++ (mkCtx syn st o c).checkClassNames)`, with `suppressed_error`: comments never remove an error ([[ref:markup.ignore.script]]). This holds because `suppressed` tests the severity first.
- `mem_laterDups : d ∈ laterDups R seen l ↔ ∃ l₁ l₂, l = l₁ ++ d :: l₂ ∧ ∃ a ∈ seen ++ l₁, R a d = true`: the helper of the duplicate checks reports exactly the items that an earlier related item precedes.
- `checkAssignments_iff`, `checkGlobalRefs_iff`, `checkArguments_iff` and `determineMode_runes_iff` unfold the definition of a check or of `determineMode`; their right-hand sides use the model's own functions and the oracle's answers.

**Lemmas for one step of an algorithm**, stated over the model's functions and the oracle's syntactic facts: `determineMode_option_true` and `determineMode_option_false`; `checkDeclaredName_exempt`, `_dollar`, `_prefix`, `_plain`, one per step of [[ref:sec-checkdeclaredname]]; `isStoreSubscription_runes_false`, `_not_rune`, `_undeclared`, and `resolve_instanceScopeEnv`; `validStatePlacement_iff` (the valid parents of [[ref:sec-isvalidstateruneplacement]], for a parent that the oracle reports), `validStatePlacement_constTag` (step 2.a: the same declarator is valid outside a `{@const}` tag and not inside one), `placementCode_constTag`, `runeDiags_call` (the placement rule of a rune applies to every direct call of it); `argsAllowed_state`, `argsAllowed_derived`, `argsAllowed_inspect` (the table of [[ref:sec-runes-early-errors]]); `assignCode_constant`, `assignCode_bind_constant`, `assignCode_snippetParam`, `assignCode_eachItem_runes`, `assignCode_eachItem_legacy`, with `isLetPropsId_eq_false` and `constantForm_ne`; `NestedIn.cons`, `NestedIn.here`, `attrFrags_env`, `nodeFrags_env`; `isIdentifierName_ascii` (on ASCII names the Unicode answers of the oracle are irrelevant); `reactiveStatements_of_edge`; the lemmas of `Graph.lean` (`saturate_sound`, `saturate_closed`, `length_le_of_nodup` and the others); and `mem_check_of_checkRunes`, `mem_check_of_checkAssignments`, `mem_check_of_base`, `mem_check_of_checkClassNames`.

**Trivial facts.** `Rejects` (some diagnostic of `check` is an error) and "`check` reports the code c" are decidable, because `check` is a total, terminating function, and `rejects_iff_errors : Rejects syn st o c ↔ errors (check syn st o c) ≠ []`.

Not proved: that `check` agrees with the prose of the clauses whose checks have no end-to-end theorem (most of chapters 09 to 17, the runes other than the cases above, props, imports and exports, the legacy rules other than cycles, the values of `<svelte:options>`, snippet exportability, the codes of the names of class expressions). These are transcriptions that cite their clauses, and the differential test and the generated tests sample them. That the mode does not depend on `for await` ([[ref:mode.for-await]]) holds because `determineMode` does not read `JsStatic.forAwait`; it is not stated as a theorem. Properties of the oracles themselves are not proved, since JavaScript is not modelled.

`lake env leanchecker --fresh SvelteStatic` replays in the kernel every declaration of the library and of all its imports, and succeeds; so does `lake env leanchecker` (without `--fresh`) on every submodule of `SvelteStatic`. With Lean 4.36.0, `leanchecker` without `--fresh` on the root modules `SvelteStatic` and `SvelteCore` usually stops with a segmentation fault (`EXC_BAD_ACCESS` in `lean_name_eq`, called from `Lean.findOLean` in `readIRPartsOfMod` while the imports are loaded, before any declaration is checked), and occasionally succeeds on the same files. It is a fault of the importer, not a rejection by the kernel.

## Generated tests {#sec-annex-d-static-tests}

`node tools/gen-lean-static-tests.js --clean` writes the tests of `tests/suite/90-formal-static` from the model. Each family enumerates small components that combine the parts of a rule: the declaration forms of two bindings in a function body (`fn-duplicate`); the name, place and surrounding declarations of a class expression (`class-name`); two start tag items of a regular element, a component or `svelte:element`, and the attributes of the top-level `script` and `style` elements (`attr-duplicate`); the attributes of `<svelte:options>` (`options`); the getters and setters of a function binding, with and without `experimental.async` (`bind-await`); the place of a `for await` statement, the `runes` option and `experimental.async` (`for-await`); the `this` attribute of `svelte:element` (`element-this`); the place and words of `svelte-ignore` comments of the scripts (`script-ignore`); the body of an exported snippet (`snippet-export`); and the rules of [[ref:sec-annex-b-legacy]] (`legacy`). The `legacy` family also has the reactive statements of [[ref:sec-legacy-reactive-dependencies]]: assignments to local bindings of nested functions, `for`-`in` and `for`-`of` heads, compound assignments and member targets. `check` decides each component; a component with errors of exactly one code becomes a `compile-error` test with that code, one with only warnings of its family a `compile-warning` test, and one with no diagnostic a `compile` test; the others are not written. A `compile` test of a family whose warnings the model decides (`element-this`, `script-ignore` and the script part of `legacy`) also states that there are no warnings (`warnings: []`), so that, for example, a `svelte-ignore` comment that fails to suppress `non_reactive_update` fails the test. A source text that the reference parser rejects is parsed by `svelte-model ast`; for a duplicate attribute, the JavaScript facts come from a twin source text of the same length in which the second name is changed. Each test cites the requirements that decide its own outcome: for the names of class expressions, by the position of the error (the class name, [[ref:scope.dollar.class-expression]], or a local declaration of the same name in runes mode, [[ref:scope.dollar.runes-declarations]]); for duplicate attributes, by the kinds of the two items and of the element; for `<svelte:options>`, by the attribute; for the other families, by the error code or by the rule that the component exercises.

When this clause was last updated, 353 cases gave 330 tests (161 `compile-error`, 147 `compile`, 22 `compile-warning`; 22 cases had warnings outside their family and one had errors of two codes). Against the reference implementation, 307 pass. The 23 that fail are the reference defects described in [[ref:sec-annex-f-class-expression]] (15 tests: the name of a class expression that would be a store subscription, `$C`, `$foo` with `foo` declared, or `$state` with `state` declared, is accepted) and [[ref:sec-annex-f-for-await]] (8 tests: a `for await` statement at the top level of the instance script is accepted without `experimental.async`, and in legacy mode with it).

## Simplifications {#sec-annex-d-static-simplifications}

- **JavaScript.** The facts about JavaScript come from the oracles, which the front end computes with an ECMAScript scope analysis of its own. Inside one fragment, the scopes are those of the oracle (`declScope`, `classNames`, and whether an assignment target of `assignTargets` resolves inside the fragment); the model does not check that they are ECMA-262's. The theorems about reactive statements are relative to these answers.
- **JavaScript facts for rejected source texts.** In the differential test, a source text that the reference parser rejects has no JavaScript facts, because the front end computes them from the reference parser's tree; `check` then sees every expression as opaque. `early` itself has no such restriction: the facts are parameters.
- **Shapes in the front end.** The converter reports the shapes of the operands of an expression or pattern to a depth of 3 (4 for the target and initializer of a top-level declarator), and the object of a member access, the callee of a call and the operand of a TypeScript wrapper at any depth. No decided rule reads an operand deeper than that.
- **[TS].** The parse parameter [TS] is a parameter of `early` (`ts`), not computed from the source text: IsTypeScriptSource ([[ref:sec-istypescriptsource]]) is a regular expression search over [[Text]], and the model has no regular expressions. The front end computes it in JavaScript (`tools/lean-syntax/front.js`).
- **Names of class expressions in the hypothetical component.** For the code of the name of a class expression, [[ref:scope.dollar.class-expression]] takes the component with one additional reference with that name at that position, including for the determination of its mode (step 7 of [[ref:sec-determinecomponentmode]]). The model evaluates the groups again for that component, whose mode DetermineComponentMode decides with the additional reference, so `class $state {}` alone gives `rune_missing_parentheses`, as in the reference implementation.
- **Modules.** The rules for `.svelte.js` modules (for example the module part of [[ref:scope.dollar.class-expression]]) are not modelled.
- **`svelte-ignore` words.** The warnings `unknown_code` and `legacy_code` for the words of a comment are not decided.
- **Positions.** Spans are those of the nodes the front end reports; positions are implementation-defined ([[ref:sec-diagnostic-codes]]), and the test compares codes only.

Where the reference compiler and the specification differ, or the specification is silent, the model follows the text of the specification. Two cases that the model found have since been specified:

- `snippet_invalid_export` for a snippet that references `$$props` or `$$restProps` in legacy mode (`<script module>export { s };</script>{#snippet s()}{$$props.a}{/snippet}`): [[ref:legacy.props.dollar-props-scope]] makes both bindings of the instance scope, as the reference implementation does, so the snippet is not exportable. The model follows this: `isExportableSnippet` treats an unresolved `$$props` or `$$restProps` as a binding of the instance scope. It does so in both modes, since the mode depends on the references and so on this function; in runes mode the component is rejected with `legacy_props_invalid` anyway.
- A JavaScript `svelte-ignore` comment that follows a node on the same line, with only `,`, `)`, spaces or tabs in between (`let x = 1; /* svelte-ignore non_reactive_update */ let count = 0;`), is a trailing comment of that node and does not apply to the next node ([[ref:markup.ignore.script-trailing]], a requirement of the reference level). The model applies [[ref:markup.ignore.script]] to every comment that precedes a node and suppresses the warning; it is correct below the reference level.

For another example, a `$state(...)` call that is the default value of a property of an each block's context pattern (`{#each xs as { a = $state(0) }}`) is a rune call whose parent is not a valid placement ([[ref:sec-runes-early-errors]], [[ref:sec-isvalidstateruneplacement]]), so `check` reports `state_invalid_placement`; the reference compiler does not check rune calls in context patterns and accepts it.

## Accessibility diagnostics {#sec-annex-d-static-a11y}

`SvelteStatic` also models the accessibility diagnostics of [[ref:sec-a11y-diagnostics]]: the 42 codes `a11y_*` of the clause, all of them warnings. The model is separate from `check`, which still does not decide these codes ([[ref:sec-annex-d-static-coverage]]): its function `a11yCheck` maps a component to the list of its accessibility warnings, and its subcommand is `svelte-model a11y`.

### Files {#sec-annex-d-static-a11y-files}

| File | Content |
|---|---|
| `SvelteStatic/A11yTables.lean` | the tables of [[ref:sec-a11y-tables]] as data: ARIA attributes with their value types and tokens, abstract, interactive and non-interactive roles, required and supported properties, implicit roles, element interactivity, semantic role elements, event handler classes, the other element sets and the autofill tokens |
| `SvelteStatic/A11y.lean` | the codes (`A11yCode`), the oracle `JsText`, the attribute model, the abstract operations of [[ref:sec-a11y-operations]], one rule per requirement (`Rule`) with its condition, the checked elements and their `svelte-ignore` data, and `a11yCheck` |
| `SvelteStatic/A11yCommand.lean` | the subcommand `a11y` of `svelte-model` |
| `SvelteStatic/A11yTheorems.lean` | the theorems of [[ref:sec-annex-d-static-a11y-theorems]] |
| `SvelteStatic/AxiomsA11y.lean` | the axiom audit: a `#guard_msgs` for each of the 85 theorems |
| `tools/lean-check/a11y.js` | the input of `a11y` (the renderer option, the answers of `JsText`, the codes that `warningFilter` rejects) and the comparison of [[ref:sec-annex-d-static-a11y-differential]] |
| `tools/gen-lean-a11y-tests.js`, `tests/suite/90-formal-static-a11y` | the tests generated from the model ([[ref:sec-annex-d-static-a11y-tests]]) |

Every definition cites the clause ids or requirement ids of [[ref:sec-a11y-diagnostics]] it models; each table cites its table clause, and each rule its requirement (`Rule.req`, for example `a11y.required-props` for `a11y_role_has_required_aria_props`).

### Model {#sec-annex-d-static-a11y-model}

**Oracle.** Every ECMAScript operation that the clause uses is the oracle `JsText` (a parameter of every theorem, never an axiom): `String.prototype.toLowerCase`, ToNumber, `String.prototype.trim`, `String.prototype.split` with `/\s+/`, and the tests of the regular expressions `/^\W*javascript:/i` ([[ref:a11y.invalid-attribute]]) and `/\b(image|picture|photo)\b/i` ([[ref:a11y.img-redundant-alt]]). ToNumber is answered only up to its class (`NumClass`: NaN, or a number with whether it is integral and its sign), which is all the rules compare. The data form `TextTable` lists the answers that differ from a default (ASCII lower-casing, NaN, the string itself for `trim` and `split`, no match); the front end computes them with the JavaScript engine for every attribute name, attribute value text and text node, and their trimmed and lowercased forms. Only RoleTokens ([[ref:sec-a11y-roletokens]]), whose lowercasing and separators the clause lists code point by code point, is computed in Lean.

**Attribute model** ([[ref:sec-a11y-attribute-model]], [[ref:sec-a11y-staticvalue]]). `Elem e anc` is a checked element with its ancestors: its plain attributes (the attributes that are not event attributes), its event handlers (event attributes and `on:` directives), whether it has a spread, and StaticValue and StaticTextValue of an attribute name (`sv`, `stv`) with the values null, true or a string. Attribute names are compared exactly (`<img ALT>` lacks `alt`).

**Rules.** Each requirement of [[ref:sec-a11y-per-attribute]] and [[ref:sec-a11y-element-checks]] is one constructor of `Rule` (46 rules) with a decidable condition: 19 rules per plain attribute (`attrHolds`), 8 per token of the value of an attribute (`tokenHolds`, for example `a11y_unknown_role` for each token of `role`), and 19 per element (`elementHolds`). `elementWarnings orc E` lists the rules whose condition holds with their site (an attribute, a token of an attribute, or the element). The operations EffectiveRole, IsHiddenFromScreenReader, HasDisabledAttribute, ClosestAncestor, HasContent, HasLabelableDescendant and IsValidAutocomplete ([[ref:sec-a11y-operations]]) are functions by structural recursion over the abstract syntax.

**Component.** `checkedElements` traverses the fragments of a component as the analysis of `check` does and lists every regular element (except legacy `slot` elements and the `title` element of `svelte:head`) and every `svelte:element` ([[ref:a11y.scope.elements]], [[ref:a11y.scope.svelte-element]], [[ref:a11y.scope.not-components]]), each with the data of the `svelte-ignore` comments that apply to it or to an enclosing node ([[ref:sec-svelte-ignore-scope]], [[ref:a11y.ignore]]). `a11yWarnings runes orc ren c` is the warnings of all checked elements, without those whose code the comments ignore in the mode, and is empty when ComponentRendererModule returns a module ([[ref:a11y.scope.custom-renderer]]). `a11yCheck` takes the mode from DetermineComponentMode and the renderer from the `experimental.customRenderer` option and `<svelte:options customRenderer>`. `a11yReported keep` applies the `warningFilter` option ([[ref:a11y.warning-filter]]).

### Theorems {#sec-annex-d-static-a11y-theorems}

Every theorem (85) is checked by the kernel and listed in `SvelteStatic/AxiomsA11y.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. They hold for every oracle.

- **Tables** ([[ref:sec-a11y-tables]]), by `decide +kernel`: 51 ARIA attributes without duplicates (`ariaAttributes_length`, `ariaAttributeNames_nodup`); 12 abstract, 38 interactive and 88 non-interactive roles, without duplicates (`ariaRoles_sizes`, `ariaRoles_nodup`); every role, property or implicit role named in a table is in the tables of attributes and roles (`supportedRows_aria`, `requiredProperties_supported`, `implicitRoles_aria`, `semanticRoleRows_aria`, `globalAriaProperties_aria`); the rows of supported properties partition the roles (`supportedRows_partition`); interactive and non-interactive elements are disjoint (`interactiveElements_disjoint`); the handler classes are nested (`handlers_sub`); the presentation roles are non-interactive (`presentationRoles_nonInteractive`); the sets of autofill tokens are disjoint (`autofillTokens_disjoint`); every role of the exceptions of [[ref:a11y.noninteractive-to-interactive]] is interactive, except `presentation` for `fieldset` (`interactiveRoleExceptions_roles`), so that entry never applies; `rules_partition`: the three lists of rules have no duplicates and together list all 46 rules.
- **Codes** ([[ref:a11y.warning-only]], [[ref:a11y.aria-type.id-reserved]]): `a11yCode_warning`; `rule_code_ne_typeId` with `a11yWarnings_not_typeId`: `a11y_incorrect_aria_attribute_type_id` is never reported; `rule_code_surjective`: every other code has a rule.
- **RoleTokens** ([[ref:sec-a11y-roletokens]], [[ref:a11y.role.tokens]]). `SplitAt p cs ts` states step 2 as a relation: `ts` are the pieces of `cs` between maximal runs of code points for which `p` holds. The split exists and is unique (`splitAt_splitRunsGo`, `splitAt_eq`, `splitAt_unique`), and RoleTokens is characterized by the two steps:

  ```
  theorem roleTokens_spec (v : String) (ts : List String) :
      roleTokens v = ts ↔ SplitAt isRoleSpace (v.toList.map asciiLowerChar) (ts.map String.toList)
  ```

  with `splitRuns_iff`, and the corollary `roleTokens_chars` (the list is not empty; no token contains a separator or an ASCII upper-case letter).
- **EffectiveRole** ([[ref:sec-a11y-effectiverole]]): `effectiveRole_spec`: `effectiveRole E = some t` exactly when `t` is the first token of RoleTokens that is a non-abstract ARIA role, or the whole value when there is none; with `has_iff`, `attr_name`, `has_congr` ([[ref:a11y.attr.exact-name]]) and `interactivity_names` ([[ref:sec-a11y-interactivity]]: by names only).
- **Rules**: `attrHolds_dynamic` and `elementHolds_dynamic` ([[ref:a11y.attr.dynamic]]): the value checks, `a11y_positive_tabindex`, `a11y_autocomplete_valid`, `a11y_invalid_attribute` for `href` and `a11y_img_redundant_alt` do not hold for a dynamic value; `attrHolds_lower` and `tokensOf_lower` ([[ref:a11y.attr.lowercase-name]]): the per-attribute rules see the name of an attribute only lowercased, except those of [[ref:sec-a11y-role-property-checks]], which use the exact name; `isValidAutocomplete_trivial` restates steps 1 and 2 of [[ref:sec-a11y-isvalidautocomplete]].
- **Bookkeeping of an element.** `Emits orc E r s` restates `elementWarnings` rule by rule with the same conditions (`attrHolds`, `tokenHolds`, `elementHolds`). `mem_elementWarnings`, `nodup_elementWarnings`, `reports_elementWarnings`, `reports_unique` and `elementRule_once` hold by construction: the list has no duplicates and each element rule is emitted at most once per element. They say nothing about whether the conditions are those of the clause.
- **`svelte-ignore` data** ([[ref:sec-svelte-ignore-scope]], [[ref:markup.ignore.text-between]], [[ref:markup.ignore.not-siblings]], [[ref:a11y.ignore]]). `applyingIgnores pre` is the data of the `svelte-ignore` comments of the longest suffix of `pre` made of comments and text nodes, which is the definition of the comments that apply to the node after `pre`. The data that `checkedElements` attaches to each element is characterized by:

  ```
  theorem occNodes_split (anc : List Anc) (ign : List String) (pre : List Node) (n : Node)
      (post : List Node) (hn : commentOrText n = false) :
      occNodes anc ign [] (pre ++ n :: post) =
        occNodes anc ign [] pre ++ occNode anc (ign ++ applyingIgnores pre) n ++ occNodes anc ign [] post
  theorem occNodes_inherit (anc : List Anc) (ign pend : List String) (ns : List Node) :
      ∀ pre, occNodes anc (pre ++ ign) pend ns = (occNodes anc ign pend ns).map (addIgn pre)
  ```

  with `occNodes_cot` (comments and text nodes contribute nothing) and `occElement_children` (the elements under an element carry its data first, at any depth).
- **Component**:

  ```
  theorem mem_a11yWarnings (runes : Bool) (orc : JsText) (ren : RendererModule) (c : Component)
      (d : A11yDiag) :
      d ∈ a11yWarnings runes orc ren c ↔ (∀ s, ren ≠ .module s) ∧
        ∃ o ∈ checkedElements c, ∃ r s, Emits orc o.elem r s ∧ ignored runes o.ignores r.code = false ∧
          d = ⟨r.code, o.elem.e.span⟩
  theorem a11yCheck_options (syn : JsSyntax) (st : JsStatic) (o o' : CheckOptions) (orc : JsText)
      (opt : RendererOption) (c : Component) (h : ∀ x ∈ checkedElements c, x.ignores = []) :
      a11yCheck syn st o orc opt c = a11yCheck syn st o' orc opt c
  ```

  `a11yCheck_options` is [[ref:a11y.mode-independent]] for components without `svelte-ignore` comments on checked elements (the other compile options are not inputs of `a11yCheck`); `a11yWarnings_mode` is its lemma (two modes whose comments ignore the same codes give the same warnings). `checkedElements_form` and `a11yWarnings_scope`: every warning is at a regular element or a `svelte:element`. [[ref:a11y.scope.custom-renderer]]: `a11yCheck_renderer_module` (a String option, including the empty String, and no `customRenderer` attribute give no warning), `a11yWarnings_module`, `rendererModule_unset` and `rendererModule_true`. `a11yWarnings_ignored` ([[ref:a11y.ignore]]) is a corollary of `mem_a11yWarnings`. `mem_a11yReported` ([[ref:a11y.warning-filter]]). `a11yCheck_eq`, `a11yWarnings_module`, `rendererModule_unset`, `rendererModule_true`, `isValidAutocomplete_trivial` and `ignored_nil` restate definitions.
- **Examples** decided by the kernel: `<button role="button button">` gives `a11y_no_redundant_roles` twice (`example_redundant_twice`); fallback roles (`example_effective`); `role="linK"` (KELVIN SIGN) is an unknown role, since RoleTokens lowercases ASCII only (`example_kelvin`); an element named `constructor` has no warnings (`example_prototype_names`); `<img ALT>` lacks `alt` (`example_exact_name`); a `svelte-ignore a11y_figcaption_index` comment before a `figure` suppresses the warning and one directly before its `figcaption` does not, in both modes (`example_ignore_figure`).

Not proved: that the Boolean condition of each rule is the prose of its requirement (they are transcriptions, sampled by the differential test and the generated tests), and that `checkedElements` lists every regular element and `svelte:element` of the component (only that what it lists has that form, and which `svelte-ignore` data each one carries).

`lake env leanchecker --fresh Main` replays these declarations with the rest of the project and succeeds.

### Differential test {#sec-annex-d-static-a11y-differential}

`node tools/lean-check-diff.js` runs `a11y` after `check` (when the executable provides it) and compares, for every `compile-warning` test and every `compile` test with a warning list, the multiset of the expected `a11y_*` codes with the model's. Besides the tests of the subset of `check`, it compares tests outside it whose accessibility warnings are still those of `main.svelte` alone: compile tests with other component files, tests with `experimental.customRenderer` or `warningFilter`, tests of the reference level, and runtime and server tests with one component file. When this clause was last updated, 2,748 tests were compared (324 outside the subset of `check`, and including the generated tests of [[ref:sec-annex-d-static-a11y-tests]]) and all agreed: 650 that expect an accessibility warning, with 41 codes (all but the reserved `a11y_incorrect_aria_attribute_type_id`), and 2,098 that expect none. A disagreement changes the exit status only with `--strict`.

### Generated tests {#sec-annex-d-static-a11y-tests}

`node tools/gen-lean-a11y-tests.js --clean` writes the tests of `tests/suite/90-formal-static-a11y` from the model, and `node tools/check-lean-tests.js --only static-a11y` checks that they are up to date. Each family enumerates small components for a group of rules: ARIA attributes and value types, roles and fallback roles, element and input rules, autocomplete, handlers, content, ancestors, labels, media, figures, `href`, `alt`, `tabindex`, `svelte-ignore` comments, and combinations. Three families vary the compile options: the custom renderer option and attribute ([[ref:a11y.scope.custom-renderer]]; never the empty String, whose treatment is not settled), `warningFilter` functions ([[ref:a11y.warning-filter]]), and options that must not change the warnings ([[ref:a11y.mode-independent]]). The expected warnings are those of `a11y`, and the test's `spec` lists the requirements of its family and those of the rules that produced the warnings. When this clause was last updated, there were 442 tests (413 `compile-warning`, 29 `compile`), and all 442 pass against the reference implementation at the reference level.

### Simplifications {#sec-annex-d-static-a11y-simplifications}

- **Oracle.** The ECMAScript operations come from `JsText` ([[ref:sec-annex-d-static-a11y-model]]); the model knows only the class of a number. Which strings are `svelte-ignore` comments (`isIgnoreComment`) and the codes of a comment (`Ctx.ignoreCodes`) are those of `check` ([[ref:sec-annex-d-static-simplifications]]).
- **`warningFilter`** is modelled as the set of codes it rejects; the front end asks the function with an object that has only the code. A filter that depends on the message or the position is not modelled, since those are implementation-defined.
- **Input of the differential test.** For the tests outside the subset of `check`, the JavaScript facts are those of convert.js without re-keying them to the Lean front end's spans; the rules use only the attribute values, the names of event attributes and `on:` directives, and the `svelte-ignore` data. Only `main.svelte` is checked, and only codes are compared, not positions or messages.
- **Transcriptions.** See the end of [[ref:sec-annex-d-static-a11y-theorems]]: the conditions of the rules are not proved equal to the prose, and the completeness of `checkedElements` is not proved.
- **Reference defects.** The model follows the clause where the reference implementation fails: an element named after a property of `Object.prototype` (`<constructor>`) gets no warnings in the model, while the reference compiler throws a `TypeError`.
- **The empty String as the renderer module.** When ComponentRendererModule returns the empty String, the model makes no check (`a11yCheck_renderer_module`); [[ref:a11y.scope.custom-renderer]] leaves this case implementation-defined (Annex E), and the reference implementation makes the checks. No test covers it, and the generated tests leave it out.

## Compile codes {#sec-annex-d-static-codes}

`SvelteStatic` also decides most of the compile codes that `check` leaves out ([[ref:sec-annex-d-static-coverage]]). `checkAll` extends `check` with 62 more codes (`XCode`): the validation of compile options, the `customElement` and `customRenderer` attributes of `<svelte:options>`, the component structure, the HTML structure rules, markup names, the names and targets of `bind:` directives, template tags, runes in legacy mode, TypeScript features, bidirectional control characters, the words of `svelte-ignore` comments and the early errors of style sheets. With the 123 codes of `Code`, the model decides 185 codes of Annex C: 151 of the 183 compile errors and 34 of the 81 compile warnings (the 42 accessibility warnings are those of [[ref:sec-annex-d-static-a11y]]). Its subcommand is `svelte-model check-codes`.

### Files {#sec-annex-d-static-codes-files}

| File | Content |
|---|---|
| `SvelteStatic/CodesBase.lean` | the codes (`XCode`, `AnyCode`), the compile options as data (`OptValue`), the oracle `JsCodes` and its data form `CodesTable`, the tables of [[ref:sec-html-structure]] (closing by start tags, the content model, IsValidChild, IsValidDescendant), the table of binding names ([[ref:sec-validatebindtarget]]), the compile warning codes and the words of `svelte-ignore` comments |
| `SvelteStatic/CodesCss.lean` | the early errors of style sheets ([[ref:sec-style-early-errors-list]]) by structural recursion over `SvelteCore.StyleSheet` |
| `SvelteStatic/CodesRules.lean` | ValidateCompileOptions and EvaluateFunctionOption, the rules of each group (`XCtx.rules`) and `checkAll` |
| `SvelteStatic/CodesCommand.lean` | the subcommand `check-codes` of `svelte-model` |
| `SvelteStatic/CodesTheorems.lean` | the theorems of [[ref:sec-annex-d-static-codes-theorems]] |
| `SvelteStatic/AxiomsCodes.lean` | the axiom audit: a `#guard_msgs` for each of the 43 theorems |
| `tools/lean-check/codes.js` | the input of `check-codes` (the compile options as `OptValue`, the answers of `JsCodes`, the style sheet, the shapes that the reference parser does not give) and the comparison of [[ref:sec-annex-d-static-codes-differential]] |
| `tools/gen-lean-static-codes-tests.js`, `tests/suite/90-formal-static-codes` | the tests generated from the model ([[ref:sec-annex-d-static-codes-tests]]) |

Every definition cites the clause ids or requirement ids it models.

### Model {#sec-annex-d-static-codes-model}

**Oracle.** The ECMAScript and TypeScript syntax facts that the rules need and that `JsSyntax` and `JsStatic` do not give are the oracle `JsCodes` (a parameter, never an axiom). For each fragment of JavaScript it answers: the identifiers that an `each` pattern binds inside a rest element; for each parameter of a snippet, whether it is a rest element; the TypeScript constructs that [[ref:sec-typescript-early-errors]] names (enums, parameter properties, decorators, `accessor` fields, and namespaces with whether they are `declare` and the syntactic class of each statement of their body: a type declaration, a `declare` declaration, a nested namespace, or another statement), each with whether it is ambient; the string literals and template literal elements with their values; and the JavaScript `svelte-ignore` comments that immediately precede a node of the fragment and are not trailing comments ([[ref:markup.ignore.script-trailing]]). The rules are decided by Lean from these answers: whether a namespace body has only types (`nsTypesOnly`, the recursion of [[ref:ts.invalid.namespace]]), whether a literal contains a bidirectional control character (`bidiLiteralSpans`), and whether the last parameter of a snippet is a rest element. The shapes of expressions are those of `JsSyntax`. The front end computes the answers with the reference parser and acorn.

**Compile options.** `OptValue` is the value of the options object: undefined, null, a boolean, a number (its text), a string, an array, an object with its own properties in order, or a function, which is represented by its result for `{ filename }` (the call of EvaluateFunctionOption, [[ref:sec-evaluatefunctionoption]]). `Options.validate` is ValidateCompileOptions ([[ref:sec-validatecompileoptions]]) with the table of [[ref:sec-compile-options-list]] as data: step 1, step 2 (unrecognised names) for every property before step 3, then the rows in table order (nested options of `experimental` and `compatibility` by `validateFlat`), then the removed options that are errors, and the warnings of removed options and of deprecated options.

**Rules.** Each group is one function of `XCtx` (the context of `check` with the answers of `JsCodes` and the options): `checkCompileOptions`, `checkOptionsAttributes` (ValidateCustomElementTagName, the object form of `customElement`, `options_missing_custom_element`, `svelte_options_customrenderer_disabled`), `checkCustomElementProps`, `checkStructure`, `checkPlacement` (IsValidChild, IsValidDescendant and the text placement over the ancestors of each node, with blocks between an element and its ancestor giving `node_invalid_placement_ssr`), `checkAutoClosed` (HandleStartTag and HandleEndTag of [[ref:sec-closed-by-end-tag]] over the abstract syntax), `checkElements`, `checkBindings` (ValidateBindTarget), `checkTags`, `checkCustomRenderer`, `checkRuneUsage`, `checkTypeScript`, `checkBidi` (string literals of the template with the ignored codes of the node whose tag holds them) and `checkIgnoreWords` (`htmlIgnoreDiags` for the HTML comments of each fragment). `checkAll` appends their diagnostics to those of `check`, removes the warnings that `svelte-ignore` comments of scripts suppress, applies the exemptions of custom renderer components and then the `warningFilter` option.

**Style sheets.** `Css.sheetDiags` walks the rules of a style sheet with whether a rule has a parent rule and whether that parent is a lone global block, and checks each complex selector, including those in the arguments of pseudo-classes (`complexesOf`), with the mutual recursion of the nested CSS types.

### Coverage {#sec-annex-d-static-codes-coverage}

With `checkAll`, the compile codes that the model does not decide are:

- the syntax errors of `SvelteSyntax` (25 codes), and `unterminated_string_constant` and `element_invalid_closing_tag_autoclosed` of the parser;
- `css_unused_selector`, which `SvelteStyle` decides ([[ref:sec-annex-d-style]]);
- `state_referenced_locally`, `perf_avoid_inline_class` and `perf_avoid_nested_class`, which depend on the references inside JavaScript functions and classes beyond the oracle tables;
- `duplicate_class_field`, `state_field_duplicate` and `state_field_invalid_assignment` (class fields), `const_tag_invalid_reference` (async), `store_invalid_subscription_module` (Svelte modules, `.svelte.js`) and `legacy_component_creation` (more than one file).

### Theorems {#sec-annex-d-static-codes-theorems}

Every theorem (43) is checked by the kernel and listed in `SvelteStatic/AxiomsCodes.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. They hold for every oracle.

- **HTML structure** ([[ref:sec-html-structure]]): the two tables are consistent, the text placement is the row `#text` of IsValidChild, blocks only downgrade placement to warnings, and a misplaced element gets `node_invalid_placement` end to end:

  ```
  theorem closesByStartTag_not_validChild (p c : String) (h : closesByStartTag p c = true) :
      isValidChild c p = false
  theorem isValidChild_text_iff (p : String) :
      isValidChild "#text" p = false ↔ p ∈ XCtx.textParents
  theorem elementPlacement_blocked (ign : List String) (anc : List Anc) (c : String)
      (sp : Span) (h : ∀ q ∈ XCtx.enclosingRegulars anc false, q.2 = true) :
      xdiag .node_invalid_placement sp ∉ XCtx.elementPlacement ign anc c sp
  theorem checkPlacement_parent (y : XCtx) (v : FragVisit) (hv : v ∈ y.x.visits) (e : Element)
      (i : Nat) (hi : v.nodes[i]? = some (.element e)) (hreg : e.form = .regular)
      (hslot : Ctx.isSlotElement v.ancestors e = false) (p : String) (rest : List (String × Bool))
      (henc : XCtx.enclosingRegulars v.ancestors false = (p, false) :: rest)
      (hinv : isValidChild e.name p = false) :
      xdiag .node_invalid_placement e.span ∈ y.checkPlacement
  ```

  with `textParents_plain`, `isValidChild_custom_child`, `isValidChild_custom_parent`, `isValidChild_template` and `isValidDescendant_custom` ([[ref:html.placement.custom-elements]]).
- **Bindings** ([[ref:sec-validatebindtarget]]): `validateBindTarget_unknown` (an unknown name is `bind_invalid_name`, case-sensitively), `validateBindTarget_this`, `validateBindTarget_checked_no_type`, `validateBindTarget_contenteditable_missing`, `boundElementName_component`.
- **Custom element names** ([[ref:sec-validatecustomelementtagname]]): `matchesTagName_hyphen` (TagNameRegExp requires a hyphen) and `validateTagName_reserved` (every reserved name passes TagNameRegExp and is `svelte_options_reserved_tagname`); `validateTagName_empty`, `validateTagName_none` and `validateTagName_uppercase` check single inputs.
- **Compile options** ([[ref:sec-validatecompileoptions]]): `validate_not_object`, `accepts_customRenderer_relative`, and step 2 before step 3:

  ```
  theorem validate_unrecognised (ps : List OptProp) (p : OptProp) (hp : p ∈ ps)
      (h1 : ¬ ∃ a, (p.key, a) ∈ Options.topRows) (h2 : p.key ∉ Options.removedErrors)
      (h3 : ¬ ∃ c, (p.key, c) ∈ Options.removedWarnings) (h4 : p.key ∉ Options.prototypeNames) :
      Options.validate (.object ps) = .error .options_unrecognised
  ```

  `validate_removed` holds for an object with one property only, and `accepts_function` unfolds the definition of the accepted values.
- **TypeScript** ([[ref:ts.invalid.namespace]], [[ref:sec-typescript-early-errors]]): `tsInvalid_namespace_types` (a namespace whose body has only type and `declare` declarations is accepted), `tsInvalid_namespace_other`, `tsInvalid_namespace_nested` (the rule is recursive: a nested namespace with a value makes the outer one an error) and `tsInvalid_ambient` (an ambient construct is erased).
- **Bidirectional control characters** ([[ref:text.warning.bidi-js]]): `bidiLiteralSpans_iff`: a string literal or template literal element is reported exactly when its value contains one of the code points.
- **`svelte-ignore` words** ([[ref:markup.ignore.unknown-code]], [[ref:markup.ignore.legacy-code]], [[ref:markup.ignore.no-node]]): `ignoreWordCode_warning`; `ignoreWordCode_legacy`: every legacy code gives `legacy_code` except `module-script-reactive-declaration`, whose replacement is not a warning code and which gives `unknown_code`; `wordDiags_legacy` (no warning in legacy mode); `htmlIgnoreDiags_no_node` (the comments of a fragment that has only comments and text without bidirectional control characters are never evaluated).
- **Style sheets** ([[ref:sec-style-early-errors-list]]): `ruleDiags_leading` ([[ref:css.selector.leading-combinator]]); `complexDiags_no_nesting` and `ruleDiags_nested_nesting` ([[ref:css.nesting.placement]]: a rule with a parent rule never gets `css_nesting_selector_invalid_placement`); `isGlobalRelative_bare` and `isGlobalRelative_not_global` unfold steps 2 and 3 of IsGlobalRelativeSelector.
- **`checkAll`** keeps every error of `check` in a component that is not a custom renderer component (by construction: `checkAll` removes warnings only):

  ```
  theorem checkAll_keeps_errors (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
      (filtered : List String) (c : Component)
      (hcr : (XCtx.mk (mkCtx syn st (CheckOptions.ofCompile co) c) jc co).isCustomRenderer = false)
      (d : Diagnostic) (hd : d ∈ check syn st (CheckOptions.ofCompile co) c)
      (he : d.severity = .error) :
      XDiagnostic.ofBase d ∈ checkAll syn st jc co filtered c
  ```

  with the helper lemmas `lookup_mem`, `isDefined_undefined`, `except_ok_bind` and `except_map_error`.

Not proved: that the rules are the prose of their requirements beyond these theorems (they are transcriptions, sampled by the differential test and the generated tests), and properties of `checkAutoClosed`, of the object form of `customElement`, and of the JavaScript part and the script and style parts of `checkIgnoreWords`.

### Differential test {#sec-annex-d-static-codes-differential}

`node tools/lean-check-diff.js` runs `check-codes` after `check` and `a11y` (when the executable provides it) over the tests of the subset of `check` and over the single-file tests that the subset leaves out because of their compile options (converted with convert.js; those that the reference parser rejects are left out). For a `compile-error` test with a decided code, the model must report it; with an undecided code, the model must report no error; for the other tests, the multisets of decided warnings must be equal. When this clause was last updated, 5,253 tests were compared (175 for their compile options) and all agreed. 2,724 of the compared tests are generated from the Lean models (`90-formal-*`, 1,882 of them from the model of this clause, [[ref:sec-annex-d-static-codes-tests]]) and are not independent of the model; the other 2,529 tests all agreed. An earlier version of `02-markup/ignore-script-element-unknown-code` expected one `unknown_code` for a comment before a `script` element that an expression tag followed, where the model reported two, since by [[ref:sec-svelte-ignore-evaluation]] that comment is evaluated once for the `script` element and once for the expression tag (the NOTE of [[ref:markup.ignore.script-element]]); the test now places the `script` element last.

### Generated tests {#sec-annex-d-static-codes-tests}

`node tools/gen-lean-static-codes-tests.js --clean` writes the tests of `tests/suite/90-formal-static-codes` from the model, and `node tools/check-lean-tests.js --only static-codes` checks that they are up to date. The families enumerate compile options, custom element tag names and `customElement` values, the component structure, every pair of a set of parent and child elements (one test each), placement across blocks and ancestors, the closing by start tags, every binding name on every kind of element, `:global` and `&` in style rules, render, debug and const tags, markup names and self-closing tags, TypeScript statements, bidirectional control characters, `svelte-ignore` words in both modes, JavaScript `svelte-ignore` comments in template expressions and trailing comments, runes in legacy mode and custom renderers. A component with one error code is a `compile-error` test, otherwise the test expects the model's warnings; the components avoid the constructs of the codes that the model does not decide. Each case lists the requirements it exercises; a test cites, for each of its codes, those of them that define the code (their text names it, its row of Annex C cites them or their clause, or the tests outside `90-formal-*` that expect the code cite them), and a test without diagnostics cites the first of them. A code of another rule that the component also triggers is cited with the requirement that the other tests cite most often for it. When this clause was last updated, there were 1,888 tests (1,075 `compile-error`, 112 `compile-warning`, 701 `compile`; 6 of them at the reference level, for [[ref:markup.ignore.script-trailing]]), and all 1,888 pass against the reference implementation at the reference level.

### Simplifications {#sec-annex-d-static-codes-simplifications}

- **Oracle.** The syntactic facts listed in [[ref:sec-annex-d-static-codes-model]] come from `JsCodes`. For [[ref:each.bind-rest]] and [[ref:snippet.rest-parameter]] the oracle answers are the whole syntactic part of the rule (which identifiers lie inside a rest element, which parameters are rest elements); Lean only decides which bindings refer to them and that the last parameter counts. Which node a JavaScript comment immediately precedes, and whether it is a trailing comment ([[ref:markup.ignore.script-trailing]]), are oracle answers too. The comments that precede a node for its `svelte-ignore` codes (`JsStatic.ignores`) are recomputed by `tools/lean-check/codes.js` without trailing comments for `check-codes`; the main pass of `check` still uses those of `tools/lean-check/convert.js`, which keep trailing comments.
- **Preceding comments.** A JavaScript comment precedes a node only when only white space and other comments lie between them ([[ref:sec-svelte-ignore-evaluation]]). A comment followed by `)`, `;` or `}` precedes no node, so `f(/* svelte-ignore x */);` followed by a statement is never evaluated; whether it applies is implementation-defined (Annex E), and the reference implementation attaches it to the next statement and evaluates it.
- **Compile options.** A function option is its result for `{ filename }`; a function that depends on anything else is not modelled. Whether a function counts as an object for `experimental` and `compatibility` is not stated by [[ref:sec-validatecompileoptions]]; the model treats it as not an object. Which error is thrown when more than one option is invalid is implementation-defined ([[ref:sec-validatecompileoptions]], Annex E); the model checks the removed options that are errors after the rows of the table, and the reference implementation checks `legacy` before `namespace` and `compatibility` before `namespace`. The names of the properties of `Object.prototype` are accepted by step 2 (implementation-defined, Annex E).
- **Closing by start tags.** The depth of the stack of open nodes is approximated by the nesting of fragments (each branch of a block is one entry), and the walk is bounded by the length of the source text.
- **`svelte-ignore` comments.** The comment before the `style` element of [[ref:css.unused.ignore]] is evaluated once, as [[ref:sec-svelte-ignore-evaluation]] lists. An HTML comment followed by a text node with several runs of bidirectional control characters is evaluated once for that text node; the number of evaluations is implementation-defined there (Annex E), and the reference implementation evaluates it once per run.
- **Debug tags.** As [[ref:sec-debug-tag-syntax]] says, the model removes the redundant parentheses of X first, so `{@debug (a, b)}` has the arguments `a` and `b`.
- **TypeScript.** The nesting of namespaces that `nsTypesOnly` follows is bounded by the number of TypeScript constructs of the fragment (a deeper nesting cannot occur).
- **Modules.** Only components are checked; the rules for Svelte modules (`.svelte.js`) and those that need more than one file are not modelled ([[ref:sec-annex-d-static-codes-coverage]]).
