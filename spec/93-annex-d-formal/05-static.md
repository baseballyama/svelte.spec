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
- `duplicate_class_field`, `state_field_duplicate` and `state_field_invalid_assignment` (class fields), `const_tag_invalid_reference` (async), `store_invalid_subscription_module` (Svelte modules, `.svelte.js`) and `legacy_component_creation` (a rule of one file, [[ref:legacy.api.creation-warning]], that the syntax trees `Es` cannot decide: they record neither the keys of object literals nor which import is a default import; [[ref:sec-annex-d-static-rows-simplifications]]); `const_tag_invalid_reference` is decided by `check-rows` ([[ref:sec-annex-d-static-rows-constref]]).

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

`node tools/lean-check-diff.js` runs `check-codes` after `check` and `a11y` (when the executable provides it) over the tests of the subset of `check` and over the single-file tests that the subset leaves out because of their compile options (converted with convert.js; those that the reference parser rejects are left out). For a `compile-error` test with a decided code, the model must report it; with an undecided code, the model must report no error; for the other tests, the multisets of decided warnings must be equal. When this clause was last updated, 5,368 tests were compared (175 for their compile options) and all agreed. 2,832 of the compared tests are generated from the Lean models (`90-formal-*`, 1,882 of them from the model of this clause, [[ref:sec-annex-d-static-codes-tests]]) and are not independent of the model; the other 2,536 tests all agreed. An earlier version of `02-markup/ignore-script-element-unknown-code` expected one `unknown_code` for a comment before a `script` element that an expression tag followed, where the model reported two, since by [[ref:sec-svelte-ignore-evaluation]] that comment is evaluated once for the `script` element and once for the expression tag (the NOTE of [[ref:markup.ignore.script-element]]); the test now places the `script` element last.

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

## ECMAScript syntax trees {#sec-annex-d-static-es}

`check` reads the scope analysis inside JavaScript fragments from the oracle tables `JsSyntax` and `JsStatic` ([[ref:sec-annex-d-static-javascript]]). `SvelteStatic` also computes that analysis itself, from the ECMAScript syntax trees of the fragments, and decides with it the codes that depend on references inside functions and classes: `state_referenced_locally`, `perf_avoid_inline_class`, `perf_avoid_nested_class`, `duplicate_class_field`, `state_field_duplicate`, `state_field_invalid_assignment`, and the early errors of Svelte modules (`.svelte.js`, [[ref:sec-svelte-modules-early-errors]]): `store_invalid_subscription_module`, `global_reference_invalid`, `state_invalid_export`, `derived_invalid_export`, `invalid_arguments_usage`, `import_svelte_internal_forbidden`, `runes_mode_invalid_import`, `dollar_binding_invalid` and `dollar_prefix_invalid`. ECMAScript syntax stays an oracle: the syntax tree of each fragment is an input (a parameter, never an axiom), and every rule is decided by Lean from it. The analysis is executable and its structure is proved (the theorems below); the main `check` command and its theorems still read the oracle tables, and the agreement of the analysis with those tables is tested, not proved.

### Files {#sec-annex-d-static-es-files}

| File | Content |
|---|---|
| `SvelteStatic/EsScope.lean` | the syntax trees (`Es`: the ECMA-262 productions that create scopes, declare bindings or reference them, and a generic node for the rest), the scopes (`ScopeId`, `ScopeTag`), the contexts (`Ctx`: scope chain, enclosing function bodies, functions that contain the node syntactically, and flags), the walk (`walk`, `walkList`, `walkDecls`, by structural recursion), declarations, references, `resolveIn` (ResolveBinding inside the fragments) and the answers of `JsSyntax` and `JsStatic` for one fragment |
| `SvelteStatic/EsCommand.lean` | the subcommand `check-es`: `check` on the oracle in which the answers for the covered fragments are those of the analysis |
| `SvelteStatic/EsCodes.lean` | the codes listed above, for the groups of a component (module script, instance script, template) and for Svelte modules |
| `SvelteStatic/EsCodesCommand.lean` | the subcommands `check-ext` (components) and `check-module` (Svelte modules) |
| `SvelteStatic/EsTheorems.lean`, `SvelteStatic/EsFnTheorems.lean`, `SvelteStatic/EsCodesTheorems.lean`, `SvelteStatic/A11yComplete.lean` | the theorems of [[ref:sec-annex-d-static-es-theorems]] |
| `SvelteStatic/AxiomsEs.lean` | the axiom audit: a `#guard_msgs` for each of the 110 theorems of these files |
| `tools/lean-check/es.js` | the syntax trees of the fragments of a component (from the reference parser) and of a Svelte module (from acorn), the groups that share an outer scope, the JavaScript `svelte-ignore` comments of the nodes, and the passes of [[ref:sec-annex-d-static-es-differential]] |
| `tools/gen-lean-static-es-tests.js`, `tests/suite/90-formal-static-es` | the tests generated from the model ([[ref:sec-annex-d-static-es-tests]]) |

Every definition cites the clause ids or requirement ids it models.

### Model {#sec-annex-d-static-es-model}

**Analysis.** The roots of a group (the statements of a script, or the root of one template expression, pattern, parameter list or declaration) are walked in the outer scope of the group. A block, the head of a `for` statement, a `switch` statement, a `catch` clause, the name of a named function expression, the parameters of a function, a class body and the class scope of a named class expression each push a scope ([[ref:sec-scope-tree]] item 4); a function body and a class static block also push an enclosing function body ([[ref:sec-functiondepth]]). Entering a function node (its parameters and its body) records the function as containing the node syntactically (`Ctx.encl`); a class static block is not a function in this sense. Each declaration records its form, and its scope is the innermost scope, or the nearest function body, static block or outer scope for `var` (ECMA-262 VarScopedDeclarations). Each reference records its role (read, assignment target, update operand, [[ref:sec-assignments]]), whether it is inside a destructuring target, whether it is inside the arguments of `$derived` or `$inspect`, inside a fallback of a props declaration (a default value of the pattern of `let {...} = $props()`), or a bindable default. `resolveIn` resolves a reference to the first declaration of its name in the innermost scope of its chain that declares it ([[ref:sec-resolvebinding]]); a reference that no scope of the group declares is resolved by `check` in the scopes of the component.

**Connection to `check`.** `check-es` replaces, for every fragment that a group covers, the declarations, references and top-level `await` of `JsSyntax`, and the scopes of declarations, names of class expressions, `for await` statements, assignment targets, `$` labels and arrow functions with `await` of `JsStatic`, with the answers of the analysis; the other answers (shapes, sites, bound names, comments) stay those of the tables. The depth of a declaration is its FunctionDepth relative to the fragment ([[ref:sec-functiondepth]] step 5: block bodies and static blocks; the expression body of an arrow function creates no scope), and `inNonArrowFunction` of a reference says whether a function that is not an arrow function contains it, parameters included ([[ref:scope.arguments]]). `check-ext` adds the codes of `EsCodes` to the result of `check` on that oracle, without the warnings that `svelte-ignore` comments of the scripts suppress.

**Codes.** `refWarns` and `referencedLocally` are [[ref:state.warn.referenced-locally]] with its exemptions ([[ref:state.warn.referenced-locally-closure]], [[ref:state.warn.referenced-locally-object]] through IsStaticallyNonProxyable, [[ref:state.warn.referenced-locally-inspect]], [[ref:derived.referenced-locally]], [[ref:props.warn.referenced-locally]]). A reference reads its binding (`Ref.reads`) unless it is the operand of an update expression, the target of a compound assignment, or the whole left operand of an assignment with `=`; an identifier inside a destructuring target and the left-hand side of `for`-`in`/`for`-`of` are reads. The closest enclosing function of a reference or declaration is the innermost function that contains it syntactically, parameters included, identified by its span and nesting level; the top level of a script counts as one function. `scanMembers` and `duplicateMembers` are CheckDuplicateClassMembers ([[ref:sec-checkduplicateclassmembers]]); `stateFieldDuplicate` and `stateFieldInvalidAssignment` are [[ref:state.field.duplicate]] and [[ref:state.field.invalid-assignment]]; `perfDiags` is [[ref:sec-state-fields-warnings]] with the function depth of the context (block bodies and static blocks) and the base depth of the place. `moduleDiags` applies the rules of a Svelte module to the whole module, which is always in runes mode: [[ref:source.module.store-subscription]], [[ref:source.module.dollar-dollar]], [[ref:source.module.state-invalid-export]], [[ref:source.module.derived-invalid-export]], [[ref:scope.arguments]], [[ref:source.module.internal-import]] (`importDiags`), CheckDeclaredName with [[ref:scope.dollar.depth]] and [[ref:scope.dollar.runes-declarations]] (`checkDeclaredName`), [[ref:scope.dollar.class-expression]], and the class, performance and `state_referenced_locally` rules.

### Theorems {#sec-annex-d-static-es-theorems}

Every theorem (110) is checked by the kernel and listed in `SvelteStatic/AxiomsEs.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. They hold for every syntax tree of the oracle.

- **The walk** (`walk_ok`, a mutual structural induction over `Es`): every context of an occurrence of the analysis is reached from the context of the root by entering scopes, entering function bodies, entering function nodes and setting flags (`Reach`), and every declaration is declared where `DeclOk` says. From it, with the invariant `Wf` of the reached contexts, `analyze_functionDepth` and `analyze_chain_outer` state that the recorded function bodies are exactly the function-body and static-block scopes of the chain and that every chain ends with the outer scope. These two are bookkeeping invariants of `Ctx.push` and `Ctx.enter`; which syntax nodes become functions is stated by the theorems of the next item.
- **Functions** (`SvelteStatic/EsFnTheorems.lean`):

  ```
  theorem func_items_enclosed {m : Mode} (hm : ∀ f i, m ≠ .decl f i) {c : Ctx} {k : FnKind}
      {name : List Ident} {params body : List Es} {eb : Bool} {sp : Span} {it : Item}
      (h : it ∈ walk m c (.func k name params body eb sp)) (hn : it ∉ fnNameItems c k name sp)
      {c' : Ctx} (hc' : it.ctx? = some c') :
      ∃ l, c'.encl = l ++ ⟨sp, k == .arrow, false⟩ :: c.encl
  theorem closure_no_warning ... (hr : Item.ref n s role c' h u p ∈ walk m c (.func k name params body eb sp))
      (hd : ∀ d, resolveIn ds c'.chain n = some d → closestFn d.ctx = closestFn c) :
      refWarns ds ρ ⟨n, s, role, c', h, u, p⟩ = false
  theorem body_perfDepth (c : Ctx) (k : FnKind) (name : List Ident) (sp : Span) (body : List Es)
      {it : Item} (h : it ∈ walkList .expr (fnBodyCtx c k name sp false) body) {c' : Ctx}
      (hc' : it.ctx? = some c') : perfDepth c' ≥ perfDepth c + 1
  theorem module_arguments_iff (m : ModuleInput) (s : Span) :
      (⟨.invalid_arguments_usage, s⟩ : EDiag) ∈ moduleDiags m ↔
        ∃ r ∈ refs (analyze m.roots), r.sp = s ∧ r.name = "arguments" ∧
          r.resolved (decls (analyze m.roots)) = none ∧ r.ctx.encl.all (·.arrow) = true
  ```

  Every occurrence inside a function node, in its parameters or its body, is contained in that function (`func_items_enclosed`, `func_closestFn`), so a reference there never causes `state_referenced_locally` for a binding whose closest enclosing function is the one around the function node ([[ref:state.warn.referenced-locally-closure]], `closure_no_warning`; `refWarns_iff` and `referencedLocally_mem` state the conditions of the warning); `arguments_in_function_ok` and `module_arguments_iff` give [[ref:scope.arguments]] for Svelte modules, parameters included; `walk_func` shows how a function node is analysed, `params_fns` that its parameters do not add to the function depth (NOTE of [[ref:sec-functiondepth]]), and `body_perfDepth` with `perfDiags_nested_mem` and `function_class_warns` that a class declaration in the block body of a function of the instance script gets `perf_avoid_nested_class` ([[ref:state.perf.nested-class]]).
- **Declarations** ([[ref:sec-scope-tree]] items 4 and 6, ECMA-262 BoundNames): soundness, `decl_scope_param`, `decl_scope_catch`, `decl_scope_fnName`, `decl_scope_class_only` (the class scope of a named class expression declares only its name) and `decl_scope_var` (a `var` declaration is hoisted to the nearest variable scope through no function body); completeness, `walk_decl_bound` (every name of `boundNames` of a binding pattern is declared with the form of the declaration in the scope chain of the pattern), `func_params_declared` (in the parameter scope of that very function), `catch_params_declared` (in the scope of that `catch` clause) and `var_declared` (every name bound by a declarator of a variable declaration, in `declScopeOf` of the declaration).
- **Resolution** ([[ref:sec-resolvebinding]]): `resolveIn_innermost` and `resolveIn_none`, about `resolveIn` for any declarations and chain.
- **Reads** ([[ref:sec-assignments]]): `assign_ident_not_read`, `assign_array_reads`, `assign_object_reads` and `forOf_head_reads` show, for every name, context and value, which targets are reads; they are small statements about one shape each.
- **CheckDuplicateClassMembers** ([[ref:sec-checkduplicateclassmembers]]): `scan_keys_mono`, `duplicate_fields` ([[ref:state.field.duplicate-member-plain]]: two non-static, non-computed fields with the same name anywhere in the body throw), `accessor_pair` ([[ref:state.field.duplicate-member-accessor-pair]]); `static_fields_ignored` ([[ref:state.field.duplicate-member-static-fields]]) is the fall-through case of `scanMembers` restated.
- **Accessibility** ([[ref:sec-a11y-applicability]]): `ElemIn` states, independently of `checkedElements`, where an element occurs in a template, and `checkedElements_complete` shows that every checked element of the template is listed; with `checkedElements_form` ([[ref:sec-annex-d-static-a11y-theorems]]), `checkedElements` lists exactly the checked elements ([[ref:a11y.scope.elements]], [[ref:a11y.scope.svelte-element]], [[ref:a11y.scope.not-components]]).

Not proved: that the answers of `check-es` equal those of the oracle tables, or any theorem of `check` instantiated with them (this is tested, [[ref:sec-annex-d-static-es-differential]]); that `state_field_invalid_assignment`, `state_field_duplicate`, `perf_avoid_inline_class`, IsStaticallyNonProxyable, the rules of Svelte modules other than [[ref:scope.arguments]], and `declTagDiags` have properties beyond their definitions; that the flags of a reference (inside `$derived`/`$inspect` arguments, inside a props fallback) are set exactly for the nodes the requirements name.

### Differential test {#sec-annex-d-static-es-differential}

`node tools/lean-check-diff.js` runs three more passes after `check-codes`, when the executable provides `check-es`. The first runs `check-es` over the tests of the subset of `check` and compares, for every covered fragment, the answers of the analysis with those of convert.js (the scopes as partitions of the declarations) and the diagnostics with those of `check` on the oracle tables. Two conventions of convert.js differ from the specification, and a difference that disappears under them (the output `syntaxConvert` of `check-es`) is reported as a deviation, not a disagreement: convert.js counts the expression body of an arrow function in the depth of a declaration (against [[ref:sec-functiondepth]] step 5), and it counts only function bodies for `inNonArrowFunction` (against [[ref:scope.arguments]], whose functions contain their parameters). The second runs `check-ext` over the same tests and compares the codes of `Code` and `ECode` as in [[ref:sec-annex-d-static-codes-differential]]; for a `compile` test without a warning list it also compares the warnings of `ECode` with those of the reference implementation. The third runs `check-module` over every test whose only source file is `main.svelte.js` (syntax trees from acorn; a source text that acorn rejects is left out), with the same comparison with the reference implementation. A `compile-error` test agrees when the expected code is among the model's errors; the other codes of `ECode` that the model also reports are listed. When this clause was last updated: the analysis covered 32,766 fragments of 4,941 tests; for 4,922 its answers agree with convert.js and for 19 they agree up to the two deviations (17 of them generated tests; the independent ones are `04-state/placement-default-parameter`, a reference `$state` in a parameter default, and `04-state/warn-referenced-locally-class-body`, references in a class field initializer and a class static block), and the diagnostics of `check` agreed for 4,941 of 4,941; `check-ext` agreed on all 4,941 tests (72 with `state_referenced_locally`, 12 with `perf_avoid_nested_class`, 8 with `perf_avoid_inline_class`, 34 with `global_reference_invalid`, 10 with `state_invalid_export`, 8 with `derived_invalid_export`, 5 with `invalid_arguments_usage`, and the codes that `check` also decides), and for the 177 `compile` tests without a warning list that the reference implementation accepts its warnings of `ECode` equal the model's; `check-module` agreed on all 199 module tests (7 rejected by acorn and left out), among them 27 with `duplicate_class_field`, 7 with `state_field_duplicate`, 10 with `state_field_invalid_assignment`, 14 with `state_invalid_export`, 8 with `derived_invalid_export`, 5 with `store_invalid_subscription_module`, 8 with `state_referenced_locally`, 3 with `invalid_arguments_usage`, 5 with `dollar_prefix_invalid`, 2 with `dollar_binding_invalid`, 2 with `import_svelte_internal_forbidden` and 2 with `runes_mode_invalid_import`; in 7 `compile-error` module tests that expect `state_field_duplicate` the model also reports `duplicate_class_field` or `state_field_invalid_assignment` ([[ref:sec-annex-d-static-es-simplifications]], class rules). 108 of the component tests and 52 of the module tests are generated from this model ([[ref:sec-annex-d-static-es-tests]]) and are not independent of it; the other 4,833 and 147 tests all agreed.

### Generated tests {#sec-annex-d-static-es-tests}

`node tools/gen-lean-static-es-tests.js --clean` writes the tests of `tests/suite/90-formal-static-es` from the model, and `node tools/check-lean-tests.js --only static-es` checks that they are up to date. The families combine eight kinds of declaration (state with a primitive or an object argument, reassigned state, raw state, state without argument, derived, prop, bindable prop) with eleven places of a read (the top level, a block, a function, an arrow function, the argument of `$derived`, of `$inspect`, a class field initializer, the template, a default value of a parameter, a computed key of a parameter pattern, a default value of a destructuring declaration); reads that are assignment targets (`=`, update, array and object destructuring, `for`-`of`, array destructuring defaults) and a prop read in the fallback of another prop; class declarations and `new class {}` at several function depths in the instance script, the module script, the template (`new` only) and Svelte modules; class bodies of Svelte modules with fields, methods, accessors, static members and state fields of the body and of the constructor; and Svelte modules with exports of state and derived variables, store subscriptions, `arguments` (at the top level, in functions, arrows, methods and parameter defaults), `$` references, imports from `svelte/internal` and of `beforeUpdate` (also as a string literal), and `$`-prefixed declarations at depths 0, 1 and 2 and as parameters. A source text with one error code is a `compile-error` test, with more than one it is left out, otherwise the test expects the model's warnings. When this clause was last updated, there were 160 tests (26 `compile-error`, 35 `compile-warning`, 99 `compile`), and all 160 pass against the reference implementation. Two component cases that the model decides as the reference implementation does are not generated, because `check` on the tables of convert.js decides them otherwise (the deviations above): `function f(a = arguments.length) {}` in the instance script, and `const g = () => function () { var $x = 1; };` in the module script of a component in legacy mode (the reference implementation rejects it with `dollar_prefix_invalid`).

### Simplifications {#sec-annex-d-static-es-simplifications}

- **Oracle.** The syntax trees come from the reference parser (template expressions and scripts) and from acorn (Svelte modules); `Es` keeps only the nodes that create scopes, declare or reference bindings, or that a rule reads (calls, `new`, members, assignments, updates, `await`, classes and their members, imports with their module specifier and imported names), and a generic node with its children for the rest. TypeScript type annotations are not part of the trees. `Es` admits trees that no ECMAScript program has (for example a class declaration in a parameter list); the theorems hold for them too.
- **Groups.** The statements of the module script and of the instance script are two groups whose outer scopes are separate; a template expression is a group of its own, so a reference from the template to a script binding is resolved by `check`, not by `resolveIn`. A fragment that the reference parser re-keys (a parenthesized expression with a comment) keeps the answers of the tables for its static answers.
- **Function depth of references.** The `depth` of a reference counts every enclosing function body, the expression body of an arrow function included (a reference there is inside a function); only the depth of declarations is FunctionDepth.
- **`state_referenced_locally`.**
  - Whether an export specifier (`export { a }`) is a read is not stated by [[ref:state.warn.referenced-locally]]; the model, like the reference implementation, does not count it.
  - An identifier inside a destructuring target and the left-hand side of `for`-`of` are reads, by the letter of [[ref:state.warn.referenced-locally]] ("not the left operand of an assignment"), as in the reference implementation.
  - A reference in a class field initializer, or in a class static block, has the closest enclosing function of the class (neither is a function), so it warns, as in the reference implementation for a binding declared outside the class.
  - A reference to a state variable or a derived in a fallback of a props declaration does not warn, as in the reference implementation; [[ref:props.warn.referenced-locally]] exempts only reads of props there.
- **Performance warnings.** The template has the base depth of the instance script for `new class {}`; no generated test asserts `perf_avoid_nested_class` in the template, which [[ref:state.perf.nested-class]] does not name.
- **Class rules.** When the same class has two state field declarations of the same name, `state_field_duplicate` applies together with `duplicate_class_field` (two fields of the body) or `state_field_invalid_assignment` (two in the constructor): the model reports both and the generated tests leave such a class out, while the reference implementation reports `state_field_duplicate`. A constructor statement `this.x op= $state(...)` with an operator other than `=` is not a state field declaration ([[ref:sec-state-field-declarations]] item 2).
- **Svelte modules.** The placement and arguments of the runes in Svelte modules are decided by `check-module-runes` ([[ref:sec-annex-d-static-modrunes]]); `check-module` alone does not decide them.
- **Not modelled.** The effect of compile options on the output, the component module and Svelte modules at run time, store subscriptions and template expressions at run time, `const_tag_invalid_reference`, `legacy_component_creation`, the parser codes `unterminated_string_constant` and `element_invalid_closing_tag_autoclosed` beyond [[ref:sec-annex-d-syntax-errors-full]], and a catalogue of the runtime errors and warnings of Annex C tied to the models that raise them. The precedence rules [[ref:each.continuation-precedence]] and [[ref:await.continuation-precedence]] and the end of the word in ExternalLexicalDeclaration as an *IdentifierPart* are modelled by `syntaxErrorInt` ([[ref:sec-annex-d-syntax-errors-int]]).

## Runes of Svelte modules {#sec-annex-d-static-modrunes}

The early errors of the runes of a Svelte module ([[ref:sec-runes-early-errors]], [[ref:sec-svelte-modules-early-errors]]): where `$state`, `$state.raw`, `$derived`, `$derived.by`, `$effect` and its variants, `$props`, `$props.id`, `$bindable`, `$host` and `$inspect.trace` may occur, their arguments and their keypaths, decided over the ECMAScript syntax tree `Es` of the module ([[ref:sec-annex-d-static-es]]) instead of the oracle sites of a component.

### Files {#sec-annex-d-static-modrunes-files}

| File | Content |
|---|---|
| `SvelteStatic/ModRunes.lean` | the rune references of a module with their placement (`siteRefs`, a walk `sw` that has the contexts of `walk`), the rules (`modPlacement`, `modCallCodes`, `modKeypathCodes`) and `moduleRuneDiags` |
| `SvelteStatic/ModRunesCommand.lean` | the subcommand `check-module-runes`: the diagnostics of `check-module` followed by `moduleRuneDiags` |
| `SvelteStatic/ModRunesTheorems.lean` | the positions of the walk (`Pos`, `SOcc`, `sw_eq`) and the theorems that conclude a diagnostic or its absence for one parent ([[ref:sec-annex-d-static-modrunes-theorems]]) |
| `SvelteStatic/ModRunesWalk.lean` | `sw` and the scope analysis `walk`: every site is a reference of `analyze` ([[ref:sec-annex-d-static-modrunes-walk]]) |
| `SvelteStatic/ModRunesParent.lean` | the syntax tree with ancestors (`TOcc`), IsValidStateRunePlacement on it (`ValidStatePlacement`), the invariant of the positions of the walk and the acceptance theorems ([[ref:sec-annex-d-static-modrunes-parent]]) |
| `SvelteStatic/AxiomsModRunes.lean` | the axiom audit: a `#guard_msgs` for each of the 103 theorems of the three files (64, 16 and 23) |
| `tools/lean-check-module-runes.js` | the differential test ([[ref:sec-annex-d-static-modrunes-differential]]) |
| `tools/gen-lean-static-int-tests.js`, `tests/suite/90-formal-static-int` | the generated tests ([[ref:sec-annex-d-static-modrunes-tests]]) |

### Model {#sec-annex-d-static-modrunes-model}

`sw` walks a module as `walk` does and records each identifier with its scope context, the member steps that follow it (`.raw`, `.by`, `.pre`, ...) and the **parent** of the outermost member access or call that it heads (`SParent`: the argument of a call, a `ChainExpression`, an expression statement, the initializer of a declarator with its kind and target, a class field, an assignment with its operator and whether the target is `this.x` with a valid key in an expression statement of a constructor, the default of a destructured prop, or any other position). The parent is passed down from a member access to its object and from a call to its callee, so that the identifier receives the parent of the whole chain ([[ref:sec-getrunename]]). A node that is itself the object or the callee (it has steps) reads its own parent as `other` (`SParent.here`): an assignment `(this.x = $state(0)).y` in a constructor is not the expression of the statement, and a function or a node that is the callee is not a constructor function or statement.

A rune reference is an identifier whose name is a base rune name and that resolves to no declaration of the module (`resolveIn`, [[ref:sec-resolvebinding]]). Its codes are those of the clauses: a state or derived rune is valid only as the initializer of a declarator, as a class field initializer, or as the value of a constructor assignment to `this.x` that is the expression of an expression statement of the constructor body ([[ref:state.placement.valid]], [[ref:state.placement.invalid]], [[ref:state.placement.constructor-return]], [[ref:derived.placement.valid]], [[ref:derived.placement.invalid]]); `$effect` only as an expression statement ([[ref:effect.placement]]); `$inspect.trace` only as the first statement of a function body ([[ref:inspect.trace.early.placement]]); `$props`, `$props.id` and `$host` never in a module; the argument counts, spreads and keypaths as in [[ref:sec-runes-early-errors]].

### Theorems: one parent at a time {#sec-annex-d-static-modrunes-theorems}

`SOcc roots p` holds for the root positions of the module and for the positions that `sw` reads next from a reached position (`Pos.kids`); `sw_eq : p.sw = p.own ++ p.kids.flatMap Pos.sw` shows that these are exactly the recursive calls of `sw`, so every site recorded at a reached position is a site of the module (`SOcc.sub`). `SOcc` follows the walk: it passes the parents as `sw` does. Its link to the syntax tree is the invariant of [[ref:sec-annex-d-static-modrunes-parent]]. The theorems of `ModRunesTheorems.lean` hold at any depth:

- Rejections, each for one kind of parent, when the module declares no binding of the rune name: `module_state_argument`, `module_state_statement`, `module_state_operand` (an operand of a node of any other ESTree type), `module_state_optional_call` ([[ref:state.placement.optional-call]]), `module_constructor_return` ([[ref:state.placement.constructor-return]]), the static case of `module_field_state` (`state_invalid_placement`); `module_effect_argument` ([[ref:effect.placement]]); `module_props`, `module_props_id`, `module_host` (always invalid in a module); `module_state_length` (`rune_invalid_arguments_length`); `module_rune_argument`, `module_rune_new` and `module_rune_invalid_name` (the keypath rules).
- Acceptances for given shapes: `module_state_declarator` (a `$state` call that is the whole initializer of a declarator of a variable declaration, at any depth, with at most one argument and no spread, is recorded with no diagnostic), `module_constructor_state` and the non-static case of `module_field_state` ([[ref:state.placement.valid]]), `module_effect_statement`.
- `moduleRuneDiags_sound` and `module_shadowed` follow from the definition of `moduleRuneDiags` (a filter of the sites): every diagnostic comes from a site whose name is a base rune name and that resolves to no declaration, and a span at which every site resolves has no diagnostic ([[ref:state.rune.shadowed]]). They restate the definition; their content is the link to the scope analysis of [[ref:sec-annex-d-static-modrunes-walk]].
- Helpers: `ofName_*` and `baseNames_*` (by `decide`), `no_spread`, `mem_listPos`, `modKeypath_span`, the `SOcc.*` steps, the `*_eq` decomposition lemmas and the code lemmas `stateLike_call_invalid`, `state_call_ok`, `effect_call_ok`, `effect_call_invalid`, `props_call_invalid`, `propsId_call_invalid`, `host_call_invalid`, `state_call_length`, which compute the rules for one parent.

### Theorems: the scope analysis {#sec-annex-d-static-modrunes-walk}

`sw_walk` (with `swList_sim`, `swStmts_sim`, `swDecls_sim`, by mutual structural recursion over `Es`) proves that `sw` and `walk` read the same identifiers as references in the same scopes: for a node read by `sw` in a mode and by `walk` in a mode that is a binding pattern exactly when the first is, in contexts with the same scope chain, every site of `sw` has a reference of `walk` with the same name, span and scope chain. Hence:

```lean
theorem siteRefs_walk (roots : List Es) :
    ∀ r ∈ siteRefs roots, SimRef r (analyze roots)
theorem moduleRuneDiags_walk (roots : List Es) (d : Diagnostic) (hd : d ∈ moduleRuneDiags roots) :
    ∃ x ∈ refs (analyze roots), x.sp = d.span ∧ Rune.baseNames.contains x.name = true ∧
      resolveIn (decls (analyze roots)) x.ctx.chain x.name = none
```

and `isModRuneRef_walk`: a site is a rune reference exactly when the reference of `analyze` at that identifier has a base rune name and resolves to no declaration. Rune resolution ([[ref:sec-rune-references]], [[ref:state.rune.shadowed]]) is therefore that of the existing scope analysis of [[ref:sec-annex-d-static-es]], whose structural theorems apply to it. The converse is not proved: the references of `analyze` that are not sites are the local names of export specifiers (`export { a }`), which `sw` does not read, and the identifiers of declarations.

### Theorems: the parents are those of the syntax tree {#sec-annex-d-static-modrunes-parent}

`TOcc roots e anc` says that the node `e` occurs in the module with the ancestors `anc` (parent first); it is defined from the children of each node only (`children`), independently of `sw`. IsValidStateRunePlacement is stated on it as the algorithm reads the tree (`ValidStatePlacement call anc`: step 2, the initializer of a `VariableDeclarator`; step 3, the value of a class field that is neither static nor computed; step 4, the right operand of an assignment `=` whose left operand is a member of `this` with a valid key (`ThisMemberTarget`, `ValidKey`), where the assignment is the expression of an `ExpressionStatement` that is an element of the body of the function of a `MethodDefinition` of kind `"constructor"` (`CtorBodyStmt`); false otherwise).

The invariant `PosInv roots p` says that the node of a position occurs in the tree, that the steps of the position are the member accesses and calls from the node outward to an outermost expression `x` (`ChainOK`), and that the parent marker describes the ancestors of `x` (`ParInv`: for example `assignment "=" tm vk true` says that the parent of `x` is an assignment whose right operand is `x` and whose own parent is an expression statement of a constructor body). It holds at every reached position:

```lean
theorem SOcc.inv {roots : List Es} {p : Pos} (h : SOcc roots p) : PosInv roots p
```

by induction over `SOcc` (`kid_inv`: each case of `Pos.kids`). From it, the acceptance theorems, for any module, at any depth, for every call that the walk reaches and whose name the module does not declare:

```lean
theorem module_state_accepted ... (h : SOcc roots ⟨m, st, par, c, .call f args o sp⟩) (hm : m ≠ .decl)
    (hf : StateCallee f n s) (hu : ∀ d ∈ decls (analyze roots), d.name ≠ n)
    (hno : diag .state_invalid_placement s ∉ moduleRuneDiags roots) :
    ∃ anc, TOcc roots (.call f args o sp) anc ∧ ValidStatePlacement (.call f args o sp) anc
```

for `$state`, `$state.raw`, `$derived` and `$derived.by` ([[ref:state.placement.invalid]], [[ref:derived.placement.invalid]], [[ref:state.placement.constructor-return]]); `module_effect_accepted` (an accepted `$effect(...)` is the expression of an `ExpressionStatement`, [[ref:effect.placement]]); `module_inspect_trace_accepted` (an accepted `$inspect.trace(...)` without spread arguments is the expression of the first statement of the block body of a function, [[ref:inspect.trace.early.placement]]). `module_constructor_operand` states the case that was wrong before `SParent.here` was introduced: `(this.x = $state(v)).y;` in a constructor is `state_invalid_placement`. The other theorems of the file are lemmas of the invariant (`here_*`, `inv_child`, `mem_*_iff`, `declPos_inv`, `nodeParent_inv`, `stmtNodeParent_inv`, `kid_inv`, `validMemberKey_spec`, `modValidState_valid`, `stateCall_codes`) and `ofName_*`, `baseNames_inspect` by `decide`.

Not proved: that the walk reaches every node of the tree (`TOcc` to `SOcc`); it skips the binding patterns of declarations (except their default values and computed keys), import declarations and export specifiers, which hold no call in an ECMAScript syntax tree, but no theorem states that. The rejections are proved for each kind of parent, not as the converse of the acceptance theorems: the converse would need that the parent marker determines the tree parent for every node, which fails for syntax trees where two children are equal terms (the spans of the reference parser make them distinct, but `Es` does not say so).

### Differential test {#sec-annex-d-static-modrunes-differential}

`node tools/lean-check-module-runes.js` runs `check-module-runes` over every `compile-error`, `compile-warning` and `compile` test whose only source file is `main.svelte.js` (syntax trees from acorn) and compares the codes of `ECode` and of the rune codes with the expectation of the test. When this clause was last updated, 680 tests (7 more are rejected by acorn) all agreed: 469 `compile-error`, 20 `compile-warning`, 191 `compile`. Of these, 481 are generated from this model ([[ref:sec-annex-d-static-modrunes-tests]]), so their agreement checks only the command; the independent evidence is the 199 other module tests, among which 20 expect `state_invalid_placement`, 5 `rune_invalid_arguments_length`, 3 `rune_renamed` and 3 `rune_invalid_name`. The only notes are the known extra codes of `state_field_duplicate` ([[ref:sec-annex-d-static-es-simplifications]], class rules).

### Generated tests {#sec-annex-d-static-modrunes-tests}

`node tools/gen-lean-static-int-tests.js --clean` writes `tests/suite/90-formal-static-int` from the model, and `node tools/check-lean-tests.js --only static-int` checks that it is up to date: 14 rune forms in 32 positions (statement, argument, operand, declarator, destructuring default, class field, static field, constructor assignment, constructor return, an assignment in a constructor that is parenthesized, the object of a member access, the callee of a call or an operand of a sequence, static block, nested function, arrow body, ...), and 37 other cases (optional calls, arguments, spreads, keypaths, shadowing, constructor keys that are computed literals of every kind and a template literal). A source text with one error code is a `compile-error` test, with more than one it is left out (4 cases), otherwise the test expects the model's warnings. Each test cites the requirements of its outcome: the placement requirement of the rune, the export requirements of `state_invalid_export` and `derived_invalid_export`, [[ref:state.warn.referenced-locally]] or [[ref:derived.referenced-locally]] for `state_referenced_locally`, and for the runes without a placement rule the requirement that accepts them ([[ref:state.snapshot.anywhere]], [[ref:effect.root]]) and their argument requirement. When this clause was last updated there were 481 tests (335 `compile-error`, 12 `compile-warning`, 134 `compile`); 472 pass against the reference implementation. The 9 failures: `state`, `state-raw`, `derived` and `derived-by` in a constructor `return this.x = ...` ([[ref:sec-annex-f-constructor-return]]); `console.log($effect)` ([[ref:sec-annex-f-rune-argument]]); and `state`, `state-raw`, `derived` and `derived-by` declared and read in a class static block, where the model warns `state_referenced_locally` and the reference implementation does not ([[ref:sec-annex-f-static-block-local]]). For `$state` and `$state.raw` the warning is required by [[ref:state.warn.referenced-locally]] ("a class static block [is] not [a function]"); [[ref:derived.referenced-locally]] did not say whether a class static block is a function and now says the same. All 9 are expected failures of the reference.

### Simplifications {#sec-annex-d-static-modrunes-simplifications}

- `Es` has no generator flag on functions, so `inspect_trace_generator` is not decided; `$inspect.trace` is decided only for its placement.
- `Es` does not say whether `await` occurs in the arguments, so `experimental_async` for `$derived(await ...)` in a module is not decided.
- `props_duplicate` is not decided in modules (`$props` is always invalid there).
- `SParent` carries markers (`stmt`, `ctorFn`, `declTarget`, `propOf`, `defaultOf`) that exist only to keep the recursion of `sw` structural; they are positions, not rules. `ParInv` says nothing about the markers that no rule of [[ref:sec-annex-d-static-modrunes-parent]] reads (`declTarget`, `propOf`, `defaultOf`, `bindableDefault`), and nothing about the declaration kind of `declInit`, which no placement rule of a module reads.
- `ValidStatePlacement` reads "computed" as "has a key expression" for a class field, and a computed `Literal` key of an assignment as the key `literal` (a string, numeric or BigInt literal) or the key `computed` with a literal as the property expression, as the converter of `tools/lean-check/es.js` builds them; the function of a `MethodDefinition` is taken to be its value, whatever its `FnKind` (ECMAScript makes it a `FunctionExpression`).
- The acceptance theorems and the invariant are about the positions that the walk reaches; that every call of the tree is reached is argued, not proved ([[ref:sec-annex-d-static-modrunes-parent]]). The rejection side is proved per kind of parent.
- The template of a component is not covered: components still use the oracle sites of `check` ([[ref:sec-annex-d-static-es]]). `check-module` (`moduleDiags`) and the front end `tools/lean-check/es.js` are unchanged; the rune codes are only in `check-module-runes`, which outputs the diagnostics of `check-module` followed by those of `moduleRuneDiags`.

## Rows 01, 02, 03 and Annex C {#sec-annex-d-static-rows}

This part of `SvelteStatic` decides `const_tag_invalid_reference`, which neither `check` nor `checkAll` decided ([[ref:sec-annex-d-static-codes-coverage]]), and connects the scope analysis over ECMAScript syntax trees ([[ref:sec-annex-d-static-es]]) to the theorems of `check`. Its subcommand is `svelte-model check-rows`.

### Files {#sec-annex-d-static-rows-files}

| File | Content |
|---|---|
| `SvelteStatic/RowsConstRef.lean` | [[ref:snippet.props.const-reference-async]] (`constRefSpans`), its statement on the template (`Violation`), and the lemmas that the content fragments of the walk are the contents of the element occurrences of the template (`visit_of_elemIn`, `elemIn_of_visit`) |
| `SvelteStatic/RowsEsAgree.lean` | the answers of the oracle derived by `check-es` for a covered fragment, and the theorems of `check` for `check-es` |
| `SvelteStatic/RowsCommand.lean` | the subcommand `check-rows`: the diagnostics of `check` followed by `const_tag_invalid_reference` |
| `SvelteStatic/AxiomsRows.lean` | the axiom audit: a `#guard_msgs` for each of the 35 theorems of the three files above |
| `tools/gen-lean-static-rows-tests.js`, `tests/suite/90-formal-static-rows` | the generated tests ([[ref:sec-annex-d-static-rows-tests]]) |

Every definition cites the clause ids or requirement ids it models.

### `const_tag_invalid_reference` {#sec-annex-d-static-rows-constref}

`constRefSpans` is empty without `experimental.async` ([[ref:snippet.props.const-reference]]). With it, for every fragment of the template that is the content of an element of a component form (a component, `svelte:component`, `svelte:self`) or of `svelte:boundary`, and for every snippet block that is a direct child of that content and is constrained (any snippet of a component element, `failed` and `pending` of `svelte:boundary`), it reports every reference of the component (`refOccs`, with the scope chains of `check`) inside the snippet block that resolves ([[ref:sec-resolvebinding]]) to a binding declared by a const tag or a declaration tag of the same content ([[ref:sec-snippets-children-const]]).

`Violation syn st c sp` states the element part of the rule without the walk: an element `e` occurs in the template (`ElemIn`, defined by the structure of the template only, [[ref:sec-annex-d-static-es-theorems]]), a snippet block `s` is a direct child of `e.children` and is constrained, and a node `n` of `e.children` is a const tag or a declaration tag and declares the binding `b`. The reference is still one of `check`: `r ∈ refOccs syn st c` lies in the span of `s`, resolves to `b` and has the span `sp`, and `refOccs` takes its fragment occurrences and their scope chains from `fragOccs`, which is built from the walk `fragVisits`. So `Violation` is not free of the walk; what does not depend on it is the choice of the element, of its content and of the snippet. The main theorem is both directions:

```lean
theorem constRefSpans_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (sp : Span) :
    sp ∈ constRefSpans syn st o c ↔ o.experimentalAsync = true ∧ Violation syn st c sp
```

with `constRefSpans_sync` (nothing is reported without the option). Its content is `visit_of_elemIn` and `elemIn_of_visit` (by `visitNodes.induct`, over all the visit functions): a fragment that `fragVisits` lists is the content of an element exactly when that element occurs in the template, with the same form and children. The helpers are `elemIn_mono`, `visitNodes_sub`, `visitBranches_sub`, `fromElem_mono`, `mem_snippetsOf`, `mem_contentDecls` and `mem_visitConstRefs`.

### The scope analysis and `check` {#sec-annex-d-static-rows-es}

`check-es` runs `check` on the oracle that `deriveSyntax` and `deriveStatic` derive from the analysis of the groups. For a fragment that the table lists (`t.fragment? f = some e`) and that a group covers (`groupFor (analysed gs) e.span = some (g, A)`):

- `derive_fragment`, `derived_declarations`, `derived_references`, `derived_forAwait`: the answers of the derived oracle are those of the analysis `A` (`fragDeclarations`, `fragReferences`, `fragAwait`);
- `analysis_refOcc`: every reference `x` of the analysis inside a fragment of the instance script or of the template that does not resolve to a declaration of the fragment (`isFreeIn`) is a reference of the component on the derived oracle, in the scope chain of the fragment, and its binding is `resolve f.env x.name`;
- the theorems of `check` for `check-es`, which compose `check_assign_constant`, `check_assign_eachItem` and `check_forAwait` with `analysis_refOcc`:

```lean
theorem checkEs_assign_constant (gs : List Group) (t : SyntaxTable) (s : StaticTable)
    (o : CheckOptions) (c : Component) {f : FragOcc}
    (hf : f ∈ fragOccs (deriveStatic (analysed gs) t s).toJsStatic c)
    (hp : f.place ≠ .moduleScript) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : t.fragment? f.js = some e) (hg : groupFor (analysed gs) e.span = some (g, A))
    {x : Ref} (hx : x ∈ refs A) (hin : within f.js.span x.sp = true)
    (hfree : isFreeIn (decls A) f.js.span x = true) (hrole : x.role = .assign ∨ x.role = .update)
    {b : Binding} (hb : resolve f.env x.name = some b) (hc : Ctx.constantForm b.form = true) :
    diag .constant_assignment x.sp ∈ checkEs gs t s o c
```

  ([[ref:scope.assign.const]], [[ref:scope.assign.import]]); `checkEs_assign_eachItem` ([[ref:scope.assign.each-item]], in runes mode); `checkEs_forAwait` ([[ref:source.tla.for-await]]: an `Item.await` with `forAwait` of the analysis inside a top-level statement of the instance script and in none of its function bodies gives `experimental_async`). In `checkEs_assign_constant` and `checkEs_assign_eachItem` only `hx`, `hin`, `hfree` and `hrole` (the reference, that it is free in the fragment, its role) are facts of the analysis. `hb` resolves the name in the scope chain of `check`, whose template bindings are the names of the oracle table `bound` (`JsStatic.boundNames`, which `deriveStatic` does not replace); `hf` takes the fragment occurrence from the walk of `check` over that table; `he` says that the table lists the fragment (its kind and span; its answers are those of the analysis);
- `checkEs_assign_script_constant` ([[ref:scope.assign.const]] in the instance script): for a covered top-level statement `it` of the instance script, a reference of the analysis that is free in it and assigns or updates a name that a top-level declaration of the instance script declares with a constant form and that no top-level snippet declares, `check-es` reports `constant_assignment`. The binding is resolved from the component structure (`resolve_instance_declared`: the declarations of the instance script come before the implicit declarations of reactive statements in the instance frame), and the fragment occurrence is the statement itself (`itemOcc_mem`), so no hypothesis is an answer of the oracle tables about scopes or bindings; `he` still says that the table lists the statement;
- `scopeNumber_inj`: for two declarations of the analysis of one group, `scopeNumber` is the same exactly when the analysis puts them in the same scope ([[ref:scope.duplicate]]); with `mem_scopeList` and `mem_scopeList_foldl`. This is the numbering inside one group. `JsStatic.declScope` of the derived table adds an offset per group, filters the entries of the table and looks a declaration up by its span (`find?`); none of these steps is proved, so the theorem does not state that `JsStatic.declScope` identifies scopes.

The file also proves that the derived `==` of `Span`, `JsKind` and `ScopeId` is equality (`span_eq_of_beq` and the others) and declares the corresponding `LawfulBEq` instances, and `find?_map_keep` and `fragment?_some`. The instances are global: every module that imports `SvelteStatic` sees them. They are proved, not assumed, and the derived `==` of these types has no other lawful reading, so they change no statement.

### Generated tests {#sec-annex-d-static-rows-tests}

`node tools/gen-lean-static-rows-tests.js --clean` writes `tests/suite/90-formal-static-rows` (registered as `static-rows` in `tools/check-lean-tests.js`). The cases combine the element whose content declares (a component with a snippet prop, `svelte:boundary` with a `failed`, a `pending` or another snippet), the declaration (a const tag, a `const` or a `let` declaration tag), the place of the reference in the snippet (its body, an element, an if block, a parameter of the same name, a const tag of the snippet itself, a snippet prop of a component nested in the snippet), and `experimental.async`; also a snippet nested in an element and one nested in an if block of the content, and snippet props of `svelte:component` and of `svelte:self` (with a declaration tag, since a const tag may not be a direct child of `svelte:self`, [[ref:const.placement]]). The component and the JavaScript facts come from `tools/lean-check/convert.js`. One error code gives a `compile-error` test; otherwise a `compile` test without a warning list.

Each test cites the requirements of its outcome: [[ref:snippet.props.const-reference-async]] with `experimental.async`; without it, [[ref:snippet.props.const-reference]] for component elements, [[ref:snippet.props.boundary-const-reference]] for `failed` and `pending`, and [[ref:snippet.scope.closure]] and [[ref:scope.fragment]] for other snippets of the content. When the name is a parameter or a const tag of the snippet itself, the reference never denotes the binding of the content, and the tests cite [[ref:scope.snippet]], [[ref:scope.shadowing]] and [[ref:scope.resolution]] (and, with `experimental.async` and a constrained snippet, [[ref:snippet.props.const-reference-async]], which allows declarations inside the snippet).

Not generated: a reference from a snippet prop of a component nested inside the body of a constrained snippet, with `experimental.async`. The model rejects it, since the reference lies in the constrained snippet and resolves to the binding of the content; the reference implementation accepts it, because its check stops at the first component on the path, and rendering then throws a `ReferenceError` (`x is not defined`, server rendering with Svelte 5.59.2; in the client output of the `failed` variant the reference has no binding either). [[ref:snippet.props.const-reference-async]] now leaves this case implementation-defined ([[ref:sec-annex-e-10-template-tags]], [[ref:sec-annex-f-unclear]]), so no test asserts it. The cases without `experimental.async` and with the unconstrained `other` snippet are generated.

When this clause was last updated there were 143 tests (29 `compile-error`, 114 `compile`); 141 pass against the reference implementation (Svelte 5.59.2). The 2 that fail are rejected by the reference implementation, which reports `const_tag_invalid_reference` for every snippet in the content of a component, at any depth outside a nested component, where [[ref:snippet.props.const-reference-async]] allows snippets nested in an element or a block:

- `const-ref-component-nested-element-async`: a snippet nested in an element of the content ([[ref:sec-annex-f-snippet-const-async]]; the same case as `10-template-tags/snippet-prop-const-reference-async-nested`);
- `const-ref-component-nested-block-async`: a snippet nested in an if block of the content.

Both are expected failures of [[ref:sec-annex-f-snippet-const-async]], whose text said the opposite (that the nested case is accepted) until this model and these tests corrected it.

With the abstract syntax of `check-rows` on the 4,183 `compile` and `compile-error` tests of the suite outside `90-formal-static-rows` whose `main.svelte` `convert.js` accepts (89 with `experimental.async`), the model reports `const_tag_invalid_reference` exactly for the 3 tests that expect it (one of them, `10-template-tags/snippet-prop-const-reference-async`, has a second component file, which `check-rows` does not read). The main differential test ([[ref:sec-annex-d-static-differential]]) runs `check`, not `check-rows`, so its agreement on the generated tests in its subset says nothing about `const_tag_invalid_reference`.

### Simplifications and not proved {#sec-annex-d-static-rows-simplifications}

- `const_tag_invalid_reference` is decided by `check-rows`, not by `check` or `checkAll`, whose list of codes (`Code`, `XCode`) is unchanged; `tools/lean-check-diff.js` does not run `check-rows`. The bindings of const tags and declaration tags are those of `nodeDecls` (the bound names of the oracle `JsStatic.boundNames`).
- `Violation` states the element, the content and the snippet without the walk, but the references and their bindings are those of `check` (`refOccs`, over the fragment occurrences and scope chains of the walk).
- The model rejects a reference from a snippet prop of a component nested inside a constrained snippet, one of the two behaviors that [[ref:snippet.props.const-reference-async]] allows (implementation-defined); no generated test asserts it ([[ref:sec-annex-d-static-rows-tests]]).
- The theorems of the scope analysis are about the analysis `A` of a group (its items), not directly about the syntax trees; the structural theorems of [[ref:sec-annex-d-static-es-theorems]] link the items to the trees. In `checkEs_assign_constant`, `checkEs_assign_eachItem` and `checkEs_forAwait`, the fragment occurrence and the binding come from the walk and the scope chains of `check` over the oracle table `bound`; only `checkEs_assign_script_constant` resolves the binding from the component structure. `scopeNumber_inj` is about the numbering of one group, not about `JsStatic.declScope`. Not proved: that each answer of the analysis equals the answer of `convert.js` (the agreement of the two implementations is tested), the theorems of `check` other than these for `check-es`, the case of imports and of template bindings without the table `bound`, and the case of fragments of the module script (whose scope chain `refOccs` extends with the module-visible snippets).
- Still not decided by the model: `legacy_component_creation` (the syntax trees `Es` record neither the keys of object literals nor which import is a default import), and the runtime errors and warnings of Annex C, which are not catalogued against the models that raise them. `unterminated_string_constant` and `element_invalid_closing_tag_autoclosed` are decided by `syntaxErrorFull` and `syntaxErrorInt` of `SvelteSyntax` (bracket matching and `refineAuto`, [[ref:sec-annex-d-syntax-errors-full]]), which `ast-full` and `ast-int` use, but not by `syntaxError`, which `ast` and so the front end of the differential test use.

## The unified check {#sec-annex-d-static-unified}

The unified check decides every compile code of Annex C that `SvelteStatic` decides, for a component and for a Svelte module: the codes of `check`, `checkAll`, the rules over ECMAScript syntax trees, `const_tag_invalid_reference`, the accessibility warnings, and the codes that no earlier part decided (`legacy_component_creation`, `inspect_trace_generator`, `experimental_async` for `$derived(await ...)` in a module, `constant_assignment` in a module, the compile options of a module compilation, and `tag_invalid_name` for names that the grammar accepts). The static oracle is the one derived from the scope analysis of the syntax trees ([[ref:sec-annex-d-static-rows-es]]). For a component, `earlyUnified` composes it with the grammar: the source text, `constructFull`, then `checkUnifiedFull`, or the code of `syntaxErrorInt` ([[ref:sec-annex-d-syntax-errors-int]]).

### Files {#sec-annex-d-static-unified-files}

- `SvelteStatic/UnifiedTree.lean`: the children of a node of `Es`, the subterm relation `Sub` and the preorder list `nodes`.
- `SvelteStatic/UnifiedCodes.lean`: the codes of the unified check (`UCode`, with the new codes `NCode`) and their severities.
- `SvelteStatic/UnifiedModule.lean`: the side table (generator functions, keys of object literals, default import specifiers, Unicode properties of the code points of tag names), [[ref:inspect.trace.early.generator]], [[ref:async.enable.required-derived]] and [[ref:legacy.api.creation-warning]] in a module, and `checkModuleU`.
- `SvelteStatic/Unified.lean`: [[ref:legacy.api.creation-warning]] in a component and `checkUnified`.
- `SvelteStatic/UnifiedNames.lean`: IsValidElementName and IsComponentName, each as an executable reading and as an independent proposition ([[ref:markup.name.invalid]]).
- `SvelteStatic/UnifiedFull.lean`: ValidateCompileOptions with the module schema, `constant_assignment` in a module, `checkModuleFull` and `checkUnifiedFull`.
- `SvelteStatic/UnifiedScopes.lean`: the scope numbers of the derived oracle across groups.
- `SvelteStatic/UnifiedWF.lean`: the well-formedness of the syntax trees (`TreesWF`), the declarations of the analysis as name occurrences of the trees, and `declaration_duplicate` from facts of the analysis.
- `SvelteStatic/UnifiedEarly.lean`: `earlyUnified`, the early phase of a source text with `checkUnifiedFull`.
- `SvelteStatic/UnifiedCommand.lean`: `svelte-model check-unified` (`checkUnifiedFull`, and `treesWF` of its input) and `check-module-unified` (`checkModuleFull`). `SvelteStatic/AxiomsUnified.lean` audits the axioms of every theorem of these files.
- `tools/lean-check/unified.js` (side table, declaration oracle, comments before a parenthesized expression), `tools/lean-check/unified-run.js` (the pipeline), `tools/lean-check-unified.js` (differential test), `tools/gen-lean-static-unified-tests.js` (generated tests).

### Theorems {#sec-annex-d-static-unified-theorems}

The theorems that state properties of the model beyond its definition:

- Tag names ([[ref:markup.name.invalid]], [[ref:sec-isvalidelementname]], [[ref:sec-iscomponentname]]). `ValidName` and `ComponentName` state the regular expressions of the two clauses with explicit decompositions of the name (`l = p ++ ':' :: q`, `l = c :: p ++ '.' :: g₁ ++ ...`), independently of the executable readings `validName` and `componentName` (which splits the name with `List.splitOn`); `validName_iff` and `componentName_iff` prove them equivalent. `checkUnifiedFull_tagInvalid` then characterizes the code by the elements of the template:

  ```lean
  theorem componentName_iff (u : UniOracle) (l : List Char) :
      componentName u l = true ↔ ComponentName u l

  theorem checkUnifiedFull_tagInvalid (u : UInput) (c : Component) (sp : Span) :
      (⟨.new .tag_invalid_name, sp⟩ : UDiag) ∈ checkUnifiedFull u c ↔
        ∃ v ∈ (u.ctx c).visits, ∃ e, Node.element e ∈ v.nodes ∧ e.span = sp ∧
          ¬ ValidName e.name.toList ∧ ¬ ComponentName u.side.uni e.name.toList
  ```

  `earlyUnified_tagInvalid` carries it to the source text: for a source text that the grammar matches, the early phase constructs the component and reports `tag_invalid_name` exactly at those elements.
- The scope analysis and `check` ([[ref:scope.duplicate]], [[ref:sec-scope-tree]] item 4). `walk_declSpans` proves, by induction over the walk, that the spans of the declarations of the analysis are a sublist of the name occurrences of the trees. From `TreesWF` (the name occurrences of all the trees have distinct spans, and those of a group lie inside its span, a property of the trees alone) `spansNameScopes_of_wf` derives the hypothesis `SpansNameScopes` of `derived_declScope_iff`, and `checkUnified_duplicate_of_analysis` gives `declaration_duplicate` from facts of the analysis only:

  ```lean
  theorem derivedNumber_eq_iff (gs : List (Group × List Item)) {i j : Nat} (hi : i < gs.length)
      (hj : j < gs.length) {d₁ d₂ : Decl} (h₁ : d₁ ∈ decls gs[i].2) (h₂ : d₂ ∈ decls gs[j].2) :
      derivedNumber gs i gs[i].2 d₁ = derivedNumber gs j gs[j].2 d₂ ↔ i = j ∧ d₁.scope = d₂.scope

  theorem spansNameScopes_of_wf (gs : List Group) (s : StaticTable) (h : TreesWF gs) :
      SpansNameScopes (analysed gs) s

  theorem checkUnified_duplicate_of_analysis (u : UInput) (c : Component)
      (hcr : (XCtx.mk (u.ctx c) u.codes u.compileOptions).isCustomRenderer = false)
      (hwf : TreesWF (toGroups u.groups))
      {f : FragOcc} (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c)
      (hr : (f.role == .pattern) = false) {e : FragmentEntry} {g : Group} {A : List Item}
      (he : u.syntax.fragment? f.js = some e)
      (hg : groupFor (analysed (toGroups u.groups)) e.span = some (g, A))
      {L₁ L₂ : List Decl} {d₁ d₂ : Decl} (hA : decls A = L₁ ++ d₂ :: L₂) (h₁ : d₁ ∈ L₁)
      (hin₁ : within f.js.span d₁.sp = true) (hin₂ : within f.js.span d₂.sp = true)
      (hn : d₁.name = d₂.name) (hsc : d₁.scope = d₂.scope)
      (hv₁ : d₁.form ≠ .var_) (hv₂ : d₂.form ≠ .var_)
      (hp₁ : 0 < declDepthIn f.js.span d₁.ctx) (hp₂ : 0 < declDepthIn f.js.span d₂.ctx) :
      UDiag.ofBase (diag .declaration_duplicate d₂.sp) ∈ checkUnified u c
  ```

  `check-unified` evaluates `treesWF` (`TreesWF` by `decide`) on every input, so the differential test checks the hypothesis.
- `constant_assignment` in a module ([[ref:scope.assign.const]], [[ref:scope.assign.import]], [[ref:sec-resolvebinding]]): `moduleConst_innermost`, through `resolveIn_innermost`, proves that the binding of every reported assignment is a `const` or import declaration of the name on the scope chain of the assignment and that no nearer scope declares the name.
- Compile options of a module compilation ([[ref:sec-validatecompileoptions]] step 3.b): `validateModule_componentOnly` proves that replacing the value of every option whose row is not marked "Module" (removed and unknown names included) by any value does not change the result.
- `legacy_component_creation` in a component ([[ref:legacy.api.creation-warning]], [[ref:sec-resolvebinding]]): `componentCreation_of_analysis` reports a `new` expression from a reference of the scope analysis that is free in its fragment and resolves in the scope chain of the fragment to the default import of a `.svelte` module.
- The traversal: `mem_nodes_iff` (`x ∈ nodes e ↔ Sub x e`), on which the characterizations of the module rules rest.

The other theorems of these files characterize a code by unfolding its filter or fold (`moduleConst_iff`, `moduleCreation_iff`, `componentCreation_iff`, `traceGen_iff`, `checkModuleU_*`, `checkUnified_creation_iff`, `checkUnified_constRef_iff`, `checkUnifiedFull_keeps`, `checkUnified_no_tagInvalid`, `checkModuleFull_options_error`, `checkModuleFull_errors`, `validateModule_ok`, `validateModule_unrecognised`, whose hypotheses are the lists that the definition tests), carry a theorem of an earlier part to the unified check (`checkUnified_check_errors`, `checkUnified_assign_constant`, `checkUnified_assign_script_constant`, `checkUnified_es_errors`, `checkUnified_a11y`, `checkUnified_duplicate`, `checkUnified_duplicate_wf`), compose the grammar with the check (`earlyUnified_syntaxError_iff`, `earlyUnified_checked`), or are lemmas; `UDiag.ofX_ofBase` and `deriveStatic_scopes` hold by `rfl`. They are not counted as formalization of a requirement.

### Differential test {#sec-annex-d-static-unified-differential}

`node tools/lean-check-unified.js` runs every `compile`, `compile-warning` and `compile-error` test whose entry is `main.svelte` or `main.svelte.js` and that is not of the reference level, and compares every code but `css_unused_selector`. A Svelte module gets the compile options that the harness passes to `compileModule` (`filename`, `generate`, `dev`, and `experimental` and `rootDir` when truthy). On the independent tests, 3273 of 3275 agree; the generated `90-formal-*` tests, which come from the Lean models and so agree partly by construction, agree in all 3752 cases. The two disagreements are codes of the syntax classifier ([[ref:sec-annex-d-syntax-errors-int]]): `01-source/ts-lang-mismatched-quotes` (`unexpected_eof` for `js_parse_error`) and `17-styling/syntax-comment-inside-selector` (`expected_token` for `css_expected_identifier`). Outside the agreement, the tool reports:

- for the 468 tests that list no warnings, the warnings of the model compared with those of the reference compiler: 467 agree; in the other, `03-scoping/assign-allowed-global-and-snippet`, the reference emits `non_reactive_update` for a reassigned snippet declared at the top level of the template, which [[ref:state.warn.non-reactive-update]] now leaves implementation-defined (Annex E, [[ref:sec-annex-f-unclear]]);
- 49 `compile-error` tests in which the model reports other error codes besides the expected one (the reference reports only the first error);
- 349 components (343 `compile-error`, 6 `compile`) whose JavaScript facts are empty because the reference parser rejects the source text, so that the facts the model receives depend on that parser;
- `TreesWF` holds for every component.

### Generated tests {#sec-annex-d-static-unified-tests}

`node tools/gen-lean-static-unified-tests.js --clean` writes `tests/suite/90-formal-static-unified` (registered as `static-unified` in `tools/check-lean-tests.js`): tag names at the edges of the ranges of IsValidElementName and of `Lu`, `ID_Start` and the dotted form of IsComponentName; creation of components with `new` in components and modules; `$inspect.trace()` in generator functions; `$derived(await ...)` in modules; assignments to `const` and import bindings in modules; and the module options `experimental` and `rootDir`. It writes 78 tests (31 `compile`, 36 `compile-error`, 11 `compile-warning`), all of which pass against the reference implementation. A `compile` test asserts that there is no warning (`warnings: []`), and every test cites the requirement of each code it expects. Not generated: the cases that Annex E leaves implementation-defined. `import { default as App }` is generated as a case without the warning, and `{ [target]: ... }` as a case with it: [[ref:legacy.api.creation-warning]] was ambiguous about both, and now says that the default import is an ImportedDefaultBinding and that the computed property name `[target]` is the key `target`, as the reference implementation reads them.

### Simplifications and not proved {#sec-annex-d-static-unified-simplifications}

- ECMAScript syntax and Unicode properties are oracles: the trees `Es` and the side table come from the reference parser (components) and acorn (modules); the properties `ID_Start`, `ID_Continue` and `Lu` of the code points outside ASCII come from the side table. The comments that precede a parenthesized expression ([[ref:markup.ignore.script]]) are added to `JsStatic.ignores` by `tools/lean-check/unified.js` (`parenIgnores`), a second oracle beside `tools/lean-check/codes.js`; which node a JavaScript `svelte-ignore` comment precedes remains an oracle answer.
- The side table records a property key as the identifier `target` when it is written `target` or `[target]` (`PropKey.ident`), and the default imports as ImportedDefaultBindings (`import App from`), as [[ref:legacy.api.creation-warning]] says.
- `checkUnifiedFull` reports every error it finds; the reference reports the first one. `tag_invalid_name` is checked on the tree that the grammar built, so a source text whose grammar fails after an invalid tag name reports the syntax error, not `tag_invalid_name`.
- `earlyUnified` is evaluated only as the composition of the commands `ast-int` and `check-unified`; `ast-int` builds the component with the fragments of `tools/lean-check/convert.js` before they are re-keyed to the Lean abstract syntax, while `earlyUnified` uses the re-keyed table for the top-level statements.
- `TreesWF` is a hypothesis about the trees of the oracle (checked on every input of the differential test, not proved for the parser). The answers of the analysis are tested, not proved, to agree with the oracle tables of `convert.js` ([[ref:sec-annex-d-static-es]]).
- In a module, `constant_assignment` is not reported inside rest elements, destructuring defaults and the heads of `for`-`in` and `for`-`of` statements (implementation-defined, [[ref:sec-assignments]]), as the reference does.
- Not part of the unified check: the runtime errors and warnings of Annex C, the effect of compile options on the output, the component module and Svelte modules at run time, and the place of the removed options in step 3 of ValidateCompileOptions for a component ([[ref:sec-annex-d-static-codes-simplifications]]).
