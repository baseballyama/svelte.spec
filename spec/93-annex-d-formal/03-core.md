---
id: sec-annex-d-core
title: Lean models of the language
---

Besides the reactivity model of [[ref:sec-annex-d-lean]], the Lean project in `formal/lean` holds models of the language itself: its syntax, its static semantics, and its runtime semantics on the client and on the server. They are built as separate libraries on a shared library, `SvelteCore`, which fixes what they have in common: positions in the source text, the abstract syntax of components, and the way JavaScript enters the models. This clause describes the layout and `SvelteCore`. Like the rest of this annex it is informative and adds no requirement.

## Layout {#sec-annex-d-core-layout}

| Library | Content | Command |
|---|---|---|
| `SvelteReactivity` | the reactivity model and its proofs ([[ref:sec-annex-d-lean]]) | |
| `SvelteCore` | source positions, JavaScript fragments and oracles, the abstract syntax of components (this clause) | |
| `SvelteSyntax` | the grammar of components and Match, with parse trees, preprocessing, the construction of the abstract syntax `Component` from a source text and the codes of syntax errors ([[ref:sec-annex-d-syntax]]) | `parse`, `ast` |
| `SvelteStatic` | the static semantics: scoping, mode determination, early errors and warnings, with proofs ([[ref:sec-annex-d-static]]) | `check` |
| `SvelteRender` | the runtime semantics on the client, with proofs ([[ref:sec-annex-d-render]]) | `render` |
| `SvelteSSR` | server rendering and hydration, with proofs ([[ref:sec-annex-d-ssr]]) | `ssr`, `hydrate` |
| `SvelteAsync` | asynchronous reactivity ([[ref:sec-async]]): batches and their views, async expressions, commits, `$effect.pending()` and `fork()`, with proofs ([[ref:sec-annex-d-async]]) | `async` |
| `SvelteStyle` | selector matching, the selector analysis and pruning, and effective selectors of style sheets ([[ref:sec-styling]]), with proofs ([[ref:sec-annex-d-style]]) | `css` |
| `SvelteStdlib` | the standard library ([[ref:sec-stdlib-reactivity]], [[ref:sec-stdlib-motion]]): SvelteMap, SvelteSet, SvelteDate, createSubscriber, stores, easing, Tween, Spring, with proofs ([[ref:sec-annex-d-stdlib]]) | `store`, `map`, `date`, `easing`, `tween`, `spring` |
| `SvelteLegacy` | legacy mode ([[ref:sec-annex-b-legacy]]): reactive statements and their order, legacy state, props, `on:` directives, component events and slots ([[ref:sec-annex-d-legacy]]) | `legacy-reactive`, `legacy-on` |
| `SvelteElements` | custom renderers ([[ref:sec-custom-renderers]]) and custom element hosts ([[ref:sec-custom-elements]]) ([[ref:sec-annex-d-elements]]) | `elements` |
| `svelte-model` (executable, `Main.lean`) | the command-line front end of the libraries ([[ref:sec-annex-d-core-executable]]) | |

Each library is a `lean_lib` of `formal/lean/lakefile.toml` with a root file of the same name, and all of them, with the executable, are default targets, so `lake build --wfail` checks them all, and the `lean` job of the CI workflow with it. `SvelteCore` and the other language libraries do not depend on `SvelteReactivity`, except `SvelteRender`, whose template effects are effects of that model ([[ref:sec-annex-d-render-reactive]]), `SvelteSSR` through `SvelteRender`, and `SvelteAsync`, which takes its programs and the values of deriveds from it ([[ref:sec-annex-d-async]]). `SvelteStatic` imports `SvelteSyntax`, and `SvelteSSR` imports `SvelteRender`. Every library that states theorems has an axiom audit (`Axioms.lean`) in the form described in [[ref:sec-annex-d-lean-checking]], with a `#guard_msgs` for each main theorem (`tools/lean-theorems.lean` checks every theorem, [[ref:sec-annex-d-checking]]), and every definition cites, in its documentation comment, the clause ids of what it models.

## JavaScript {#sec-annex-d-core-javascript}

JavaScript is not formalized. Every piece of JavaScript in a component, the match of an external nonterminal ([[ref:sec-external-nonterminals]]), is a **fragment** (`Js`): its kind (expression, pattern, parameter list, declaration, statement or program), its span and its text. What the specification asks about JavaScript is answered by two **oracles**, structures that the models take as arguments. They are parameters, never axioms: a theorem about a model holds for every oracle, or for every oracle that satisfies hypotheses the theorem states.

The **syntax oracle** (`JsSyntax`) has:

- `external`: the match of each external nonterminal at each position of the source text, or its failure ([[ref:sec-external-nonterminals-conventions]]);
- `shape`: the outermost form of an expression fragment, one level deep, with its parts as fragments (`ExprShape`: identifier, literal, template literal, parenthesized expression, TypeScript wrapper, sequence, member expression, call, optional chain, spread element, function, object literal, array literal, assignment, `await`, or another form). This is what GetRuneName ([[ref:sec-getrunename]]), the rules on sequence expressions ([[ref:attr.sequence-expression]]), the render tag ([[ref:sec-render-tag-syntax]]), the debug tag ([[ref:sec-debug-tag-syntax]]), `bind:` with TypeScript erasure ([[ref:sec-typescript-erasure]]), StaticOptionValue ([[ref:sec-staticoptionvalue]]) and ReadCustomElementOption ([[ref:sec-readcustomelementoption]]) inspect;
- `declarations`: the bindings that a fragment declares, with their declaration forms and their depths in function bodies ([[ref:sec-scope-tree]], [[ref:sec-functiondepth]], [[ref:sec-checkdeclaredname]]);
- `references`: the free references of a fragment, with their role (read, assignment, update, or the root of a mutated member expression, [[ref:sec-assignednames]]) and their depth;
- `topLevelAwait`: ContainsTopLevelAwait ([[ref:sec-containstoplevelawait]]);
- `topLevel`: the top-level statements of a script ([[ref:sec-script-content]]).

The **runtime oracle** (`JsOracle V H`) has an abstract type `V` of ECMAScript values and an abstract heap `H`. It gives the constants and conversions (undefined, null, Booleans, strings, numbers, the well-known intrinsics), the pure tests of ECMA-262 (Type, ToBoolean, IsStrictlyEqual, SameValue, SameValueZero, IsCallable, IsArray), and the operations that can run user code or throw: Evaluate of an expression fragment, evaluation of a statement fragment, the value of a function or class declaration, BindingInitialization of a pattern and of a parameter list, Call, GetV, Set, ToString, CreateListFromArrayLike and EnumerableOwnProperties. These are generic in the monad of the model, which can throw a value (the `?` of [[ref:sec-algorithm-completions]]), and see the model only through a **host** (`JsHost`): the resolution of a free reference to a binding location chosen by the model ([[ref:sec-resolvebinding]]), the read and the assignment of a location, global references ([[ref:scope.global]]), property access and calls on host objects (DOM nodes, events, state proxies, the functions of the `svelte` modules), and the heap. Because the reads and writes of bindings go through the host, the model decides what a read of a reactive binding does (Get, [[ref:sec-get]]) and what a write does (Set, [[ref:sec-set]]); a function value that the oracle creates refers to the bindings it closes over by location, so a later call reaches the same bindings through the model.

The executable cannot parse JavaScript. It receives the syntax oracle as a table (`SyntaxTable`): the matches of the external nonterminals at the positions where they are tried, and the facts of each fragment, computed outside the model by an ECMAScript parser.

## Abstract syntax {#sec-annex-d-core-syntax}

The abstract syntax follows the prose that the clauses give after their grammar blocks ([[ref:sec-grammar-notation-abstract-syntax]]). Every node records its span, in code points of the source text after the removal of a leading U+FEFF ([[ref:sec-preprocesscomponentsource]]), and the component records the source text, so that early errors that depend on the exact text (for example white space after `{`, [[ref:sec-blocks-syntax]]) can be stated on the abstract syntax.

| Specification | Lean (`SvelteCore`) |
|---|---|
| component: scripts, style sheets, `<svelte:options>`, template ([[ref:sec-component-structure]]) | `Component` |
| Svelte module ([[ref:sec-svelte-modules]]) | `Module` |
| top-level `script` element, its static attributes, its content ([[ref:sec-script-element]]) | `Script`, `StaticAttribute` |
| top-level statements: variable, function and class declarations, imports, exports, labeled statements ([[ref:sec-scope-tree]], [[ref:sec-instanceexports]], [[ref:sec-unmarked-legacy]]) | `TopLevelItem`, `Declarator`, `ImportSpecifier`, `ExportSpecifier` |
| runes ([[ref:sec-rune-names]]) | `Rune` |
| top-level `style` element ([[ref:sec-style-element]]) and the abstract syntax of style sheets ([[ref:sec-style-sheet-abstract-syntax]]) | `Style`, `StyleSheet`, `CssNode`, `CssRule`, `CssAtRule`, `CssDeclaration`, `CssSelectorList`, `CssComplexSelector`, `CssRelativeSelector`, `CssSimpleSelector` |
| fragment and node ([[ref:sec-fragments]]) | `Fragment` (a list of `Node`) |
| text, comment, expression tag ([[ref:sec-text]], [[ref:sec-comments]], [[ref:sec-expression-tag]]) | `Text`, `Comment`, `ExpressionTag` |
| element, its kind, how it ends ([[ref:sec-elements]], [[ref:sec-component-elements]], [[ref:sec-special-elements-syntax]], [[ref:sec-svelte-options]]) | `Element`, `ElementForm`, `SpecialKind`, `ElementEnd` |
| attributes, values, chunks, spread attributes, attach tags ([[ref:sec-attributes]], [[ref:sec-attach-tag]]) | `AttrItem`, `Attribute`, `AttrValue`, `Chunk`, `Quote` |
| directives ([[ref:sec-bind-directive]], [[ref:sec-class-directive]], [[ref:sec-style-directive]], [[ref:sec-use-directive]], [[ref:sec-transition-directive]], [[ref:sec-animate-directive]], Annex B) | `Directive`, `DirectiveKind` |
| if, each, await, key and snippet blocks ([[ref:sec-control-flow]], [[ref:sec-snippet-block]]) | `IfBlock`, `IfBranch`, `EachBlock`, `AwaitBlock`, `AwaitClause`, `KeyBlock`, `SnippetBlock` |
| special tags ([[ref:sec-special-tags]]) | `HtmlTag`, `RenderTag`, `ConstTag`, `DebugTag`, `DeclarationTag` |

All these types have a JSON form (derived `ToJson` and `FromJson`), which is the format of the executable; `SvelteCore/Examples.lean` checks at build time that a component and a syntax table survive a round trip through it.

## The executable {#sec-annex-d-core-executable}

`svelte-model` is built with the libraries (`.lake/build/bin/svelte-model`). Each library contributes a list of commands (`commands`, of type `SvelteCore.Command`); the executable dispatches on its first argument, reads one JSON value on standard input and writes one JSON value on standard output.

```sh
svelte-model commands               # the commands, as JSON
svelte-model parse < input.json     # run a command
```

The exit status is 0 on success, 1 when the input is not JSON or the command reports an error (the output is then an object with a field `error`), 2 for an unknown command, and 3 for a planned command that no library provides yet. The planned commands are `parse` (`SvelteSyntax`), `check` (`SvelteStatic`), `render` (`SvelteRender`), `ssr` and `hydrate` (`SvelteSSR`), and `css` (`SvelteStyle`). The input and output of each command are defined by the library that provides it.

## Theorems {#sec-annex-d-core-theorems}

`SvelteCore/Theorems.lean` proves properties of the few functions that `SvelteCore` defines:

- `Rune.ofName?_name`: the rune names are pairwise distinct, so GetRuneName identifies the rune from its name ([[ref:sec-rune-names]], [[ref:sec-getrunename]]).
- `AttrValue.singleExpression?_quoted`: a value written `"{e}"` or `'{e}'` has the same expression as `{e}` ([[ref:bind.syntax.quoted]], [[ref:use.syntax]], [[ref:class.syntax]], [[ref:sec-transition-directive-syntax]], [[ref:sec-event-attributes-syntax]]).
- `AttrValue.singleExpression?_text`: a value that begins with text has no expression value ([[ref:sec-event-attributes-syntax]]).
- `AttrValue.singleExpression?_iff`: a value has an expression value exactly when its list of texts and expression tags is a single expression tag (step 2 of [[ref:sec-staticoptionvalue]]).

## Simplifications {#sec-annex-d-core-simplifications}

- **JavaScript.** JavaScript and TypeScript are not formalized; everything about them comes from the oracles, and the theorems of the models say nothing about a particular JavaScript engine. A property that depends on JavaScript holds under the hypotheses on the oracle that the theorem states.
- **Scopes inside a fragment.** The syntax oracle reports only the free references of a fragment: ECMA-262 scope analysis inside a fragment (the scopes of [[ref:sec-scope-tree]] item 4 and 6) is the oracle's, and only the scopes that the template and the scripts create around fragments are modelled.
- **Expression forms.** `ExprShape` distinguishes only the forms that the specification inspects; every other form (conditional, binary, unary, `new`, class expressions, tagged templates, ...) is `other`.
- **Property keys.** Property keys of `get`, `set` and of host objects are strings; Symbol keys are not modelled.
- **Host objects.** The oracle and the model share host objects only as numbers (`ofHost`, `toHost?`); an operation of the oracle on a host object is delegated to the host.
- **Positions.** Positions are code point offsets, the unit of the grammar ([[ref:sec-external-nonterminals-conventions]]); the UTF-16 offsets of the reference parser are not modelled.
- **Comments.** JavaScript comments between the items of a start tag ([[ref:attr.syntax.comments]]) and comments of style sheets have no node; a comment around an expression is part of its fragment as the external nonterminal matches it.
- **Classification.** The title and slot elements of ClassifyElement ([[ref:sec-classifyelement]]) depend on the ancestors of an element and are not distinguished by the syntax; they are regular elements of `ElementForm`.
- **Syntax tables.** A syntax oracle given as a table answers only what the table lists: an external nonterminal fails at an unlisted position, and an unlisted fragment has no references, declarations or statements and the shape `other`. The table must therefore list every position at which the syntax model tries an external nonterminal.
