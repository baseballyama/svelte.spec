# Facet checklist: 03-scoping

One section per requirement of `spec/03-scoping`. Each line is a facet (positive, boundary, negative, mode, interaction, dynamic update, algorithm step) followed by the tests that cover it, or `n/a` with the reason. Test names are directories of this folder unless prefixed with another area. Tests marked (EF) are expected failures of the reference implementation (see `tests/adapters/reference.expected-failures.json`).

Mode conventions: runtime tests run in client, server and hydrate unless restricted; a test without runes syntax and without `runes` is compiled in legacy mode. Compile kinds compile for the client only (the harness compiles only the entry with `generate: 'client'`), so server/hydrate are n/a for every early error and warning.

## Scopes ([[sec-scopes]])

### scope.module-scope
- positive (script, template, module script): module-instance-template-visibility
- shared across instances (dynamic): per-instance-bindings
- assignment from the template (bind:this to a module let; renders the element's tagName so a null value fails): module-binding-bind-this (client, hydrate; bind:this is not set on the server)
- const of the module script assigned from the template: assign-module-const-from-instance
- negative: n/a (visibility has no error path)

### scope.instance-scope
- visible in instance script and template: module-instance-template-visibility
- not visible in the module script (resolves to a global): module-instance-template-visibility (`probe()` gives `undefined`)

### scope.instance-shadows-module
- runtime shadowing in script and template, module function still sees module binding: instance-shadows-module
- not a duplicate (compile, runes): instance-shadows-module-compile
- exception, variable vs module import: module-import-conflict, module-import-conflict-var, module-import-conflict-const-destructure
- exception, instance import vs module declaration: duplicate-import-across-scripts

### scope.import-hoisting
- instance import visible in module script: import-hoisting
- conflict with a module declaration (let, function declaration, import of the module script): duplicate-import-across-scripts, duplicate-import-across-scripts-function, duplicate-import-across-scripts-import
- module-script import used by a store subscription in the instance script: store-sub-module-and-import

### scope.class-expression
- name visible inside the body, shadows reactive state (EF): class-expression-name-scope
- name visible inside the body, shadows a plain instance binding of the same name: class-expression-name-shadows-plain-binding
- name not visible outside the class: class-expression-name-not-visible-outside
- `$` names: see scope.dollar.class-expression

### scope.fragment
- visible in fragment and nested fragments, not outside: fragment-scope
- sibling branches are different scopes: const-tags-sibling-branches
- nested each with shadowing `{@const}`, initial and after update: const-tag-nested-each-shadow
- snippet inside a component inside each sees the context, after the collection changes: snippet-in-component-sees-each-item

### scope.each
- collection and else outside, key and body inside: each-scope
- key evaluated in the each scope, observed through node identity on reorder: each-scope-key-identity
- else branch assigns the outer binding (dynamic): each-else-assigns-outer
- store subscription in the collection resolves outside (EF), in else: store-scoped-each-collection, store-scoped-each-else
- body declarations conflict with context/index: duplicate-each-context-body-const, duplicate-each-context-body-snippet, duplicate-each-context-body-declaration-tag
- item named like the collection (legacy bind): each-item-shadows-collection-bind-legacy

### scope.await
- then value only in then branch: await-scope-then, await-then-shadows-awaited
- catch error only in catch branch (EF on the client): await-scope-catch
- catch name does not shadow in the then branch: await-catch-name-then-branch
- awaited expression outside the then scope (store): store-scoped-await-expression
- duplicates in patterns and branch bodies: duplicate-await-then-pattern, duplicate-await-catch-pattern, duplicate-await-then-body-const, duplicate-await-catch-body-const, duplicate-await-then-body-snippet; near miss duplicate-await-then-nested-ok
- `{:then value}` clause form (not shorthand) with bind: bind-await-then-clause

### scope.snippet
- parameters only in the body, name visible in its own body (recursion): snippet-scope
- top-level body declarations are in the snippet scope, so redeclaring a parameter is a duplicate: duplicate-snippet-param-body-const, duplicate-snippet-param-body-declaration-tag, duplicate-snippet-param-body-snippet
- nested fragment of the body may redeclare a parameter: snippet-param-nested-const-shadows
- snippet inside each/component sees enclosing context: snippet-in-component-sees-each-item

### scope.shadowing
- `{@const}`: fragment-scope, const-tag-nested-each-shadow
- declaration tag in a nested fragment shadowing an instance binding, after the outer binding is reassigned: declaration-tag-shadows-instance
- each context: each-scope, global-shadowed-by-each-item, each-destructured-shadow-member-bind, each-item-shadows-collection-bind-legacy
- await names: await-scope-then, await-scope-catch (EF), await-then-shadows-awaited
- snippet that is not at the top level: nested-snippet-shadows-instance (compile), nested-snippet-shadows-instance-runtime (child of an element, runtime, dynamic; fails on the server and in hydrate mode, reference defect, see the NOTE under scope.shadowing; needs an expected-failures entry for [server] and [hydrate]), nested-snippet-shadows-instance-if-block (branch of an if block, all modes, dynamic, branch removed and re-inserted)
- shorthand attribute and `class:` shorthand: reference-shorthand-attribute-and-class (dynamic)
- shorthand `bind:` (legacy, two-way): reference-shorthand-bind-legacy
- `transition:`, `in:`, `out:`, `animate:` names: reference-transition-directive-names, reference-animate-directive-name
- first segment of a dotted component name (each context, snippet parameter): reference-dotted-component-name
- `let:` names (directive name and pattern, `$`-prefixed): dollar-prefix-let-directive
- names in functions of a `{@const}` initializer: const-tag-initializer-function-shadowing (dynamic)
- component name and `style:` shorthand: reference-component-name-and-style-shorthand
- `$`-prefixed template bindings: dollar-prefix-template-bindings-runtime
- nested `{@const}` reusing a snippet parameter: snippet-param-nested-const-shadows

### scope.top-level-snippet
- visible in the instance script before it runs (hoisted and not hoisted): top-level-snippet-in-script
- held in a store created by the instance script: store-sub-snippet-value
- `$name` for a snippet name: store-snippet-name-template (store_invalid_scoped_subscription), store-snippet-name-script (global_reference_invalid)

### scope.top-level-snippet-dollar
- not visible in the script: top-level-snippet-dollar-not-visible-in-script
- conflict with a store subscription (declared or global): top-level-snippet-dollar-store-conflict, top-level-snippet-dollar-global-store-conflict
- near miss (template only): top-level-snippet-dollar-template-only (compile), top-level-snippet-dollar-template-only-runtime (the template reference renders the snippet, not the store)

### scope.top-level-snippet-shadows-module
- module-script declaration, hoisted snippet; the module script keeps seeing its own binding (EF): top-level-snippet-shadows-module
- instance import, which is declared in the module scope, hoisted snippet (fails in all modes, same hoisting defect as top-level-snippet-shadows-module; needs an expected-failures entry): top-level-snippet-vs-instance-import
- accepted at compile time (no declaration_duplicate), module script and instance import: top-level-snippet-shadows-module-compile, top-level-snippet-vs-instance-import-compile
- snippet that reads instance state (not hoisted), template and instance function, initial and after update: top-level-snippet-shadows-module-not-hoisted (module script), top-level-snippet-vs-instance-import-not-hoisted (instance import, also read at the top level of the instance script)
- top level of the instance script with a module-script declaration (fails in all modes against the reference: the template constant-folds `{kind}` from the module declaration; a separate defect from hoisting, see the second NOTE; needs an expected-failures entry): top-level-snippet-shadows-module-script-read
- relation to snippet.export.module-visible (the shadowing snippet is not a module-scope binding): covered by top-level-snippet-shadows-module (module function reads its own binding)

### scope.duplicate
- each pattern / context = index: duplicate-each-context-pattern, duplicate-each-context-index
- each body vs context or index: duplicate-each-context-body-const, duplicate-each-context-body-snippet, duplicate-each-context-body-declaration-tag
- snippet parameter vs body: duplicate-snippet-param-body-const, duplicate-snippet-param-body-declaration-tag, duplicate-snippet-param-body-snippet
- then/catch pattern and body: duplicate-await-then-pattern, duplicate-await-catch-pattern, duplicate-await-then-body-const, duplicate-await-catch-body-const, duplicate-await-then-body-snippet, duplicate-await-catch-body-snippet
- same fragment: duplicate-const-tags, duplicate-declaration-tags, duplicate-declaration-tag-and-const, duplicate-snippet-and-const, duplicate-snippets-root
- two function declarations in one function body: duplicate-function-declarations-in-function
- instance import vs module declaration: duplicate-import-across-scripts (let), duplicate-import-across-scripts-function (function declaration), duplicate-import-across-scripts-import (module-script import)
- near misses: var-redeclaration, duplicate-var-and-function-in-function (var exemption), const-tags-sibling-branches, duplicate-await-then-nested-ok, snippet-param-nested-const-shadows (different scopes), function-param-same-name-body (parameter scope vs body scope: function and var declarations in the body named like a parameter)
- duplicate lexical declarations in one script: n/a (ECMA-262 `js_parse_error`, chapter 01)

### scope.top-level-namespace
- snippet vs instance let / function: top-level-snippet-vs-instance, top-level-snippet-vs-instance-function
- declaration tag (const / let) vs instance: top-level-declaration-tag-vs-instance, top-level-declaration-tag-let-vs-instance
- near miss, instance import: top-level-snippet-vs-instance-import-compile, top-level-snippet-vs-instance-import-not-hoisted (both pass); top-level-snippet-vs-instance-import (hoisting defect, needs an expected-failures entry)
- near miss, nested snippet: nested-snippet-shadows-instance

### scope.module-import-conflict
- let, var, destructured const: module-import-conflict, module-import-conflict-var, module-import-conflict-const-destructure
- near misses (block var, function declaration, class declaration, nested variables in either script): module-import-shadowed-by-block-var, module-import-shadowed-by-function-declaration, module-import-shadowed-by-class-declaration, module-import-shadowed-in-function, module-import-conflict-nested-ok
- function and class declarations shadow the import at run time while the module script still sees it: module-import-shadowed-by-function-declaration-runtime, module-import-shadowed-by-class-declaration

### scope.arguments
- instance top level, module script, module file, template, arrows: arguments-instance-top-level, arguments-module-script, arguments-module-file, arguments-template, arguments-arrow, arguments-template-arrow
- class field / static block are `js_parse_error`: arguments-class-field, arguments-class-static-block
- near misses: arguments-in-function (function, method, function expression in the template), arguments-getter-setter (runtime values), arguments-template-function-nested-arrow (arrow inside a function expression), arguments-property-name
- type position: ts-type-position-not-reference

### scope.resolution
- declaration after use (module script after template): expression-scope
- nested closures resolving to the nearest declaration: assign-const-nested-closure, assign-const-shadowed-by-closure-let
- parameter defaults resolve in the parameter scope: function-param-default-scope
- a `for (let ...)` or block scope inside a function ends at the statement, so a later assignment in the same function targets the outer reactive binding (script and template arrow, runes and legacy): for-let-scope-ends-at-statement, for-let-scope-ends-at-statement-legacy
- rune declarations in nested scopes shadow top-level names: script-nested-rune-shadowing
- instance binding named like a global: global-shadowed-by-instance (dynamic)
- template reference forms: component name and `style:` shorthand (reference-component-name-and-style-shorthand), `style:$name` (store-style-shorthand-dollar, store-style-shorthand-dollar-store), first segment of a `use:` name (store-sub-directive-name), shorthand attribute and `class:` shorthand (reference-shorthand-attribute-and-class), shorthand `bind:` (reference-shorthand-bind-legacy), `transition:`/`in:`/`out:` (reference-transition-directive-names), `animate:` (reference-animate-directive-name), first segment of a dotted component name (reference-dotted-component-name)
- reference in the template to a `$`-prefixed root snippet: top-level-snippet-dollar-template-only-runtime
- module import shadowed by nested variables: module-import-conflict-nested-ok

### scope.global
- global object property read (script and template): global-reference
- missing property throws ReferenceError on read: global-reference-missing-throws
- assignment to a missing global throws (module, client and server): global-assignment-missing-throws
- shadowed global still reachable as property: global-shadowed-by-instance
- each item shadows a global only in the block: global-shadowed-by-each-item
- legacy store subscription to a missing global: store-sub-missing-global-legacy

### scope.hygiene
- user names that generated code might use, reactive and plain, in script, template and each: hygiene (client, server, hydrate)
- user bindings named like globals (document, window, console, Error, Object, Map) with svelte:head/window/body, keyed each and the name option window: hygiene-deconflict-globals

### scope.hygiene-globals
- globals with such names (set by the instance script and removed in test()/testServer()): hygiene-global-names
- global named like the component (name option Set), instance script/template and module script: hygiene-component-name-global, hygiene-component-name-module-global

### scope.per-instance
- fresh instance bindings, shared module bindings, independent state updates: per-instance-bindings

## Reserved names ([[sec-dollar-prefix]])

### scope.dollar.binding
- instance let, import, module script, module file: dollar-binding-let, dollar-binding-import, dollar-binding-module-script, dollar-binding-module-file
- legacy: top level only (nested and parameter are fine): dollar-binding-legacy-top-level
- runes: nested in a function, in a template arrow: dollar-binding-runes-nested, dollar-binding-runes-template-arrow

### scope.dollar.prefix
- let, `$$` name, import alias, function, class, block, catch at the top level: dollar-prefix-let, dollar-prefix-double, dollar-prefix-import-alias, dollar-prefix-function-name, dollar-prefix-class-top-level, dollar-prefix-block-top-level, dollar-prefix-catch-top-level
- function expression name outside a function body: dollar-prefix-function-expression-name
- module script (top level and function body), module file: dollar-prefix-module-script, dollar-prefix-module-script-function-body, dollar-prefix-module-file
- runes: nested let/function/class, template arrow, declaration tag: dollar-prefix-runes-nested-let, dollar-prefix-runes-nested-function, dollar-prefix-runes-nested-class, dollar-prefix-runes-template-arrow, dollar-prefix-declaration-tag

### scope.dollar.depth
- depth 0 and 1 positions: see scope.dollar.prefix / scope.dollar.binding (legacy-mode tests isolate this requirement from runes-declarations)
- `for` head at the top level (legacy, so only this requirement applies): dollar-prefix-for-head-top-level
- depth 2 not checked in legacy (instance function body, template arrow, module script two levels deep): dollar-prefix-legacy-nested, dollar-prefix-legacy-template-arrow, dollar-prefix-legacy-module-script-nested

### scope.dollar.runes-declarations
- nested let / function / class / declaration tag / template arrow: see scope.dollar.prefix runes tests
- function declaration whose parameter has the same name (EF): dollar-prefix-runes-nested-function-param-same-name
- near misses (not covered declaration forms): dollar-prefix-runes-nested-function-expression, dollar-prefix-runes-nested-catch
- module file at any depth: dollar-prefix-module-file, dollar-binding-module-file

### scope.dollar.class-expression
- would be a store subscription -> dollar_prefix_invalid (EF): class-expression-dollar-name
- lowercase undeclared -> global_reference_invalid: class-expression-dollar-name-lowercase
- module script -> store_invalid_subscription: class-expression-dollar-name-module-script
- module file: `$C` with a top-level `C` -> store_invalid_subscription_module: class-expression-dollar-name-module-file-store; `$$x` -> global_reference_invalid: class-expression-dollar-name-module-file-double; near miss, `$C` with `C` undeclared is accepted: class-expression-dollar-name-module-file-undeclared
- component near miss: `$C` resolves to a binding of the enclosing scope (legacy, `let $C` in a function body), accepted and the name denotes the class in its body: class-expression-dollar-name-resolved-legacy

### scope.dollar.params-exempt
- function, rest, destructured, arrow and template-arrow parameters (runes): dollar-prefix-params
- legacy, parameter that shadows a store name: dollar-local-bindings-legacy

### scope.dollar.type-import-exempt
- `import type` and inline `type` specifier: dollar-prefix-type-import

### scope.dollar.unchecked
- template bindings (each, index, const, snippet, params, then, catch): dollar-prefix-template-bindings, dollar-prefix-template-bindings-runtime
- `$` each item: global-reference-dollar-shadowed
- legacy nested declarations (script, template arrow, module script): dollar-prefix-legacy-nested, dollar-prefix-legacy-template-arrow, dollar-prefix-legacy-module-script-nested, dollar-local-bindings-legacy
- runes nested function expression name and catch parameter: dollar-prefix-runes-nested-function-expression, dollar-prefix-runes-nested-catch
- properties, class fields, labels are not bindings: dollar-prefix-property-and-label
- `let:` names, as directive name (`let:$x`) and in the pattern (`let:y={$y}`), shadowing a store subscription, initial and after update: dollar-prefix-let-directive
- runtime of `$` / `$$` template bindings: n/a (implementation-defined, Annex E)

### scope.dollar.global-reference
- `$` in script and template, `$$name`, module file: global-reference-dollar-script, global-reference-dollar-template, global-reference-double-dollar, global-reference-module-file, global-reference-module-file-dollar
- near misses (property access, `$$slots`, `$$props`/`$$restProps`/`$$slots` in a module, resolved `$`): global-reference-dollar-property, global-reference-module-file-exempt, global-reference-dollar-shadowed

## Template expressions ([[sec-template-expressions]])

### scope.expr.any-expression
- sequence, arrow, template literal, tagged template, optional chaining, `in`, class and function expressions, spread: expression-any
- parenthesized regex start: expression-tag-leading-regex-parenthesized
- function expression with `arguments` in a nested arrow: arguments-template-function-nested-arrow

### scope.expr.tag-start
- leading regex read as a closing tag: expression-tag-leading-regex
- near miss: expression-tag-leading-regex-parenthesized
- `{//` and `{/*` start an expression, not a closing tag: 02-markup/expression-tag-slash-comment
- other openers (`#`, `:`, `@`): n/a here (they are the grammar of blocks and tags, tested by 09/10)

### scope.expr.strict
- runtime strictness (`this` undefined, assignment to undeclared throws): expression-strict
- early errors: expr-strict-octal, expr-strict-with, expr-new-target

### scope.expr.scope
- each context in attribute and text, later declaration: expression-scope
- function declared in a template arrow resolves outward: assign-const-nested-closure-template
- function scopes inside a `{@const}` initializer: const-tag-initializer-function-shadowing

### scope.expr.evaluation
- global reference and resolved bindings: global-reference; every runtime test of this area also exercises it
- re-evaluation timing: n/a (defined by the chapter of each construct and by 07-reactivity)

## Assignments ([[sec-assignments]])

### scope.assign.const
- script const: plain, compound, logical, update: assign-const-script, assign-const-compound, assign-const-logical, assign-const-update
- legacy mode, top level of the script: assign-const-script-legacy, assign-const-update-legacy
- template: assign-const-template; nested closure in script and template: assign-const-nested-closure, assign-const-nested-closure-template
- module script, module file, module const from the template: assign-const-module-script, assign-const-module-file, assign-module-const-from-instance
- `{@const}` (runes, legacy), declaration tag const: assign-const-tag, assign-const-tag-legacy, assign-declaration-tag-const
- each index (runes, legacy): assign-each-index, assign-each-index-legacy, 09-control-flow/each-index-assignment
- then/catch: assign-await-then, assign-await-catch, 09-control-flow/await-value-assignment, 09-control-flow/await-error-assignment
- let: directive: assign-let-directive
- TypeScript wrappers: ts-assign-as-const, ts-assign-non-null-const
- near miss shadowed by a nested let: assign-const-shadowed-by-closure-let

### scope.assign.import
- default, named, namespace, module file: assign-import-default, assign-import-named, assign-import-namespace, assign-import-module-file
- angle-bracket assertion: ts-assign-type-assertion-import

### scope.assign.binding-const
- const (element, component, bind:this), import (element, component): bind-const, bind-const-component, bind-this-const, bind-import, bind-import-component
- `{@const}`, declaration tag const, each index, then (shorthand and clause), catch, let:, `$props.id()` const: bind-const-tag, bind-declaration-tag-const, bind-each-index, bind-await-then, bind-await-then-clause, bind-await-catch, bind-let-directive, bind-props-id-const, 09-control-flow/each-index-bind, 09-control-flow/await-value-bind
- near miss, let declaration tag: bind-declaration-tag-let

### scope.assign.each-item
- assignment, update, destructured name, bind, bind:this of a destructured name: assign-each-item, assign-each-item-update, assign-each-item-destructured, bind-each-item, bind-each-item-destructured-this
- destructuring target and for-of head (EF): assign-each-item-pattern, assign-each-item-for-of
- TypeScript wrapper: ts-assign-non-null-each-item
- legacy near misses (compile; runtime bind of a destructured name): assign-each-item-legacy, bind-each-item-destructured-legacy
- other 09 tests: 09-control-flow/each-item-*

### scope.assign.snippet-param
- assignment, update of a destructured parameter, bind: assign-snippet-param, assign-snippet-param-destructured, bind-snippet-param
- legacy: assign-snippet-param-legacy
- destructuring target, for-in head (EF): assign-snippet-param-pattern, assign-snippet-param-for-in
- near miss shadowed by an arrow parameter: assign-snippet-param-shadowed

### scope.assign.props-id
- let, plain and bind: assign-props-id, bind-props-id
- destructuring (EF): assign-props-id-destructure
- const: bind-props-id-const (constant_binding)

### scope.assign.patterns
- array, nested object, mixed with member expression, object nested in array: assign-const-array-pattern, assign-const-object-pattern, assign-const-pattern-with-member, assign-const-pattern-nested-member
- each item / snippet parameter / props.id in patterns and loop heads (EF): assign-each-item-pattern, assign-each-item-for-of, assign-snippet-param-pattern, assign-snippet-param-for-in, assign-props-id-destructure
- const in rest element, default, for-in/for-of head: n/a (implementation-defined, Annex E)

### scope.assign.allowed
- let, var, function, class, shadowing parameter: assign-allowed-bindings
- global, snippet name: assign-allowed-global-and-snippet
- members of constants, imports, each items, snippet params: assign-member-of-constants, 09-control-flow/each-item-member-assignment
- nested let shadowing a const: assign-const-shadowed-by-closure-let
- module let via bind:this: module-binding-bind-this
- member rooted at a shadowing destructured context: each-destructured-shadow-member-bind
- runtime effect: template-assignment

### scope.assign.invalid-target
- call target, update of a literal: assign-invalid-target, assign-invalid-target-update

### scope.assign.template-runtime
- state, member, plain variable read by a script function: template-assignment
- assignment in an `{:else}` branch to the outer binding: each-else-assigns-outer

## Store subscriptions ([[sec-store-subscriptions]])

### store.sub.subscribe-untracked
- derived first subscribing does not depend on state read by subscribe: store-sub-subscribe-untracked (all modes)

### store.sub.contract-function
- unsubscriber called on destroy: store-sub-single-subscription, store-sub-instance-lifetime

### store.sub.contract-object
- `unsubscribe` called with the object as this: store-sub-rxjs-unsubscribe
- reassigned observable in the script: store-sub-reassign-in-script-legacy

### store.sub.contract-nullish
- subscribe returns undefined -> TypeError: store-sub-subscribe-returns-undefined (client; server behavior after the catch is implementation-defined)
- subscribe returns null -> TypeError: store-sub-subscribe-returns-null (client, same reason)

### store.sub.async-first-value
- value undefined until the subscriber is called, then the value passed: store-sub-async-first-value (client, hydrate; server checks the undefined first value, a later call cannot be observed in a synchronous render)

### store.sub.declared-store
- instance const/let, module script, import (instance and module): store-sub-module-and-import, store-sub-reads-current-value
- prop: store-sub-prop-store-mutate, store-sub-rune-named-prop
- destructured `$derived`: store-sub-from-derived-destructure
- directive name and `style:` shorthand: store-sub-directive-name, store-style-shorthand-dollar-store
- shadowing elsewhere does not matter: store-scoped-sibling-shadow

### store.sub.rune-name-undeclared
- rune with no declaration: store-rune-name-undeclared
- declarations of the store name only in nested scopes (static block, function): store-rune-name-nested-declaration

### store.sub.rune-name-declared
- const/function/import/prop named like a rune: store-sub-rune-named-store, store-sub-rune-named-prop, store-rune-conflict-call, store-rune-conflict-props
- update expression through a rune-named prop: store-sub-rune-named-prop-update
- call in the template: store-rune-conflict-template
- read without a call: store-rune-conflict-not-call

### store.sub.rune-declared-by-rune
- `let state = $state()`, `let derived = $derived()`: store-rune-declared-by-rune
- module script: store-module-script-rune-state
- prop named `props`: store-rune-props-named-props

### store.sub.derived-import
- from svelte/store (rune): store-derived-import-svelte-store
- from another module (store, warning): store-derived-import-other

### store.sub.runes-false
- compile option, svelte:options override in both directions: store-global-runes-false, store-global-svelte-options-runes-false, store-global-svelte-options-overrides-option
- runtime subscription to a global store; missing global throws ReferenceError: store-sub-runes-false-global, store-sub-missing-global-legacy
- no store_rune_conflict: store-rune-conflict-runes-false

### store.sub.legacy-reassigned-let
- instance let reassigned in a handler: store-sub-legacy-reassigned-let
- module-script let: store-sub-legacy-reassigned-module-let (client only: the module binding is shared by modes)
- reassignment and destructuring in the script itself: store-sub-reassign-in-script-legacy
- runes near miss: store-sub-runes-reassigned-let-not-reactive

### store.sub.global
- lowercase undeclared in script and template: store-global-lowercase-script, store-global-lowercase-template
- uppercase / underscore accepted, runtime read of a global store: store-global-uppercase, store-sub-global-uppercase
- not an IdentifierName (EF): store-global-not-identifier
- snippet name, style shorthand, module script: store-snippet-name-script, store-style-shorthand-dollar, store-module-script-global-store
- runes: false near miss: store-global-runes-false

### store.sub.scoped
- function local, parameter of a script function, template arrow parameter: store-scoped-function-local, store-scoped-shadowed-in-function, store-scoped-template-arrow-param
- legacy `$:` with an arrow parameter, both source orders: store-scoped-reactive-statement-arrow-param, store-scoped-reactive-statement-arrow-param-order
- each item (runes, legacy), snippet parameter, `{@const}`, declaration tag, then value, snippet name: store-scoped-each-item, store-scoped-each-item-legacy, store-scoped-snippet-param, store-scoped-const-tag, store-scoped-declaration-tag, store-scoped-await-then, store-snippet-name-template
- near misses: store-scoped-each-collection (EF), store-scoped-each-else, store-scoped-await-expression, store-scoped-sibling-shadow, dollar-local-bindings-legacy (`$store` declared locally is a binding)

### store.sub.module-script
- declared store, instance store, global store: store-module-script, store-module-script-instance-store, store-module-script-global-store
- rune argument (EF): store-module-script-rune-argument
- near miss, rune call: store-module-script-rune-state

### store.sub.module-file
- declared store: store-module-file
- near misses (undeclared name, rune name with a declared binding): store-module-file-undeclared, store-module-file-rune-name-declared

### store.sub.rune-conflict
- call in script, argument, prop, template: store-rune-conflict-call, store-rune-conflict-argument, store-rune-conflict-props, store-rune-conflict-template, store-derived-import-other
- near misses (no call, runes: false): store-rune-conflict-not-call, store-rune-conflict-runes-false

### store.sub.initial-sync-values
- several synchronous values inside a derived: store-sub-initial-sync-values
- writable, undefined and null stores read in a derived in development mode: store-sub-nullish-in-derived

### store.sub.value
- template and script: store-sub-reads-current-value, store-sub-script-read
- non-primitive value (snippet) used by `{@render}`: store-sub-snippet-value
- experimental.async: store assigned after a top-level await (client, hydrate, server): store-sub-async-top-level-await

### store.sub.update
- template: store-sub-reads-current-value, store-sub-snippet-value
- derived and effect: store-sub-derived-effect

### store.sub.equality
- same object, same primitive, NaN: store-sub-equality (client, hydrate; effects do not run on the server)

### store.sub.subscribe-once
- several references in one instance, including the script: store-sub-single-subscription
- per instance: store-sub-per-instance

### store.sub.lazy
- not evaluated in an unrendered branch, subscribes when rendered: store-sub-lazy

### store.sub.script-read
- after set, after `$s = v`: store-sub-script-read
- compound assignments at the top level: store-sub-script-compound-top-level
- read inside an exported function: store-sub-script-function-read (client, hydrate)

### store.sub.store-change
- state holding a store reassigned: store-sub-store-change
- undefined -> store -> undefined -> store: store-sub-nullish-dynamic, store-sub-update-after-nullish
- legacy reassignment in the script: store-sub-reassign-in-script-legacy
- immediate unsubscription on reassignment: n/a (implementation-defined, Annex E)

### store.sub.nullish
- undefined and null, then a store: store-sub-nullish
- store -> undefined (unsubscribes) -> store: store-sub-nullish-dynamic
- in a derived: store-sub-nullish-in-derived
- update expression after the binding becomes a store: store-sub-update-after-nullish

### store.sub.invalid-shape
- plain object, number 0, non-callable subscribe (dev, client and server; server mode per store.sub.server): store-sub-invalid-shape, store-sub-invalid-shape-primitive, store-sub-invalid-shape-subscribe-not-callable
- production mode: n/a (implementation-defined, Annex E)

### store.sub.unsubscribe-destroy
- function unsubscriber, object unsubscriber: store-sub-single-subscription, store-sub-rxjs-unsubscribe, store-sub-instance-lifetime

### store.sub.lifetime
- block destroyed and recreated: store-sub-instance-lifetime

### store.sub.destroyed
- read and update in an effect teardown (subscriptions still active, StoreGet step 5); set is called and the store holds the new value: store-sub-destroy-read
- read and assignment after the instance is destroyed and its subscriptions removed (StoreGet step 4), including a value set after destruction: store-sub-read-after-destroy

### store.sub.per-instance
- two instances: store-sub-per-instance

### store.sub.assign
- template handler, script, destructured derived: store-sub-assign, store-sub-script-read, store-sub-from-derived-destructure, store-sub-script-compound-top-level
- the store is read before the right-hand side (`=` and `+=`): store-sub-assign-store-order

### store.sub.compound
- `+=`, `**=`, `??=` on a nullish value: store-sub-compound
- short-circuit evaluates to the current value (`??=` on non-nullish, `&&=` on falsy, `||=` on truthy) and non-short-circuit `&&=`/`||=` store the new value; whether set is called on a short-circuit is implementation-defined and not observed: store-sub-logical-short-circuit
- top-level script: store-sub-script-compound-top-level

### store.sub.update-expression
- prefix and postfix: store-sub-update-expression
- ToNumeric of strings and BigInt (EF): store-sub-update-expression-non-number
- through a rune-named prop, after a nullish binding becomes a store: store-sub-rune-named-prop-update, store-sub-update-after-nullish

### store.sub.mutate
- member compound assignment returns its value, set with the same object: store-sub-mutate
- untracked read in an effect: store-sub-mutate-untracked
- member of a prop store in a function (dev): store-sub-prop-store-mutate
- bind: to a member, element and component, nested member: store-sub-bind-member, store-sub-bind-component-member

### store.sub.assign-pattern
- array/object/rest/default targets, evaluation result: store-sub-assign-destructure
- shorthand property `{ $b }`: store-sub-assign-shorthand-pattern
- for-of / for-in heads (EF): store-sub-assign-for-of

### store.sub.each-item-mutation
- runes, member write by bind and handler: store-sub-each-item-mutation
- legacy, item reassignment and bind of a destructured name: store-sub-each-item-mutation-legacy, store-sub-each-binding-destructured-legacy
- collection with a logical expression, collection that is a member path: store-sub-each-collection-logical, store-sub-each-collection-member
- value of the expression (EF): store-sub-each-item-mutation-value
- store name is null: store-sub-each-item-mutation-nullish; store subscription not evaluated (EF): store-sub-each-item-mutation-unevaluated
- server: n/a (implementation-defined, Annex E); these tests run client and hydrate only

### store.sub.bind
- element value: store-sub-bind; member: store-sub-bind-member; bind:this: store-sub-bind-this (client, hydrate)
- component prop member, nested member, no dev warnings: store-sub-bind-component-member
- each item collection: store-sub-each-binding-destructured-legacy

### store.sub.bind-component-mutation
- child mutates bound prop: store-sub-bind-component-mutation
- near miss raw state: store-sub-bind-component-mutation-raw-state

### store.sub.server
- subscribe once, set, unsubscribe after render: store-sub-server
- a value equal by SafeEquals to the one before it is returned (-0 after 0): store-sub-server-negative-zero
- invalid shape in development mode: store-sub-invalid-shape, store-sub-invalid-shape-primitive, store-sub-invalid-shape-subscribe-not-callable (server mode)
- first value undefined when subscribe does not call run: store-sub-async-first-value (server mode)
- experimental.async: subscription created after a top-level await is unsubscribed after the render: store-sub-server-async-teardown; read value: store-sub-async-top-level-await
- runtime tests in server mode exercise reads (store-sub-reads-current-value, store-sub-module-and-import, ...)

## TypeScript ([[sec-typescript]])

### ts.lang
- script, template, each, const, snippet, generics, events: ts-annotations-compile, ts-template-expressions, ts-erase-expressions
- snippet parameter forms (optional, default, destructured): ts-snippet-parameters
- each annotation followed by an index, `{@const}` with braces in a string: ts-each-annotation-indexed
- unquoted attribute: ts-lang-unquoted

### ts.lang-any-script
- module script lang decides for the instance script: ts-lang-module-script, ts-module-script-erasure
- instance script lang decides for the module script (TypeScript in a module script without lang): ts-lang-instance-script-module-ts
- first lang attribute decides: ts-lang-first-script-decides

### ts.no-lang
- script, template (as, satisfies, non-null, type arguments), const, declaration tag, each annotation, snippet annotation and generic: ts-no-lang-*
- `lang="typescript"`: ts-lang-typescript
- later `lang="ts"`: ts-lang-first-script-decides

### ts.module-file
- annotation, as expression, import type: ts-module-file, ts-module-file-as-expression, ts-module-file-type-import

### ts.generics
- any value, without TypeScript: ts-generics-any-value, ts-generics-without-ts

### ts.invalid.enum
- enum, const enum, declare enum, module script, template: ts-enum, ts-const-enum, ts-declare-enum, ts-enum-module-script, ts-enum-template
- exported declare enum: n/a, implementation-defined (Annex E)

### ts.invalid.parameter-property
- public, private, protected, readonly, override (EF), in a template class expression: ts-parameter-property-public, -private, -protected, -readonly, -override, -template

### ts.invalid.decorator
- class, member, parameter, call expression, template: ts-decorator-class, ts-decorator-member, ts-decorator-parameter, ts-decorator-call, ts-decorator-template

### ts.invalid.accessor
- instance script, module script, template expression: ts-accessor, ts-accessor-module-script, ts-accessor-template
- near miss, in a `declare class` (also a decorator there): ts-declare-class-ambient

### ts.invalid.namespace
- namespace and module keyword with values; module script; template function: ts-namespace-value, ts-module-keyword-value, ts-namespace-value-module-script, ts-namespace-template
- near misses: ts-namespace-types-only, ts-declare-global-var (EF), ts-declare-namespace-ambient-values (EF)

### ts.erase.annotations
- fields keep existing with modifiers, this parameter, implements: ts-erase-annotations
- module script: ts-module-script-erasure
- template positions: ts-template-expressions, ts-snippet-parameters, ts-each-annotation-indexed

### ts.erase.expressions
- all wrappers in script and template: ts-erase-expressions, ts-template-expressions
- targets in the heads of for-of and for-in (EF), near miss with a member target: ts-for-head-wrapped-target, ts-for-head-member-wrapped
- around bind: expressions and rune calls, bind:this and write-through of bind:value: ts-erase-bind-expressions

### ts.erase.declarations
- interfaces, aliases, declare, overloads, declare fields: ts-erase-declarations, ts-module-script-erasure
- abstract fields, method overloads, index signatures, dotted namespaces (EF): ts-erase-abstract-field, ts-erase-method-overload, ts-class-index-signature, ts-namespace-dotted-types-only
- declare global / declare namespace bodies: ts-declare-global-interface, ts-declare-global-var (EF), ts-declare-namespace-ambient-values (EF)

### ts.erase.imports
- import type, inline type specifiers, mixed specifiers: ts-erase-imports
- export type forms: ts-erase-type-exports, ts-module-script-erasure
- empty lists are kept, import and export (EF): ts-import-empty-list, ts-export-empty-list

### ts.erase.static
- assignment checks through wrappers: ts-assign-as-const, ts-assign-non-null-const, ts-assign-non-null-each-item, ts-assign-type-assertion-import
- bind: through wrappers targets the operand: ts-erase-bind-expressions
- type positions are not references (dollar, arguments): ts-type-position-not-reference

## Svelte samples reviewed

Ported (by behavior, rewritten in the harness format): compiler-errors `dollar-binding-*`, `invalid-arguments-usage`, `invalid-snippet-*`, `legacy-no-const-*`, `runes-invalid-each-*`, `runes-module-store-subscription`, `runes-no-const-*`, `store-autosub-context-module`, `store-contextual`, `store-global-disallowed`, `store-prevent-user-declarations`, `store-shadow-scope*`, `store-template-expression-scope`; validator `assignment-to-const*`, `binding-await-*`, `binding-const`, `binding-import-*`, `binding-let`, `const-tag-conflict-*`, `const-tag-readonly-*`, `declaration-tag-already-declared`, `declaration-tag-snippet-parameter`, `dollar-*-global-in-*`, `illegal-variable-declaration`, `snippet-already-declared`, `store-rune*-conflict*`, `ts-unsupported-*`; runtime-runes `binding-property-store`, `bound-store-sub`, `class-static-block-scope`, `derived-name-shadowed`, `derived-shadowed`, `each-bind-store-no-warning`, `each-fallback-outer-scope`, `event-store-no-hoisting`, `function-parameter-shadowing`, `global-variable-assignment`, `globals-deconflicted`, `reassigned-store-not-state`, `rune-name-used-by-rune`, `snippet-scope`, `snippet-store`, `state-store`, `store-assignments`, `store-async-first-value`, `store-directive`, `store-from-derived`, `store-from-props-*`, `store-increment-decrement`, `store-no-mutation-validation`, `store-reassign-object`, `store-subscribe-effect-init`, `store-update-on-destroy`, `async-store-sub-blocker`, `async-store-sub-teardown`, `typescript*`, `snippet-typescript`; runtime-legacy `deconflict-globals` (as hygiene-deconflict-globals), `deconflict-component-name-with-global` and `deconflict-component-name-with-module-global` (as hygiene-component-name-global, hygiene-component-name-module-global), `store-*` (assignment, auto-subscribe, each-binding, imported, resubscribe, dev-mode-error, shadow-scope-declaration), `binding-store*`, `binding-this-store`, `component-binding-store`, `await-then-shadowed`, `await-with-update-catch-scope`, `const-tag-shadow*`, `each-block-scope-shadow*`, `globals-shadowed-by-*`, `module-context-bind`, `instrumentation-script-loop-scope` and `instrumentation-template-loop-scope` (as for-let-scope-ends-at-statement-legacy, plus a runes variant); runtime-runes `declaration-tag-shadows-reassigned-state` (as declaration-tag-shadows-instance).

Not ported, with reason: `store-unsubscribe-not-referenced-after*` (asserts immediate unsubscription on reassignment, implementation-defined by [[store.sub.store-change]]); `name-clash-hoisting`, `component-name-dollar`, the other `deconflict-*` samples and `names-deconflicted*` (user bindings named `ctx`, `foo`, `value`, `createElement`, `template` and the like, which hygiene already declares in kind (plain and reactive bindings in script, template and each), or file names, not scoping; `deconflict-contextual-action` and `deconflict-contextual-bind` are template reference forms covered by store-sub-directive-name and reference-shorthand-bind-legacy); `store-reschedule`, `store-invalidation-while-update-*`, `store-updated-in-reactive-statement`, `reactive-*-store*`, `store-auto-subscribe-in-reactive-declaration*` (legacy `$:` scheduling, Annex B); `async-await-store-mutate` (async boundary behavior, 08-async); `fromStore`/`toStore` samples (20-stdlib-reactivity).
