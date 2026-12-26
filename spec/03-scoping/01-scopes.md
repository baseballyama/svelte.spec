---
id: sec-scopes
title: Scopes and bindings
---

A **scope** is a mapping from names to **bindings**, with an optional parent scope. A **binding** records a declared name, the scope that declares it, and its **declaration form** (the syntactic construct that declared it). Scopes are determined statically from the source text, before any code runs.

## Scope tree of a component {#sec-scope-tree}

The scopes of a component form a tree:

1. The **module scope** is the root. It contains the declarations at the top level of the module script, every import declaration of the component (see [[ref:scope.import-hoisting]]), and the snippet blocks that [[ref:snippet.export.module-visible]] makes module-scope bindings, except those whose name the module scope already declares (see [[ref:scope.top-level-snippet-shadows-module]]).
2. The **instance scope** is a child of the module scope. It contains the declarations at the top level of the instance script, the `var` declarations that ECMA-262 hoists to it from nested blocks and control-flow statements, and the names that reactive statements declare implicitly ([[ref:legacy.reactive.implicit-declaration]]). In the same way, the module scope contains the hoisted `var` declarations of the module script.
3. The **template scope** is a child of the instance scope. It is the scope of the root fragment of the template.
4. Inside a script, new scopes are created as specified by ECMA-262 for [function bodies, blocks, `for` statements, `switch` statements, `catch` clauses and class static blocks](https://tc39.es/ecma262/#sec-syntax-directed-operations-scope-analysis). In addition, a reactive statement of a legacy component ([[ref:sec-legacy-reactive-declarations]]) has a scope of its own, which receives the `var` declarations inside it as a function body does: they are not visible outside the statement.
5. Inside the template, new scopes are created by the constructs listed in [[ref:sec-template-declarations]].
6. A class expression that has a name creates a **class scope** that contains only that name and that encloses the class heritage (the `extends` clause) and the class body, as ECMA-262 specifies in [ClassDefinitionEvaluation](https://tc39.es/ecma262/#sec-runtime-semantics-classdefinitionevaluation). A function expression that has a name likewise declares it in a scope that encloses its parameters and body.

The scopes of a module (`.svelte.js`) form a tree whose root is the **module scope** of that module; it contains the top-level declarations of the module.

- [[req:scope.module-scope]] Bindings of the module scope MUST be visible in the module script, the instance script and the template.
- [[req:scope.instance-scope]] Bindings of the instance scope MUST be visible in the instance script and the template, and MUST NOT be visible in the module script.
- [[req:scope.instance-shadows-module]] A declaration at the top level of the instance script with the same name as a declaration at the top level of the module script is not a duplicate declaration: within the instance script and the template, the name MUST resolve to the instance binding. The exceptions are a variable declaration that has the same name as an import of the module script ([[ref:scope.module-import-conflict]]) and an import declaration of the instance script, which declares in the module scope ([[ref:scope.import-hoisting]]) and is therefore a duplicate ([[ref:scope.duplicate]]).
- [[req:scope.import-hoisting]] An import declaration in the instance script declares its bindings in the module scope. They are therefore also visible in the module script.
- [[req:scope.class-expression]] The name of a class expression MUST be visible inside the class heritage (the `extends` clause) and the class body and nowhere else: a reference to that name there denotes the class, even if an enclosing scope declares the same name. Class expression names that start with `$` are restricted by [[ref:scope.dollar.class-expression]].

> NOTE: The reference implementation does not declare the names of class expressions (`scope.js` handles `ClassDeclaration` and `FunctionExpression`, but has no `ClassExpression` visitor), and it treats the name itself (not only references to it inside the class body) as an identifier reference resolved in the enclosing scopes. When an enclosing scope declares the same name as reactive state, as in `let C = $state(0); const c = class C { ... }; C++`, it emits `class $.get(C) { ... }`, which fails to load. This is a defect of the reference implementation. Names that start with `$` are covered by [[ref:scope.dollar.class-expression]].

> NOTE: [[ref:scope.import-hoisting]] reflects the fact that ECMAScript import declarations are only allowed at the top level of a module: an implementation emits the imports of both scripts at the top level of the generated module.

> NOTE: The reference implementation deviates in three further ways. The discriminant of a `switch` statement is resolved in the scope of its cases (Annex F); the name of a function expression is declared in the scope of its parameters, so `function f(f) {}` is rejected as an expression (Annex F); and the server output of a reactive statement does not keep its `var` declarations inside the statement (Annex F).

### FunctionDepth ( scope ) {#sec-functiondepth}

The abstract operation FunctionDepth takes a scope and returns a non-negative integer. It is used by [[ref:sec-dollar-prefix]].

```algorithm
FunctionDepth(scope)
1. If scope is the module scope of a component or of a module, return 0.
2. If scope is the instance scope, return 1.
3. If scope is the template scope, return 2.
4. Let parent be the parent of scope.
5. If scope is the scope of a function body (the block statement that is the body of a function declaration, function expression, method, getter, setter or arrow function), of a class static block, or of a legacy reactive statement (Annex B), return FunctionDepth(parent) + 1.
6. If scope is a template scope created by an element, a component, a block or a branch of a block (see [[ref:sec-template-declarations]]), return FunctionDepth(parent) + 1.
7. Return FunctionDepth(parent).
```

> NOTE: Block statements, `for`, `for-in`, `for-of` and `switch` statements, `catch` clauses, class scopes, and the scopes that hold the parameters of a function and the name of a function expression do not increase the depth. The parameters of a function declared at the top level of the instance script therefore have depth 1, and the variables declared in its body have depth 2. Every template scope has depth 2 or more.

## Template declarations {#sec-template-declarations}

The following template constructs declare bindings. Each row gives the scope that receives the binding. "Constant" bindings cannot be assigned ([[ref:sec-assignments]]).

| Construct | Names declared | Declaring scope | Assignable |
|---|---|---|---|
| `{#each}` block | the identifiers of the context pattern | the each scope (see below) | runes mode: no (each item); legacy mode: yes |
| `{#each}` block | the index identifier | the each scope | no (constant) |
| `{#snippet}` block | the snippet name | the scope that contains the snippet block | yes |
| `{#snippet}` block | the identifiers of the parameters | the snippet scope | no (snippet parameter) |
| `{@const}` tag | the identifiers of the pattern | the scope of the enclosing fragment | no (constant) |
| declaration tag `{let ...}` / `{const ...}` | the identifiers of the patterns | the scope of the enclosing fragment | `let`: yes, `const`: no |
| `{:then}` clause | the identifiers of the value pattern | the scope of the `then` branch | no (constant) |
| `{:catch}` clause | the identifiers of the error pattern | the scope of the `catch` branch | no (constant) |
| `let:` directive (Annex B) | the directive name or the identifiers of its pattern | on a component: the scope of its content (the declarations at the top level of the content are in the same scope); on any other element: the scope of the element, which encloses the scope of its content | no (constant) |

The constructs above are defined by [[ref:sec-each-block]], [[ref:sec-snippet-block]], [[ref:sec-const-tag]], [[ref:sec-declaration-tag]], [[ref:sec-await-block]] and [[ref:sec-let-directive]].

- [[req:scope.fragment]] Every fragment of the template (the root fragment, the children of an element or component, and every branch of a block) has its own scope, whose parent is the scope in which the fragment occurs. A binding declared in a fragment MUST be visible in that fragment, including its nested fragments, and MUST NOT be visible outside it.

> NOTE: The server output of the reference implementation evaluates the attributes of a regular element in the scope of its children when the children contain a declaration tag: `<div title={b}>{const b = 1}</div>` reads the inner `b`. This is a defect (Annex F).

- [[req:scope.each]] An each block has an **each scope**, a child of the scope in which the block occurs. It contains the context and index bindings and the declarations at the top level of the block's body. The collection expression and the `{:else}` branch MUST be evaluated in the scope in which the block occurs, not in the each scope; the key expression and the body MUST be evaluated in the each scope. Whether the key expression, or a default value or a computed key of the context pattern, sees the declarations at the top level of the body is implementation-defined (Annex E).
- [[req:scope.await]] The identifiers of the value pattern of a `{:then}` clause are declared in the scope of the fragment of the `then` branch, and those of the error pattern of a `{:catch}` clause in the scope of the fragment of the `catch` branch (with `{#await expr then v}`, the fragment that follows the opening tag). The value MUST therefore be visible only in the `then` branch, and the error only in the `catch` branch. The awaited expression and the pending branch MUST be evaluated in the scope in which the block occurs. A default value or a computed key of the value or error pattern sees the identifiers of the pattern and the scope in which the block occurs, but not the declarations at the top level of the branch.

> NOTE: In the reference implementation, the transform that the client compiler registers for a `{:catch}` name also applies outside the `catch` branch: references to an outer binding of the same name in the pending branch and after the block read the wrong value when that binding is not reactive state, and `e++` on a reactive outer `e` after the block is emitted as `$.get(e)++`, which fails to load. This is a defect of the reference implementation. sveltejs/svelte#13622 (commit ed790ee16, for sveltejs/svelte#13619) states that it isolates "the transforms for the different await block scopes", but copies `state.transform` only for the `then` branch; `catch_context` in `3-transform/client/visitors/AwaitBlock.js` still shares it.

- [[req:scope.snippet]] A snippet block has a **snippet scope**, a child of the scope in which the block occurs. It contains the parameter bindings and the declarations at the top level of the snippet's body (as the each scope does for an each block), so a body declaration with the name of a parameter is a duplicate ([[ref:scope.duplicate]]). A default value or a computed key of a parameter does not see the declarations of the body: a name that only the body declares denotes the binding of an enclosing scope there. The body of the snippet MUST be evaluated in the snippet scope; its nested fragments have their own scopes ([[ref:scope.fragment]]), in which a parameter name may be redeclared. The snippet name is declared in the scope in which the block occurs, and is therefore visible in the snippet's own body and to its siblings.

> NOTE: On the client, the reference implementation emits such a default value into the function that declares the names of the body, so `{#snippet s({ x = a })}{@const a = 2}...` with an outer `a` reads the internal object of the inner `a`. Its analysis and its server output use the outer `a`. This is a defect (Annex F).

- [[req:scope.shadowing]] A binding declared in a template scope shadows a binding of the same name in an enclosing scope (including the instance and module scopes): within the declaring scope and its descendants, the name MUST resolve to the inner binding.

> NOTE: In the reference implementation, the server output of a snippet block that is a child of a regular element (and not at the top level of the root fragment) is a function declaration placed in the function body of the enclosing block, because the children of an element do not get their own JavaScript block unless the element contains a declaration tag (`has_child_declarations` in `3-transform/server/visitors/RegularElement.js`). When an enclosing scope of the same function declares the snippet's name, as in `<script>let s = $state(1);</script><div>{#snippet s()}a{/snippet}{@render s()}</div>`, the server module declares the name twice and fails to load; the client output is correct. This is a defect of the reference implementation: [[ref:scope.shadowing]] makes the declarations independent, and sveltejs/svelte#18593 fixed a collision of the same kind between `failed` snippets of sibling `<svelte:boundary>` elements in the server output.

- [[req:scope.top-level-snippet]] A snippet block at the top level of the root fragment whose name does not start with `$` MUST be visible in the instance script, as if it were declared at the top level of the instance script. Its value is available before any statement of the instance script runs. This visibility does not extend to store subscriptions: ClassifyDollarReferences ([[ref:sec-classifydollarreferences]]) looks up store names in the instance scope, which does not contain the snippet, so a snippet `name` never makes `$name` a valid store subscription. Unless `$name` is a rune reference ([[ref:store.sub.rune-name-undeclared]]), it is an error with code `store_invalid_scoped_subscription` in the template ([[ref:store.sub.scoped]]); in the instance script it is classified as a dollar reference whose store name is not declared ([[ref:store.sub.global]]), or, if the module scope declares `name` too ([[ref:scope.top-level-snippet-shadows-module]]), as one whose store name is declared, so that it is not an early error. What `$name` evaluates to in the instance script in the last case is implementation-defined ([[ref:sec-annex-e-scoping]]).
- [[req:scope.top-level-snippet-dollar]] A snippet block at the top level of the root fragment whose name starts with `$` is visible neither in the instance script nor in the module script (even if IsExportableSnippet, [[ref:sec-isexportablesnippet]], is true for it): a reference with that name in a script does not resolve to the snippet. Unless a script declares the name, or the name is `$` or starts with `$$` ([[ref:scope.dollar.global-reference]]), it is a dollar reference, classified by [[ref:sec-classifydollarreferences]]. When it is classified as a store subscription, the binding that step i of ClassifyDollarReferences declares in the instance scope counts as a declaration at the top level of the instance script for [[ref:scope.top-level-namespace]], so the snippet is an early error with code `declaration_duplicate`. A reference with that name in the template resolves to the snippet ([[ref:scope.resolution]]).
- [[req:scope.top-level-snippet-shadows-module]] A snippet block at the top level of the root fragment whose name is also declared in the module scope (by the module script or by an import) shadows that binding: in the instance script and the template, the name MUST resolve to the snippet.

A snippet block to which [[ref:scope.top-level-snippet-shadows-module]] applies is not a binding of the module scope, even when IsExportableSnippet ([[ref:sec-isexportablesnippet]]) is true for it: a reference to its name in the module script resolves to the module-scope binding that it shadows ([[ref:scope.module-scope]]), and the two declarations are not a duplicate ([[ref:scope.duplicate]]).

> NOTE: The reference implementation emits a snippet that does not reference instance-level state at the top level of the generated module. When the module scope already declares the snippet's name, the generated module then declares the name twice and fails to load. This is a defect of the reference implementation, introduced with snippet hoisting by sveltejs/svelte#14315 (commit 4d2f2fb8e). A snippet that references instance-level state is not hoisted, and references to its name in the template and in functions of the instance script denote the snippet, which is why this document requires shadowing; reporting `declaration_duplicate` would be another remedy. sveltejs/svelte#18351 (commit 5b8db1be3) reports `declaration_duplicate` only for names that the instance script declares.

> NOTE: A second, independent defect of the reference implementation concerns a snippet that is not hoisted. When the module script declares the snippet's name, an expression at the top level of the instance script that reads the name (such as `const kind = typeof s`) is evaluated at run time with the snippet (the generated code declares the snippet inside the component function and evaluates `typeof s` there), but a template expression that reads the resulting binding (`{kind}`) is replaced by a constant that the compiler computed from the module script's declaration (`'string'`), so the template disagrees with the binding's own value. Hoisting is not involved. An instance import of the same name is not folded in this way. The cause is the compiler's static evaluation: the `Identifier` case of `Evaluation` in `phases/scope.js` looks the name up from the instance scope, which does not contain the snippet, finds the module binding, and, because that binding is never reassigned, evaluates its initializer ([source at b3d8f3e68](https://github.com/sveltejs/svelte/blob/b3d8f3e68d996ba3bfc9e26010b80c080d689e02/packages/svelte/src/compiler/phases/scope.js#L274-L306)).

## Static semantics: early errors {#sec-scopes-early-errors}

- [[req:scope.duplicate]] It is an early error with code `declaration_duplicate` if a scope receives two bindings with the same name, unless at least one of the two is declared by a `var` declaration and neither by an import declaration. The name of a function expression, function parameters and the variables of the function body are in three different scopes and do not conflict. This applies in particular to two function declarations with the same name at the top level of one function body, although ECMA-262 allows them there. It also applies in particular to: two names in one each context pattern, or an each context name that is equal to the index name; a context or index name that is also declared at the top level of the each block's body (`{@const}`, declaration tag, or snippet name); a snippet parameter name that is also declared at the top level of the snippet's body ([[ref:scope.snippet]]); two names in one `{:then}` or `{:catch}` pattern, or a `{:then}` or `{:catch}` name that is also declared at the top level of that branch (`{@const}`, declaration tag, or snippet name) ([[ref:scope.await]]); a name of a `let:` directive on a component that is also declared at the top level of the content of the component; two `{@const}` tags, declaration tags or snippet blocks with the same name in the same fragment; and an import of the instance script whose name is also declared in the module scope by the module script, including by `var`.
- [[req:scope.top-level-namespace]] It is an early error with code `declaration_duplicate` if a snippet block or a declaration tag at the top level of the root fragment declares a name that the scripts declare in the instance scope ([[ref:sec-scope-tree]]): at the top level of the instance script (other than by an import declaration, which declares in the module scope), by a nested `var` declaration, or implicitly by a reactive statement. Whether a reactive statement declares a name implicitly is decided from the declarations of the scripts alone: `$: x = 1` declares `x` even if a snippet at the top level of the root fragment is named `x`.
- [[req:scope.module-import-conflict]] It is an early error with code `declaration_duplicate_module_import` if a variable declaration (`var`, `let` or `const`) at the top level of the instance script declares a name that is declared by an import declaration of the module script.
- [[req:scope.arguments]] It is an early error with code `invalid_arguments_usage` if an identifier reference `arguments` occurs in a component (in either script or in the template, including the names in tags that are references by [[ref:sec-identifier-resolution]], such as `use:arguments`, `style:arguments` and `<arguments.x />`) or in a module and is not contained in a function declaration or function expression (including methods, getters and setters). Arrow functions do not count, because they do not bind `arguments`. Where ECMA-262 already makes `arguments` an early error (in a class field initializer or a class static block), the code is `js_parse_error` ([[ref:sec-source-text]]) instead.

> NOTE: The reference implementation accepts an import of the instance script with the name of a `var` declaration of the module script, but its output declares the name twice at the top level of a module and fails to load (Annex F). It does not report `arguments` in the names of tags other than a shorthand `class:` directive (Annex F), nor anything in the patterns of each and await blocks (Annex F). These are defects.

> NOTE: Duplicate lexical declarations within one script are already early errors of ECMA-262 (`js_parse_error`, see [[ref:sec-source-text]]). Function declarations and class declarations of the instance script, and variable declarations that are not at its top level (including a `var` declaration nested in a block, although it is hoisted to the instance scope), whose names are imported by the module script are not covered by [[ref:scope.module-import-conflict]]; they shadow the import.

## Identifier resolution {#sec-identifier-resolution}

### ResolveBinding ( name, scope ) {#sec-resolvebinding}

```algorithm
ResolveBinding(name, scope)
1. If scope declares a binding for name, return that binding.
2. If scope has a parent, return ResolveBinding(name, the parent of scope).
3. Return unresolved.
```

A **reference** is an identifier in a reference position as defined by ECMA-262 (an IdentifierReference, including the identifier of a shorthand property), or one of the following names of the template: the name of a shorthand attribute (`{name}`) and of a shorthand `bind:`, `class:` or `style:` directive (`style:color` references `color`); the first segment of the name of a `use:`, `transition:`, `in:`, `out:` or `animate:` directive; and the first segment of the tag name of a component (`C` in `<C />`, `Foo` in `<Foo.Bar />`). The **scope of a reference** is the innermost scope that contains it.

- [[req:scope.resolution]] Every reference in the instance script, module script and template MUST be resolved with ResolveBinding(name, the scope of the reference), regardless of whether the declaration precedes the reference in source order. A resolved reference denotes the binding; the runtime value is that of the binding's variable at the time of evaluation.
- [[req:scope.global]] A reference for which ResolveBinding returns unresolved (and that is not a store subscription, see [[ref:sec-store-subscriptions]], or a rune name, see [[ref:sec-runes]]) is a **global reference**. When evaluated, it MUST be resolved against the global object as an ECMAScript reference with an unresolvable base in the global environment would be: a property of the global object is read, and a missing property throws a `ReferenceError`.

> NOTE: The template is not an ECMAScript scope, but [[ref:scope.resolution]] gives it the same lexical behavior: template expressions see the bindings of the scopes that enclose them, and nothing else.

## Runtime semantics {#sec-scopes-runtime}

- [[req:scope.hygiene]] Names introduced by the implementation in generated code MUST NOT be observable: a component MAY declare and reference any name that is not reserved by [[ref:sec-dollar-prefix]], and every reference to such a name MUST denote the user's binding.
- [[req:scope.hygiene-globals]] The same holds for global references: a global reference ([[ref:scope.global]]) MUST denote the property of the global object even when its name is one that the implementation uses in generated code.

A template binding whose name is `$` or starts with `$$` is accepted ([[ref:scope.dollar.unchecked]]), but such names are reserved for the implementation ([[ref:sec-dollar-prefix]]), and the runtime behavior of a component that declares one is implementation-defined.

> NOTE: In the reference implementation, a template binding named `$` collides with the namespace of its runtime helpers, and one named `$$anchor` or `$$props` collides with parameters of generated functions; the generated code then fails to load or throws when it runs.
- [[req:scope.per-instance]] Each instantiation of a component MUST create fresh variables for the bindings of the instance scope and of the template scopes. Bindings of the module scope are created once, when the module of the component is evaluated, and MUST be shared by all instances.

> EXAMPLE
>
> ```svelte
> <script module>
> 	let created = 0;
> </script>
>
> <script>
> 	created += 1;
> 	const id = created;
> </script>
>
> <p>{id}</p>
> ```
>
> Each instance renders its own `id`; `created` counts all instances.
