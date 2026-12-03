---
id: sec-dollar-prefix
title: Reserved names
---

Names that start with `$` are reserved: `$name` denotes a store subscription ([[ref:sec-store-subscriptions]]) or a rune ([[ref:sec-runes]]), and names that start with `$$` are reserved for the implementation (`$$props`, `$$restProps` and `$$slots` are defined by Annex B and [[ref:sec-props-rune]]). This clause defines which declarations and references of such names are rejected.

## Static semantics: early errors {#sec-dollar-prefix-early-errors}

### CheckDeclaredName ( binding ) {#sec-checkdeclaredname}

The abstract operation CheckDeclaredName is applied to every binding when it is declared, with the restrictions given by the requirements below.

```algorithm
CheckDeclaredName(binding)
1. If binding is declared by a function parameter (including a rest parameter and the identifiers of a destructuring parameter), return unused.
2. If binding is declared by a type-only import (`import type { $T } from '...'`, or a specifier written `type $T`), return unused.
3. Let name be the name of binding.
4. If name is `$`, throw a compile error with code `dollar_binding_invalid`.
5. If the first code unit of name is `$`, throw a compile error with code `dollar_prefix_invalid`.
6. Return unused.
```

- [[req:scope.dollar.binding]] It is an early error with code `dollar_binding_invalid` if CheckDeclaredName is applied to a binding named `$`.
- [[req:scope.dollar.prefix]] It is an early error with code `dollar_prefix_invalid` if CheckDeclaredName is applied to a binding whose name starts with `$` and is not `$`. This includes names that start with `$$`.
- [[req:scope.dollar.depth]] CheckDeclaredName MUST be applied to every binding of the instance script, the module script and a module whose declaring scope `s` satisfies FunctionDepth(`s`) ≤ 1 ([[ref:sec-functiondepth]]). This covers: the top level of both scripts (including blocks, `for` heads and `catch` parameters that are not inside a function body), imports, function and class names at those levels, the names of function expressions that occur outside any function body of the instance script, and, in the module script and in a module, declarations in the body of a top-level function.
- [[req:scope.dollar.runes-declarations]] In runes mode, and in a module, CheckDeclaredName MUST additionally be applied to every binding declared by a variable declarator (`var`, `let`, `const`, including a declaration tag), a function declaration or a class declaration, at any depth.
> NOTE: The reference implementation looks up the name of a function declaration that is not at depth 1 from the scope of the function itself. When one of the function's own parameters has the same name, it finds the parameter binding, which is exempt, and does not reject the name: in runes mode, `function $f($f) {}` and `function $($) {}` inside a function body are accepted. This is a defect of the reference implementation: the `FunctionDeclaration` visitor added by sveltejs/svelte#13261 (commit d9369d8e3) means to check the name of the function, and that pull request states that defining a `$`-prefixed variable at least one level deep into a function "should be an error" in runes mode.

- [[req:scope.dollar.class-expression]] The name of a class expression is reserved in the same way as a reference. In a component, it is an early error if the name starts with `$` and does not resolve to a binding from the scope that contains the class expression. The error code is the one that this specification gives to a reference with that name at that position ([[ref:scope.dollar.global-reference]], [[ref:sec-classifydollarreferences]], [[ref:sec-runes]]), in the component that has that one additional reference, including for the determination of its mode (the name counts as an identifier reference in step 7 of [[ref:sec-determinecomponentmode]]); if such a reference is not an error, the code is `dollar_prefix_invalid`. For example, with no runes option, `const c = class $state {};` in the instance script puts the component in runes mode and is rejected with `rune_missing_parentheses`. In a module, it is an early error only if such a reference is an error, with the same code.

> NOTE: For example, with no declaration of `foo` or `C`, and when the runes option is not `false`, `class $foo {}` in the instance script is rejected with `global_reference_invalid`, and `class $C {}` in the module script with `store_invalid_subscription`. Where a reference with that name would be a store subscription, as for `class $C {}` in the instance script, the reference implementation reports no error and rewrites the class name to `class $C() {}`, which fails to load (Svelte 4 emitted a valid class). This is a defect of the reference implementation; that the remedy is an early error rather than acceptance is inferred from the treatment of function expressions. It has the same cause as the one described under [[ref:scope.class-expression]]; sveltejs/svelte#13261 (commit d9369d8e3) extended the check of declared names in runes mode but not to class expressions.

- [[req:scope.dollar.params-exempt]] Parameters of functions, methods and arrow functions MAY have names that start with `$`, at any depth and in either mode.
- [[req:scope.dollar.type-import-exempt]] Type-only imports MAY have names that start with `$`.
- [[req:scope.dollar.unchecked]] Bindings that are not covered by [[ref:scope.dollar.depth]] or [[ref:scope.dollar.runes-declarations]] are not checked and MAY start with `$`. In particular, each context and index names, snippet names and parameters, `{@const}` names, `{:then}` and `{:catch}` names, `let:` directive names, and (in legacy mode) any declaration inside a function body of the instance script. The runtime behavior of a component with a template binding named `$` or starting with `$$` is implementation-defined ([[ref:sec-scopes-runtime]]).

> NOTE: The depth limit preserves Svelte 4 behavior, where `$`-prefixed names were allowed below the top level of the component. A `$`-prefixed template binding shadows the store subscription of the same name: inside `{#each items as $item}`, `$item` denotes the each item.

### Global references {#sec-dollar-global-references}

- [[req:scope.dollar.global-reference]] It is an early error with code `global_reference_invalid` if a component or a module contains a reference whose name is `$`, or starts with `$$` and is not `$$props`, `$$restProps` or `$$slots`, and that reference does not resolve to a binding (ResolveBinding returns unresolved).

> NOTE: A global variable with such a name can still be read as a property: `globalThis.$`. A reference `$name` with any other name is a store subscription or a rune; see [[ref:sec-store-subscription-classification]], which also defines when `$name` with an undeclared `name` is a `global_reference_invalid` error.
