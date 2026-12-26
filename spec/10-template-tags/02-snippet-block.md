---
id: sec-snippet-block
title: The snippet block
---

## Syntax {#sec-snippet-block-syntax}

```grammar
SnippetBlock ::= "{" _ "#snippet" __ Identifier _ @SnippetParameters _ "}" Fragment SnippetBlockClose
SnippetBlockClose ::= "{" _ "/snippet" _ "}"
```

The abstract syntax of a snippet block consists of:

- its **name**, the `Identifier`;
- its **type parameters**, the text between `<` and `>` at the start of `@SnippetParameters`, if any (only when [TS] is true; they have no runtime semantics);
- its **parameters**, the parameter list of `@SnippetParameters` read as the formal parameters of an arrow function ([[ref:sec-external-snippet-parameters]]): a List of binding elements, each an identifier or a destructuring pattern, optionally with an initializer (a **default value**);
- its **body**, the `Fragment`.

- [[req:snippet.syntax]] An implementation MUST accept every snippet block matched by `SnippetBlock`, subject to the early errors below, including parameters with default values, destructuring patterns, a trailing comma, and white space before and after the parameter list.
- [[req:snippet.syntax.type-parameters]] When [TS] is true, the parameter list MAY be preceded by type parameters and the parameters MAY have type annotations (`{#snippet row<T>(item: T)}`); they are removed and have no effect. When [TS] is false, type parameters are rejected with `expected_token` and a parameter type annotation (`{#snippet f(text: string)}`) with `js_parse_error`; when the component matches again with [TS] true and the text matched by some external nonterminal then contains TypeScript syntax other than the type parameters (for example `{#snippet f<T>(text: T)}`, or `{#snippet f<T>(a)}{a}{/snippet}{x as any}`), the code of a rejection of type parameters is `js_parse_error` ([[ref:notation.syntax-error.ts-retry]]).

> NOTE: When [TS] is true and the text between the angle brackets is a type but not a type parameter list (`{#snippet f<1>(x)}`, `{#snippet f<string[]>(x)}`), the reference implementation reads the signature as a TypeScript type assertion on the parenthesized parameters, and then throws an internal `TypeError` without a code instead of `js_parse_error` ([[ref:notation.external.snippet-parameters.type-parameters]]). This is a defect, corrected after the pinned version by sveltejs/svelte#19686 (commit a3bf48c1c). The same reading of the signature affects an invalid parameter list after valid type parameters: `{#snippet f<T>(a b)}` is accepted, and `{#snippet f<T>(a, a)}` throws the internal error ([[ref:snippet.syntax.parameters-invalid]]). The corresponding tests are expected failures.

### Syntax error codes {#sec-snippet-block-syntax-errors}

The general block rules of [[ref:sec-blocks-syntax-errors]] apply (an unclosed snippet block is `block_unclosed`; a continuation tag directly inside a snippet body is `block_invalid_continuation_placement`). In addition:

- [[req:snippet.syntax.whitespace]] When `#snippet` is not followed by white space (`{#snippet(a)}`, `{#snippetfoo()}`), the code is `expected_whitespace`.
- [[req:snippet.syntax.name]] When no identifier follows, the code is `expected_identifier`; when the name is a template reserved word (for example `let`, `await`, `arguments`), the code is `unexpected_reserved_word` ([[ref:sec-identifier-syntax-errors]]).
- [[req:snippet.syntax.parameters-required]] The parameter list is required: when the name is not followed (after optional white space and optional type parameters) by `(`, as in `{#snippet foo}`, the code is `expected_token`. When [TS] is true and the type parameters are not closed, the code is the one of bracket matching ([[ref:block.eof-in-tag]]): `unexpected_eof` for `{#snippet foo<T}{/snippet}`.
- [[req:snippet.syntax.parameters-invalid]] When the parameter list is not a valid arrow function parameter list (for example a duplicate parameter name, or `await` used as a parameter), the code is `js_parse_error`, or `expected_token` if steps 5 and 6 of [[ref:sec-externalsnippetparameters]] do not find its closing `)`, as in `{#snippet foo(a b}`.

## Static semantics: early errors {#sec-snippet-block-early-errors}

- [[req:snippet.opening-whitespace]] In runes mode, it is a compile error with code `block_unexpected_character` if white space occurs between `{` and `#` in the opening tag of a snippet block. White space between `{` and `/` of the closing tag is allowed; in legacy mode both are allowed.
- [[req:snippet.rest-parameter]] It is a compile error with code `snippet_invalid_rest_parameter` if the last parameter of a snippet block is a rest element (`...name`). A rest element inside a destructuring pattern of a parameter (`{#snippet f({ a, ...rest })}`, `{#snippet f([a, ...rest])}`) is allowed.
- [[req:snippet.parameter-assignment]] It is a compile error with code `snippet_parameter_assignment` if a name bound by a parameter of a snippet block (including a name bound inside a destructuring pattern) is the target of an assignment expression, of an update expression, or of a `bind:` directive ([[ref:sec-bind-directive]]), anywhere in the snippet body. Assigning to a property of a parameter (`item.done = true`) is not an assignment to the parameter and is allowed. The target can be the left operand of an assignment expression (including a destructuring assignment pattern such as `[a] = [1]` or `({ a } = o)`) or the left side of a `for`-`in` or `for`-`of` statement.
- [[req:snippet.duplicate]] The name of a snippet block and the names of its parameters are subject to [[ref:scope.duplicate]] and [[ref:scope.top-level-namespace]]: two snippet blocks of the same name in one fragment, or a parameter name that is also declared at the top level of the body (by a const tag, a declaration tag or a snippet block), are rejected with `declaration_duplicate`. Two parameters that bind the same name make the parameter list invalid, which is `js_parse_error` ([[ref:snippet.syntax.parameters-invalid]]).

> NOTE: The reference implementation rejects only an assignment or update expression whose target is the parameter identifier itself, and `bind:`. It accepts a destructuring assignment and a `for`-`in`/`for`-`of` head that target a parameter, and then emits JavaScript that fails to load with a `SyntaxError` (`[a()] = [1]`). This is a defect of the reference implementation: the error exists for every reassignment ("Cannot reassign or bind to snippet parameter", commit a09289984, sveltejs/svelte#11168), and the same check for constants does look into destructuring patterns.

> NOTE: Snippets passed to components have further early errors, see [[ref:sec-snippets-children-early-errors]]. The `block_empty` warning ([[ref:block.empty]]) applies to the body of a snippet block.

## Static semantics: scoping {#sec-snippet-block-scoping}

The scoping rules of snippet blocks are given by [[ref:sec-template-declarations]] and [[ref:scope.snippet]]: the name is declared in the scope of the fragment that contains the block, and the parameters in the snippet scope. Because a binding is visible in its whole declaring scope, a snippet can be referenced before the snippet block in the same fragment, by itself (recursion), and by other snippets of the same fragment (mutual recursion).

- [[req:snippet.scope.hoisting]] A render tag or expression that occurs before a snippet block in the same fragment (or in a fragment nested in it) MUST be able to reference the snippet.
- [[req:snippet.scope.recursion]] A snippet MUST be able to render itself, and two snippets declared in the same fragment MUST be able to render each other.
- [[req:snippet.scope.closure]] The body of a snippet MUST be able to reference every binding visible at the snippet block, including bindings of the instance script, each block contexts and const tags of enclosing fragments; it sees their current values each time it reads them.
- [[req:snippet.scope.not-outside]] A snippet declared inside an element, a block branch or another snippet MUST NOT be visible outside the fragment that contains it; a reference from outside resolves to an outer binding of the same name, or to a global. An attribute in the start tag of an element or component is outside the content of that element or component. For a snippet at the top level of the body of an each block, [[ref:scope.each]] says what the key expression and the context pattern see.

> NOTE: The reference implementation violates [[ref:snippet.scope.not-outside]] in server rendering: a snippet declared inside a regular element is visible in the enclosing fragment and replaces an outer snippet of the same name there. Client rendering conforms. Two snippets of the same name in sibling elements also collide: the last one is rendered in both, or, inside a block, the server output fails to load with a `SyntaxError`. This is a defect of the reference implementation: the documentation limits a snippet to its lexical scope, and the same collision between `failed` snippets was fixed as a bug in sveltejs/svelte#18593.

> NOTE: In the output of the reference implementation, for the client and the server, an attribute in the start tag of a component sees the snippets in the content of the component ([[ref:sec-annex-f-snippet-component-attribute]]).

A snippet block at the top level of the root fragment is visible in the instance script ([[ref:scope.top-level-snippet]]).

## Static semantics: exported snippets {#sec-snippet-block-exports}

A snippet can be exported from the component's module by an export specifier of the module script (`export { name }` or `export { name as alias }`) ([[ref:source.export.snippet]]).

### IsExportableSnippet ( snippet [ , visited ] ) {#sec-isexportablesnippet}

```algorithm
IsExportableSnippet(snippet, visited)
1. If visited is not present, set visited to a new empty List.
2. If snippet is not a direct child of the root fragment of the component, return false.
3. For each identifier reference r in the parameters and body of snippet, do
   a. Let binding be the binding that r resolves to ([[ref:sec-resolvebinding]]).
   b. If binding is unresolved (a global), continue.
   c. If binding is declared in the module scope (by the module script, or by an import declaration of either script), continue. A store subscription `$name` ([[ref:sec-store-subscriptions]]) is a binding of the instance scope even when `name` is declared in the module scope, and so are `$$props` and `$$restProps` in legacy mode ([[ref:legacy.props.dollar-props-scope]]).
   d. If binding is declared inside snippet (a parameter, or a declaration of its body), continue.
   e. If binding is declared by a snippet block s at the top level of the root fragment, then
      i. If s is an element of visited, continue.
      ii. Append s to visited.
      iii. If IsExportableSnippet(s, visited) is true, continue.
   f. Return false.
4. Return true.
```

- [[req:snippet.export.valid]] When IsExportableSnippet(snippet) is true, an export specifier of the module script that names the snippet MUST be accepted, and the named export of the component's module MUST be the snippet value; it can be rendered by another component with a render tag.
- [[req:snippet.export.invalid]] It is a compile error with code `snippet_invalid_export` if an export specifier of the module script names a snippet block for which IsExportableSnippet is false, for example a snippet that references a binding of the instance script (directly or through another snippet), a declaration tag or const tag of the root fragment, or a snippet that is not at the top level of the root fragment.

- [[req:snippet.export.module-visible]] A snippet block s whose name does not start with `$` ([[ref:scope.top-level-snippet-dollar]]) and for which IsExportableSnippet(s) is true MUST also be a binding of the module scope, unless the module script or an import declaration declares the name (that binding then stays the one of the module scope, [[ref:scope.top-level-snippet-shadows-module]]): a reference to its name in the module script (not only in an export specifier) resolves to the snippet (for example `export const x = typeof foo` in the module script yields `"function"`). For any other snippet block, a reference in the module script does not resolve to the snippet; it resolves as it would if the snippet block did not exist (to a module-scope binding of that name, or to a global).

- [[req:snippet.export.instance]] A snippet block at the top level of the root fragment MAY be named by an export specifier of the instance script (`<script>export { foo };</script>`), whether or not IsExportableSnippet is true. The instance exports of the component ([[ref:sec-component-instance-exports]]) then have a property of that name whose value is the snippet of that instance; it can be rendered by another component with a render tag (for example a parent that obtains the exports with `bind:this`).

> NOTE: An exported snippet is evaluated once per module, not once per component instance; this is why it cannot depend on per-instance bindings.

## Runtime semantics: snippet values {#sec-snippet-values}

Evaluating a reference to a snippet block yields a **snippet**, a function object. Its behavior when called is implementation-defined, except as follows; a snippet is meant to be rendered by a render tag ([[ref:sec-render-tag]]), passed as a prop ([[ref:sec-snippets-children]]), or stored and passed around as a value.

- [[req:snippet.value.function]] `typeof` of a snippet MUST be `"function"`.
- [[req:snippet.value.identity]] Within one instance of the fragment that declares a snippet block, every evaluation of the snippet's name MUST yield the same value.
- [[req:snippet.value.direct-call]] In development mode, on the client and on the server, calling a snippet directly from JavaScript with arguments that a render tag would not pass (for example `snippet()` from an event handler, or from the instance script during server rendering) MUST throw a runtime error with code `invalid_snippet_arguments`.
- [[req:snippet.value.stringify]] In development mode, on the client and on the server, converting a snippet to a string (for example by writing `{snippet}` in an expression tag instead of `{@render snippet()}`) MUST throw a runtime error with code `snippet_without_render_tag`.

> NOTE: The reference implementation does not check the arguments of the implicit `children` snippet that is made from the content of a component element: calling it directly throws a `TypeError` of the generated code ([[ref:sec-annex-f-children-direct-call]]).

Outside development mode, the result of calling a snippet directly or of converting it to a string is implementation-defined (Annex E).

## Runtime semantics: client {#sec-snippet-block-runtime}

### RenderSnippet ( snippet, anchor, argumentThunks ) {#sec-rendersnippet}

*argumentThunks* is a List of abstract closures with no parameters; each evaluates one argument expression of the render tag in the scope of the render tag. RenderSnippet is performed inside an effect created by the render tag ([[ref:sec-renderrendertag]]).

```algorithm
RenderSnippet(snippet, anchor, argumentThunks)
1. Let block be the snippet block that snippet was created from.
2. Let scope be a new snippet scope whose parent is the scope that snippet closes over.
3. For each parameter p of block, with index i, do
   a. Let thunk be argumentThunks[i] if i < the number of elements of argumentThunks, otherwise an abstract closure that returns undefined.
   b. For each name n bound by p, bind n in scope to a reactive read: reading n evaluates thunk() and, if the result is undefined and p has a default value, takes the current value of the default value instead, then applies the destructuring pattern of p (if any), and returns the value that the pattern assigns to n. The default value is evaluated in scope as a derived (CreateDerived, [[ref:sec-derived]]): it is evaluated again when the signals that it reads change, so the parameter follows them while the argument is undefined.
   c. While the default value or the destructuring pattern of p is evaluated, the names bound by p that the pattern has not initialized yet and the names bound by the parameters that follow p are in their temporal dead zone: reading one of them throws a ReferenceError, as for ECMAScript formal parameters ([ECMA-262 FunctionDeclarationInstantiation](https://tc39.es/ecma262/#sec-functiondeclarationinstantiation)), except on the client outside development mode, where such a read does not throw and its value is unspecified.
4. Instantiate the body of block before anchor, in scope ([[ref:sec-instantiatefragment]]).
5. Return unused.
```

- [[req:snippet.render.body]] Rendering a snippet MUST insert the content of its body at the position of the render tag.
- [[req:snippet.render.instances]] Each render of a snippet MUST create a new, independent instance of its body: rendering the same snippet several times creates separate DOM nodes, separate effects and separate state for declaration tags in the body.
- [[req:snippet.params.values]] Each parameter MUST be bound to the value of the corresponding argument of the render tag. A parameter without a corresponding argument has the value `undefined`.
- [[req:snippet.params.defaults]] When the value of the argument is `undefined` and the parameter has a default value, the parameter MUST have the value of the default value, evaluated in the snippet scope; the default value is not evaluated when the argument is not `undefined`.
- [[req:snippet.params.defaults-reactive]] The default value is reactive: while the argument is `undefined`, when the signals read by the default value change, the parameter MUST take the new value of the default value, and the parts of the body that read the parameter are updated in place (the body is not recreated).
- [[req:snippet.params.defaults-tdz]] On the server, and on the client in development mode, a default value that reads a parameter of the same snippet that follows it (`{#snippet f(a = b, b = 1)}`), or a name of its own parameter that is not initialized yet (`{#snippet f(a = a)}`, `{#snippet f({ a = c, c })}`), MUST throw a `ReferenceError` when it is evaluated.
- [[req:snippet.params.defaults-tdz.lazy]] On the client outside development mode, such a read is not an error: rendering the snippet MUST NOT throw a `ReferenceError` because of it. The value that the read yields is unspecified (Annex E).
- [[req:snippet.params.destructuring]] A parameter that is a destructuring pattern MUST bind its names as the ECMAScript destructuring of the argument value, including nested patterns, default values inside the pattern and rest elements inside the pattern.
- [[req:snippet.params.destructuring-nullish]] When a parameter is a destructuring pattern without a default value and its argument is `undefined` or `null` (including a missing argument), reading a name bound by the pattern MUST throw a `TypeError`, as the ECMAScript destructuring of a nullish value does.
- [[req:snippet.params.reactive]] Parameters are reactive: when the signals read by an argument expression change, every part of the body that reads the corresponding parameter MUST be updated, without recreating the body (existing DOM nodes are kept).
- [[req:snippet.destroy]] When the render tag is removed (for example because the branch that contains it is destroyed), the instance of the body MUST be destroyed: its DOM nodes are removed and its effects are destroyed, running their teardown functions.

> NOTE: On the client, defaults are lazy deriveds, and only development mode output reads them eagerly, "in order to hit any 'Cannot access x before initialization' errors"; the check is deliberately limited to development mode (compare [[ref:const.forward-reference-runes]] and sveltejs/svelte#15369). Programs must not rely on the value read outside development mode (the reference implementation yields an internal object).

> NOTE: In the client output of the reference implementation, also in development mode, a closure in a default value that reads a later parameter (`{#snippet s(f = () => b, b = 1)}`) yields an internal object when it is called after that parameter has been initialized, contrary to [[ref:snippet.params.defaults]]. This is a defect of the same kind as the one of const tags ([[ref:const.value]]), in other code and with another history; the test `10-template-tags/snippet-params-default-closure` is an expected failure on the client.

> NOTE: In the client output of the reference implementation, an array pattern whose default value reads an earlier parameter, and an array pattern inside an array pattern, read internal objects ([[ref:sec-annex-f-snippet-nested-array]]), and development mode detects only a part of the reads of [[ref:snippet.params.defaults-tdz]] ([[ref:sec-annex-f-snippet-default-later]]).

Whether the `TypeError` of [[ref:snippet.params.destructuring-nullish]] is also thrown when the snippet is rendered but none of the names bound by the pattern is read is implementation-defined (Annex E). The reference implementation throws it on the server and in development mode on the client (where it destructures every parameter when the snippet is rendered), and does not throw it on the client outside development mode. The same holds for every other exception of a default value or of a pattern: whether it is thrown when the values of the names that are read do not depend on what throws is implementation-defined (Annex E).

> NOTE: How often an argument expression is evaluated (once per read of the parameter, or once per change of its dependencies) is implementation-defined; it is not observable unless the argument expression has side effects.

## Runtime semantics: server {#sec-snippet-block-server}

- [[req:snippet.server]] On the server, rendering a snippet MUST output the HTML of its body, with each parameter bound to the value of the corresponding argument (`undefined` if there is none, with default values and destructuring applied as on the client).

## Runtime semantics: hydration {#sec-snippet-block-hydration}

- [[req:snippet.hydrate]] When a component is hydrated, a rendered snippet MUST adopt the DOM nodes produced by server rendering for it; after hydration it behaves as if rendered on the client (its parameters are reactive).
