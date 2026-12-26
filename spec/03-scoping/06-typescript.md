---
id: sec-typescript
title: TypeScript
---

A component may be written with TypeScript syntax. TypeScript support is limited to syntax that can be **erased**: removing it leaves an ECMAScript program with the intended behavior. Type checking is not part of compilation: type errors are never reported, and types never affect behavior.

## Syntax {#sec-typescript-syntax}

Whether TypeScript syntax is accepted is decided by the parse parameter [TS] ([[ref:sec-typescript-parameter]]), which IsTypeScriptSource ([[ref:sec-istypescriptsource]]) computes from the source text: the first `script` start tag that has a `lang` attribute (outside HTML comments) decides, and [TS] is true when the value of that attribute is `ts` (`lang="ts"`, `lang='ts'` or the unquoted `lang=ts`).

- [[req:ts.lang]] When [TS] is true, the instance script, the module script and every template expression MUST be parsed as TypeScript: the external nonterminals `@Program`, `@Expression`, `@EachBlockExpression`, `@Pattern`, `@SnippetParameters` and `@LexicalDeclaration` accept the TypeScript extensions of their ECMAScript syntax.
- [[req:ts.lang-any-script]] [TS] is a property of the whole component: when it is true, both scripts and the template are parsed as TypeScript, whichever script carries the `lang` attribute. A `lang="ts"` attribute on a script that comes after a script start tag with another `lang` value (for example `<script module lang="js">` followed by `<script lang="ts">`) does not enable TypeScript ([[ref:source.ts.first-match]]). The attribute is found textually by [[ref:sec-istypescriptsource]], which misses it in some start tags, for example in `<script generics="A<B>" module lang="ts">` ([[ref:source.ts.lang-attribute]]).
- [[req:ts.no-lang]] When [TS] is false, TypeScript syntax (for example a type annotation or an `as` expression) is not ECMAScript syntax and MUST be rejected with code `js_parse_error`, except that a snippet block with type parameters in a component without other TypeScript syntax (`{#snippet s<T>(x)}`) is rejected with `expected_token` ([[ref:notation.external.snippet-parameters.no-ts-type-parameters]]). In particular `lang="typescript"` does not enable TypeScript.
- [[req:ts.module-file]] `compileModule` accepts ECMAScript only; TypeScript syntax in its input MUST be rejected with code `js_parse_error`.

> NOTE: Tools that compile `.svelte.ts` files remove the types before calling `compileModule`.

The TypeScript constructs that MUST be accepted when [TS] is true are those listed under [[ref:sec-typescript-erasure]] and [[ref:sec-typescript-early-errors]], in every position where TypeScript allows them, including: type annotations of variables, parameters (including destructured parameters and `this` parameters), return types, class fields; type parameters and type arguments of functions, arrow functions, classes, calls, `new` expressions and snippets (`{#snippet s<T>(x: T)}`); type annotations of each block contexts (`{#each items as item: Item}`), `{@const}` declarations, declaration tags and snippet parameters; optional markers (`x?: T`); definite assignment assertions (`let x!: T`). The precise set of TypeScript syntax accepted beyond what this chapter lists is implementation-defined.

### The `generics` attribute {#sec-typescript-generics}

- [[req:ts.generics]] The instance `script` element MAY have a `generics` attribute. Its value declares type parameters of the component for type checking tools; the compiler MUST NOT interpret it, MUST accept any value, and MUST NOT emit a warning for it, whether [TS] is true or false.

## Static semantics: early errors {#sec-typescript-early-errors}

The following TypeScript constructs are not erasable: they would need code to be generated. Each is an early error with code `typescript_invalid_feature`, wherever it occurs (either script, or a template expression), except inside an ambient declaration.

An **ambient declaration** is a declaration of a variable, a function, a class, a namespace or a module with the modifier `declare` (with or without `export`), or `declare global`. It needs no code and is erased as a whole ([[ref:ts.erase.declarations]]), so nothing that it contains is one of these errors: `declare class C { accessor x: number }` and a decorator in the body of a `declare class` are accepted. A class field with the modifier `declare` is not an ambient declaration: a decorator on it is an error.

- [[req:ts.invalid.enum]] An enum declaration, including `const enum` and `declare enum`. Whether an exported `declare enum` (`export declare enum E { A }`, `export declare const enum E { A }`) is rejected or erased is implementation-defined (Annex E).
- [[req:ts.invalid.parameter-property]] A parameter property: a parameter of a class `constructor` that has an accessibility modifier (`public`, `private`, `protected`), `readonly`, or `override`.
- [[req:ts.invalid.decorator]] A decorator, on a class, a class member or a parameter.
- [[req:ts.invalid.accessor]] An `accessor` class field (auto-accessor).
- [[req:ts.invalid.namespace]] A `namespace` or `module` declaration without the `declare` modifier whose body contains anything other than type declarations (interfaces, type aliases, `declare` declarations, and nested namespaces that satisfy this rule). The body of a `declare namespace`, `declare module` or `declare global` declaration is ambient and is erased whatever it contains.

> NOTE: The reference implementation also rejects a `declare namespace`, `declare module` or `declare global` declaration whose body contains a declaration without its own `declare` modifier (for example `declare module 'x' { export const y: number; }`, or the common global augmentation `declare global { var foo: number }`), although such a declaration is ambient. This is a defect of the reference implementation: the check was added by sveltejs/svelte#12982 (commit 194570dc7), whose test for it is a namespace without `declare`, and whose discussion states that `declare module` should be stripped. A body that contains only functions without `declare` (`declare module 'x' { function f(): void }`) is accepted.

> NOTE: The reference implementation fails with an internal error (a `TypeError`, with no error code) on a namespace or module declaration with a dotted name, such as `namespace A.B { export type T = 1 }` or `declare namespace A.B { type T = 1 }`, instead of erasing it. This is a defect of the reference implementation: the `TSModuleDeclaration` visitor that sveltejs/svelte#12982 (commit 194570dc7) added to strip such namespaces assumes that the body is a list of statements, but for a dotted name it is a nested declaration.

> NOTE: The reference implementation accepts `override` alone on a constructor parameter and erases it, which drops the parameter property that TypeScript creates. This is a defect of the reference implementation: the same defect for `readonly` was reported as sveltejs/svelte#14152 and fixed in sveltejs/svelte#14153 (commit 507706169).

## Erasure {#sec-typescript-erasure}

The behavior of a component that uses TypeScript is the behavior of the ECMAScript component obtained by the following removals. Nothing else changes.

- [[req:ts.erase.annotations]] Type annotations, return type annotations, type predicates and assertion signatures, type parameter lists, type argument lists, optional markers, definite assignment assertions, `this` parameters, the `implements` clause, and the modifiers `public`, `private`, `protected`, `readonly`, `override`, `abstract` and `declare` MUST be removed. A field with the modifiers `public`, `private`, `protected`, `readonly` or `override` remains a field (it is still defined on the instance); abstract and `declare` members are removed entirely ([[ref:ts.erase.declarations]]).
- [[req:ts.erase.expressions]] An `as` expression, a `satisfies` expression, a non-null assertion (`x!`), an angle-bracket type assertion (`<T>x`) and an instantiation expression (`f<T>`) MUST evaluate to the value of their operand, with no other effect.
- [[req:ts.erase.declarations]] Interface declarations, type alias declarations, `declare` declarations of variables, functions, classes, modules, namespaces and `declare global` (a `declare enum` is an early error, [[ref:ts.invalid.enum]]), namespaces that contain only type declarations, overload signatures (of functions, and of methods, static methods and constructors in a class body), abstract methods, abstract property declarations, index signatures, and class fields with the `declare` modifier MUST be removed. A removed `declare` or abstract field is not defined on instances.

> NOTE: The reference implementation does not remove abstract property declarations (it emits `abstract x;`) or the overload signatures of methods and constructors (it emits `m(a);`). The generated code is not valid ECMAScript and fails to load; in runes mode, the overload signatures of one method are instead rejected with `duplicate_class_field`. These are defects of the reference implementation: the corresponding defects were fixed for abstract methods (sveltejs/svelte#15260, sveltejs/svelte#15267, commit 21dadfc99), for `declare` fields (sveltejs/svelte#16152, sveltejs/svelte#16154, commit 36315fece) and for function overloads (sveltejs/svelte#14455, sveltejs/svelte#14458, commit d6fc176fc).
- [[req:ts.erase.imports]] An `import type` declaration and an `export type` declaration (including `export type * from '...'` and `export type * as ns from '...'`) MUST be removed entirely. In an import or export declaration with named specifiers, the specifiers marked `type` MUST be removed; if there was such a specifier and none remains, the whole declaration MUST be removed, so that the imported module is not loaded by it. A declaration that is written with an empty list and without `type` (`import {} from './a.js'`, `export {} from './a.js'`) contains no TypeScript syntax and MUST be kept, so that the module is loaded.

> NOTE: The reference implementation removes an export declaration that is written with an empty list and a source (`export {} from './a.js'`) when [TS] is true, and keeps the import declaration of this form. It rejects a wrapped target in the head of a `for-of` or `for-in` statement, such as `for ((a as any) of xs)`, with `js_parse_error`, although TypeScript accepts it ([[ref:ts.erase.expressions]]). Both are defects of the reference implementation (Annex F).

> NOTE: The reference implementation fails with an internal error on a class index signature (`[key: string]: T`) instead of erasing it. This is a defect of the reference implementation: `remove_typescript_nodes.js` does not remove the index signature but deletes its type annotation, and the printer then fails. The documentation states that all type-only features are supported.

- [[req:ts.erase.static]] The static semantics of this chapter (scopes, references, the checks of [[ref:sec-dollar-prefix]], [[ref:sec-assignments]] and [[ref:sec-scopes-early-errors]], and the classification of [[ref:sec-store-subscription-classification]]) MUST be applied to the program after the removals above. In particular, an identifier in a type position (a type annotation, a type alias, a `typeof` type query, a type argument) is not a reference: `let x: typeof $count` neither subscribes to a store nor is a `global_reference_invalid` error, and `let y: typeof arguments` is not an `invalid_arguments_usage` error. An assignment target wrapped in an `as` expression, a `satisfies` expression, a non-null assertion or a type assertion is checked as its operand (AssignedNames step 2, [[ref:sec-assignednames]]).

TypeScript syntax that is neither erasable nor listed under [[ref:sec-typescript-early-errors]], such as `import x = require(...)` and `export = x`, is not supported; whether a component that uses it is rejected is implementation-defined.
