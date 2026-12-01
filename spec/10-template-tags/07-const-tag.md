---
id: sec-const-tag
title: The const tag
---

## Syntax {#sec-const-tag-syntax}

```grammar
ConstTag ::= "{" _ "@const" __ @Pattern _ "=" _ @Expression _ "}"
```

The **pattern** of a const tag is the `@Pattern` (an identifier or a destructuring pattern, with an optional type annotation when [TS] is true) and its **initializer** is the `@Expression`.

- [[req:const.syntax]] An implementation MUST accept every const tag matched by `ConstTag`, subject to the early errors below, including destructuring patterns and a parenthesized sequence expression as initializer.

Syntax errors use the defaults of [[ref:sec-grammar-notation-syntax-errors]]; in particular a missing `=` (`{@const x}`) and a `;` after the initializer (`{@const x = 1;}`) are `expected_token`, and a type annotation when [TS] is false is `js_parse_error`.

## Static semantics: early errors {#sec-const-tag-early-errors}

- [[req:const.sequence]] It is a compile error with code `const_tag_invalid_expression` if the initializer is a sequence expression that is not enclosed in parentheses (as in `{@const a = 1, b = 2}`). A const tag declares exactly one pattern. Comments are not parentheses: `{@const a = /* ( */ 1, 2}` is rejected.

> NOTE: The reference implementation decides whether the sequence is parenthesized by looking for a `(` in the source text between `=` and the start of the initializer, so a comment that contains `(` there makes it accept an unparenthesized sequence. This is a defect of the reference implementation.

- [[req:const.placement]] It is a compile error with code `const_tag_invalid_placement` if a const tag is not a direct child of the fragment of one of: an if block (any branch, including `{:else if}` and `{:else}`), an each block (body or `{:else}`), an await block (any branch), a key block, a snippet block, a component element (a component or `svelte:component`; not `svelte:self`), `svelte:fragment`, `svelte:boundary`, or a regular element or `svelte:element` that has a `slot` attribute (Annex B). In particular, a const tag at the top level of the root fragment, directly inside a regular element or `svelte:element` without a `slot` attribute, or directly inside `svelte:head`, is rejected.
- [[req:const.runes-in-initializer]] A rune call of `$state`, `$state.raw`, `$derived` or `$derived.by` as the initializer of a const tag is rejected with `state_invalid_placement` ([[ref:state.placement.const-tag]]); `$props()` is rejected with `props_invalid_placement`; `$props.id()` is rejected with `props_id_invalid_placement` (although it is allowed as the initializer of a variable declaration at the top level of the instance script); `$bindable()` is rejected with `bindable_invalid_location`; `$effect` and `$effect.pre` are rejected with `effect_invalid_placement`. Any other rune is allowed or rejected in the initializer exactly as in the initializer of a variable declaration of the instance script (for example `$state.snapshot(...)`, `$effect.tracking()`, `$effect.pending()` and `$inspect(...)` are allowed).
- [[req:const.assignment]] The bindings declared by a const tag are constant: an assignment to one of them is rejected with `constant_assignment`, and binding to one with `bind:` with `constant_binding` ([[ref:sec-assignments-early-errors]]).
- [[req:const.cycle]] In legacy mode, it is a compile error with code `const_tag_cycle` if the const tags that are direct children of one fragment have cyclic dependencies, that is, if following the references of their initializers to bindings declared by const tags of the same fragment leads back to the starting const tag. This applies to every fragment in which const tags are allowed, including the content of `svelte:boundary`.
- In runes mode, the opening tag is subject to [[ref:render.special.opening-whitespace]].

## Static semantics: scoping {#sec-const-tag-scoping}

The names of the pattern are declared in the scope of the fragment that contains the const tag ([[ref:sec-template-declarations]]). They are visible in the whole fragment, including nodes that precede the const tag.

## Runtime semantics: client {#sec-const-tag-runtime}

### EvaluateConstTags ( fragment ) {#sec-evaluateconsttags}

```algorithm
EvaluateConstTags(fragment)
1. Let tags be the const tags and declaration tags that are direct children of fragment, in source order.
2. If the component is in legacy mode, set tags to LegacyTagOrder(tags).
3. For each element t of tags, do
   a. If t is a declaration tag, perform ? EvaluateDeclarationTag(t) ([[ref:sec-evaluatedeclarationtag]]) and continue.
   b. Let d be CreateDerived(a closure that evaluates the initializer of t and returns the result).
   c. Bind each name n of the pattern of t to a reactive read: reading n performs Get(d), destructures the result with the pattern of t, and returns the value assigned to n.
4. Return unused.
```

EvaluateConstTags is performed when an instance of the fragment is created, before the other nodes of the fragment are instantiated.

### LegacyTagOrder ( tags ) {#sec-legacytagorder}

```algorithm
LegacyTagOrder(tags)
1. Let result be a new empty List.
2. Let Visit be an abstract closure with parameter t that performs the following steps:
   a. If t is an element of result, return unused.
   b. If t is a const tag, then for each const tag u of tags whose bindings the initializer of t references, in the order of the first reference to a binding of u in the initializer of t (source text order of the references within the initializer, including references inside functions), perform Visit(u).
   c. Append t to result.
   d. Return unused.
3. For each element t of tags, in order, perform Visit(t).
4. Return result.
```

Because cycles are rejected ([[ref:const.cycle]]), Visit terminates. A const tag is moved earlier only when a const tag that precedes it references it, and then before that const tag; declaration tags are never moved for their own references. For example, with `{@const a = b + c}{@const c = 1}{@const b = 2}` the order is `b`, `c`, `a`: `b` is referenced first in the initializer of `a`.

- [[req:const.value]] Each name of the pattern MUST have the value that destructuring the value of the initializer with the pattern assigns to it (for an identifier pattern, the value of the initializer).
- [[req:const.reactive]] A const tag is a derived ([[ref:sec-derived]]): when the signals read by its initializer change, the bindings MUST have the new value the next time they are read, and the parts of the fragment that read them are updated.
- [[req:const.lazy]] The initializer is evaluated at the latest when one of the bindings is first read, and at most once per change of its dependencies.
- [[req:const.before-use]] A binding of a const tag MUST be readable from nodes of the fragment that precede the const tag.
- [[req:const.legacy-order]] In legacy mode, a const tag MUST be able to reference a const tag of the same fragment that follows it. This applies to every fragment in which const tags are allowed, including the content of `svelte:boundary`.

> NOTE: In the client output of the reference implementation, the const tags that are direct children of `svelte:boundary` are neither reordered nor checked for cycles in legacy mode (server output is). An earlier const tag then reads an internal object instead of the value of a later one (`[object Object]1` instead of `2`), and a cycle compiles without `const_tag_cycle` when compiling for the client. This is a defect of the reference implementation.
- [[req:const.forward-reference-runes]] In runes mode, the const tags of a fragment are evaluated in source order: when the initializer of a const tag reads a binding of a const tag of the same fragment that follows it before that binding has been initialized, a `ReferenceError` MUST be thrown, as for a `const` declaration in its temporal dead zone.

A closure in an initializer that refers to a later const tag of the same fragment is not a read: when the closure is called after the later const tag has been initialized, it sees the later binding's value (`{@const a = () => b}{@const b = 1}` followed by `{a()}` yields `1`).

> NOTE: The reference implementation does not throw for [[ref:const.forward-reference-runes]] on the client outside development mode: the earlier const tag reads an internal object instead of the later binding's value (the observed output is for example `[object Object]`). A reference inside a closure to a later const tag also reads that internal object on the client, in development mode too, so the closure example above yields `[object Object]`. Server rendering conforms. This is a defect of the reference implementation.

Whether the initializer of a const tag whose bindings are never read is evaluated at all is implementation-defined (Annex E).

## Runtime semantics: server {#sec-const-tag-server}

- [[req:const.server]] On the server, the initializer of each const tag MUST be evaluated once, in the order of EvaluateConstTags, when the fragment is rendered, and the bindings have the resulting values.
