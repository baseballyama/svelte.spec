---
id: sec-declaration-tag
title: The declaration tag
---

## Syntax {#sec-declaration-tag-syntax}

```grammar
DeclarationTag ::= "{" _ @LexicalDeclaration _ "}"
```

The **declaration** of a declaration tag is the `let` or `const` declaration matched by `@LexicalDeclaration` ([[ref:sec-external-lexical-declaration]]); it can have several declarators, destructuring patterns, a declarator without initializer (`let` only), type annotations when [TS] is true, and a trailing `;`.

- [[req:decl.syntax]] An implementation MUST accept every declaration tag matched by `DeclarationTag`, subject to the early errors below.
- [[req:decl.syntax.not-declaration]] A tag is not a declaration tag, and is read as an expression tag ([[ref:sec-expression-tag]]), if its content does not start with the word `let`, `const` or `type` (for example `{letter}`), or if the statement parsed from that position is an expression statement (for example `{type}` or `{type = 1}`, where `type` is a variable).

Syntax errors use the defaults of [[ref:sec-grammar-notation-syntax-errors]]; in particular `{const x}` (a `const` declaration without initializer) and `{let}` are `js_parse_error`, and two declarations in one tag (`{let a = 1; let b}`) are `expected_token`.

## Static semantics: early errors {#sec-declaration-tag-early-errors}

- [[req:decl.invalid-type]] It is a compile error with code `declaration_tag_invalid_type` if the content of a tag (after `{` and optional white space):
  - starts with the word `var`, `interface` or `enum`, that is, one of these followed by a code point that is not an *IdentifierPart*, or by the end of the source; or
  - starts with the word `let`, `const` or `type`, and the ECMAScript statement (TypeScript statement when [TS] is true) parsed from that position is neither an expression statement nor a `let` or `const` variable declaration. This includes a labeled statement (`{type: 1}`, which therefore is not an expression tag), a TypeScript type alias declaration (`{type T = string}`) and a TypeScript `const enum` declaration (`{const enum E { A }}`).
- [[req:decl.legacy]] It is a compile error with code `declaration_tag_no_legacy_mode` if a declaration tag occurs in a component in legacy mode that is not an unmarked legacy component ([[ref:sec-unmarked-legacy]], [[ref:mode.unmarked.declaration-tag]]). For example, a `runes: false` compile option or `svelte:options` attribute, a labeled statement (not only `$:`) at the top level of the instance script, an exported `let` binding (`export let a` or `let a; export { a }`), or a reference to `$$props` or `$$restProps` marks the component. An unmarked component without runes accepts declaration tags.
- [[req:decl.runes]] The initializer of a declarator MAY be a call of `$state`, `$state.raw`, `$derived` or `$derived.by` ([[ref:sec-state-declarations]], [[ref:sec-derived]]). A call of `$props`, `$props.id`, `$bindable`, `$effect` or `$effect.pre` as an initializer is rejected with the code that the corresponding rune specifies for an invalid placement (`props_invalid_placement`, `props_id_invalid_placement`, `bindable_invalid_location`, `effect_invalid_placement`). Any other rune is allowed or rejected exactly as in the initializer of a variable declaration of the instance script: for example `$state.snapshot(...)`, `$effect.tracking()` and `$inspect(...)` are allowed, and a `$state` call nested in a larger expression (`{const x = 1 + $state(0)}`) is rejected with `state_invalid_placement`.
- [[req:decl.const-assignment]] The bindings of a `const` declaration tag are constant: assigning to one is rejected with `constant_assignment` ([[ref:sec-assignments-early-errors]]).
- [[req:decl.const-binding]] Binding to a binding of a `const` declaration tag with `bind:` (including one initialized with `$state` or `$derived`) is rejected with `constant_binding` ([[ref:sec-assignments-early-errors]]).
- [[req:decl.await.option]] When `experimental.async` is not enabled, it is a compile error with code `experimental_async` if the initializer of a declarator of a declaration tag (including the argument of a `$derived` call there) contains an `await` expression that is not inside a function ([[ref:sec-async-enabling-early-errors]]).
- The names declared by declaration tags are subject to [[ref:scope.duplicate]] and [[ref:scope.top-level-namespace]] (`declaration_duplicate`).

> NOTE: The first case of [[ref:decl.invalid-type]] is checked on the source text before the declaration is parsed. The reference implementation uses the regular expression `\b` to detect the end of the keyword, which treats only ASCII letters, digits and `_` as word characters. It therefore also matches between `var` and `$` or a non-ASCII *IdentifierPart*, and rejects the valid expression tags `{var$}` and `{varé}` (where `var$` and `varé` are variables). This specification requires that they be read as expression tags; the reference behavior is a defect, introduced with declaration tags (commit 59d3a36f8, sveltejs/svelte#18282, svelte 5.56.0; svelte 5.55.0 accepts both tags). The same class of error for expressions that start with `type` was fixed as a bug in sveltejs/svelte#18330.

## Static semantics: warnings {#sec-declaration-tag-warnings}

A binding declared by a declaration tag is **locally referenceable** if it is declared with `$derived` or `$derived.by`, with `$state.raw`, or with `$state` under the conditions of [[ref:state.warn.referenced-locally]] and [[ref:state.warn.referenced-locally-object]] (it is reassigned, or its argument is statically non-proxyable, such as a primitive literal).

- [[req:decl.warn.referenced-locally]] In runes mode, the compiler MUST emit a warning with code `state_referenced_locally` for each read of a locally referenceable binding B declared by a declaration tag D, that is not inside a nested function, inside the argument of a `$derived` call, inside an argument of an `$inspect(...)` call ([[ref:state.warn.referenced-locally-inspect]]) nor inside a fallback value of a `$props()` pattern ([[ref:state.warn.referenced-locally-props-fallback]]), and that occurs in either:
  - a declarator of a declaration tag that is a direct child of the same fragment as D: its initializer (including the argument of a `$state` call there), or a default value or a computed key of its pattern; or
  - the initializer of a const tag anywhere in the component, when D is a direct child of the root fragment.

  No other read of B in the template (an expression tag, an attribute, a declaration tag in a nested fragment, the pattern of a const tag, a const tag when D is not at the top level of the root fragment) causes the warning, and reads of state declared in the instance script from declaration tags and const tags do not cause it. Whether a read that precedes D in source order causes the warning is implementation-defined (Annex E), as it is for the bindings of a script ([[ref:sec-annex-e-04-state]]).

> NOTE: This refines [[ref:state.warn.referenced-locally-closure]], which says that references in the template outside any function do not cause the warning. The rule follows how the reference implementation counts function depth: a declaration tag is analyzed at the depth of its fragment (block branches, snippets and elements that contain a declaration tag are one level deeper than their parent), while a const tag is analyzed as if it were a `$derived` declared directly in the component, at the depth of the root fragment. After the pinned version, sveltejs/svelte#19477 (commit 26a7166e2, 5.60.0) extended the warning to reads of state, deriveds and props of the instance script and of enclosing fragments ([[ref:sec-annex-f-later-changes]]).

## Static semantics: scoping {#sec-declaration-tag-scoping}

The names declared by a declaration tag are declared in the scope of the fragment that contains it ([[ref:sec-template-declarations]]), which can be the root fragment, the children of an element, the content of a component, or a block branch. They are visible in the whole fragment, including the nodes that precede the tag, and in nested fragments, and shadow bindings of the same name of enclosing scopes ([[ref:scope.shadowing]]).

- [[req:decl.placement]] A declaration tag MUST be accepted as a child of any fragment in which tags are allowed: at the top level of the root fragment, inside a regular element, inside a component's content, inside every kind of block branch (including `{:else}` of if and each blocks and every branch of an await block), and inside `svelte:element`, `svelte:boundary` and `svelte:head`. This does not apply to the content of `title`, which may only contain text and expression tags (`title_invalid_content`, [[ref:svelte-head.title.content]]), nor to the content of `textarea` ([[ref:sec-markup]]), which contains only text and expression tags, so that `{const x = 1}` there is read as an expression tag and rejected with `js_parse_error`.
- [[req:decl.scope]] A name declared by a declaration tag inside an element MUST be visible only inside that element; outside it, the name resolves to an outer binding.

## Runtime semantics {#sec-declaration-tag-runtime}

### EvaluateDeclarationTag ( tag ) {#sec-evaluatedeclarationtag}

```algorithm
EvaluateDeclarationTag(tag)
1. Evaluate the declaration of tag as an ECMAScript LexicalDeclaration in the scope of the fragment that contains tag, with the rune semantics of the instance script: a declarator initialized with $state or $state.raw declares a state variable, and one initialized with $derived or $derived.by declares a derived.
2. Return unused.
```

EvaluateDeclarationTag is performed by EvaluateConstTags ([[ref:sec-evaluateconsttags]]) for each declaration tag of a fragment, in source order together with the const tags of the fragment, each time an instance of the fragment is created, before the other nodes of the fragment are instantiated (on the client and on the server).

- [[req:decl.const-order]] The declaration tags and const tags that are direct children of one fragment MUST be evaluated in the order given by EvaluateConstTags: in runes mode in source order, and in legacy mode (an unmarked legacy component) in the order of [[ref:sec-legacytagorder]]. In particular a const tag can read a declaration tag that precedes it in the same fragment. In legacy mode this does not hold for a const tag that a const tag before the declaration tag references, directly or through other const tags, because LegacyTagOrder moves it before the declaration tag: for `{@const a = b}{let x = 1}{@const b = x}` the order is `b`, `a`, `x`.

> NOTE: In legacy mode the server output of the reference implementation moves every const tag of a fragment before the declaration tags of that fragment, so a const tag that reads a preceding declaration tag throws a `ReferenceError` during server rendering. The client conforms outside development mode. This is a defect of the reference implementation: the ordering (commit 9f823b95e, sveltejs/svelte#11908) predates declaration tags (commit 59d3a36f8, sveltejs/svelte#18282) and places all const tags before all other nodes. In development mode the client output fails in the same way, because it reads const tags eagerly.

> NOTE: In both modes, the client output of the reference implementation evaluates the const tags that are direct children of `svelte:boundary` before the declaration tags there ([[ref:sec-annex-f-boundary-const-before-declaration]]).

- [[req:decl.evaluate-once]] The initializer of a declarator that is not a rune call MUST be evaluated exactly once per instance of the fragment, when the instance is created. The resulting binding is not reactive: it does not change when the signals read by its initializer change.
- [[req:decl.before-use]] Nodes of the fragment that precede a declaration tag MUST see the value of its bindings.
- [[req:decl.let-plain]] A `let` binding that is not initialized with a rune MAY be reassigned (for example in an event handler); the assignment changes the value of the variable but is not reactive: it does not cause an update of the parts of the template that read it. Whether such a part shows the new value when another expression of the same fragment is updated is implementation-defined (Annex E).
- [[req:decl.state]] A binding declared with `$state` (or `$state.raw`) in a declaration tag MUST behave as a state variable ([[ref:sec-state-declarations]]): reading it in the template creates a dependency, and assigning to it updates the parts of the template that read it. Each instance of the fragment (for example each item of an each block, or each time an if branch is created) has its own state, initialized when the instance is created.
- [[req:decl.derived]] A binding declared with `$derived` (or `$derived.by`) in a declaration tag MUST behave as a derived ([[ref:sec-derived]]) and update when its dependencies change.
- [[req:decl.destructuring]] Destructuring patterns and several declarators in one tag MUST bind their names as the ECMAScript declaration does; a later declarator can reference an earlier one.
- [[req:decl.await.once]] With `experimental.async`, the initializer of a declarator that is not a rune call MAY contain a suspending `await` expression ([[ref:sec-issuspendingawait]]); it is evaluated, and awaited, once per instance of the fragment, and the binding keeps the resulting value: it does not change when the signals read by the initializer change.
- [[req:decl.await.derived]] With `experimental.async`, a declarator initialized with `$derived(...)` whose argument contains an `await` expression declares an async derived ([[ref:sec-async-derived]]): it is evaluated again, and the parts of the template that read it are updated, when the signals that it reads change.
- [[req:decl.await.context]] With `experimental.async`, the component context and the owning effect MUST be restored after each suspending await of a declaration tag, so that the declarators that follow in the same tag are evaluated as during synchronous initialization (for example, `getContext` works in them).
- [[req:decl.await.destroyed]] When the instance of a fragment is destroyed while one of its declaration tags is suspended, the declaration tags and const tags that follow it MUST NOT be evaluated, even when the awaited promise settles later (as for the steps of the instance script, [[ref:async.script.destroyed]]). Whether the remaining declarators of the suspended tag are evaluated is implementation-defined (Annex E).
- [[req:decl.tdz]] Declarations are evaluated in source order: when an initializer reads a binding declared by a later declaration tag of the same fragment, a `ReferenceError` MUST be thrown (the binding is in its temporal dead zone).
