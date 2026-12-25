---
id: sec-transition-directive
title: The transition, in and out directives
---

## Syntax {#sec-transition-directive-syntax}

```grammar
TransitionDirective ::= TransitionDirectiveKind ":" TransitionDirectiveName TransitionDirectiveModifier* TransitionDirectiveValue
TransitionDirectiveKind ::= "transition" / "in" / "out"
TransitionDirectiveName ::= TransitionDirectiveNameChar*
TransitionDirectiveModifier ::= "|" TransitionDirectiveNameChar*
TransitionDirectiveNameChar ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=|]
TransitionDirectiveValue ::= _ "=" _ AttributeValue / !(_ ["'])
```

A `TransitionDirective` is one item of a start tag ([[ref:sec-attributes]]). Its text up to the value is an attribute name in the sense of [[ref:attr.syntax.name]] whose part before the first `:` is `transition`, `in` or `out` ([[ref:attr.syntax.directive-precedence]]). The abstract syntax of a transition directive is:

- its **kind**: the `TransitionDirectiveKind` match;
- its **name**: the `TransitionDirectiveName` match (which can contain `:` and `.`);
- its **modifiers**: the List of the `TransitionDirectiveNameChar*` matches of its `TransitionDirectiveModifier` matches, in source order;
- its **value**: absent if `TransitionDirectiveValue` matched the empty string, and otherwise the `AttributeValue` match, interpreted as an attribute value ([[ref:sec-attribute-values]]).

The **parameters expression** of a transition directive is the expression of its value when the value is a single expression chunk (written `{expr}`, `"{expr}"` or `'{expr}'`), and is absent when the directive has no value.

- [[req:transition.syntax]] An implementation MUST accept every transition directive matched by `TransitionDirective` on a regular element ([[ref:sec-elements]]) or on a `<svelte:element>` ([[ref:sec-svelte-element]]), subject to the early errors below. White space is allowed around `=`, and the value may be quoted when it consists of a single expression chunk.

> NOTE: Because `TransitionDirectiveNameChar` excludes `|`, the name ends at the first `|`, and every following `|` starts a new modifier. A text such as `transition:fade|local` is a directive named `fade` with the modifier `local`.

## Static semantics: early errors {#sec-transition-directive-early-errors}

- [[req:transition.name.missing]] It is a compile error with code `directive_missing_name` if the name of a transition directive is empty (as in `transition:` or `in:|global`).
- [[req:transition.value.invalid]] It is a compile error with code `directive_invalid_value` if a transition directive has a value that is not a single expression chunk: a value containing a text chunk, including the empty quoted value `""` and the value `/` of [[ref:attr.value.slash]], or a value with more than one chunk (as in `"{a}{b}"`).
- [[req:transition.duplicate]] It is a compile error with code `transition_duplicate` if a regular element or a `<svelte:element>` has two transition directives of the same kind (two `transition:`, two `in:` or two `out:` directives), whatever their names and modifiers. When the element also has a conflict ([[ref:transition.conflict]]), the source order described below determines which of the two codes is reported (`transition_conflict` for `in:a transition:b transition:c`).
- [[req:transition.conflict]] It is a compile error with code `transition_conflict` if a regular element or a `<svelte:element>` has a `transition:` directive and an `in:` or `out:` directive, in either order.
- [[req:transition.component]] It is a compile error with code `component_invalid_directive` if a transition directive is placed on a component ([[ref:sec-components]]), including `<svelte:component>` and `<svelte:self>`.
- [[req:transition.await]] It is a compile error with code `illegal_await_expression` if the parameters expression of a transition directive contains an `await` expression that is not inside a nested function. (Without the `experimental.async` compile option, such an expression is already rejected with `experimental_async`, [[ref:sec-async]]; with the option but not in runes mode, the code is `legacy_await_invalid`, [[ref:async.enable.runes-only]].)

The checks for duplicates and conflicts are made in source order: an element has an **intro directive** after its first `in:` or `transition:` directive, and an **outro directive** after its first `out:` or `transition:` directive. A later directive that is an intro directive when there is already one, or an outro directive when there is already one, is an error; the code is `transition_duplicate` if the earlier directive is of the same kind and `transition_conflict` otherwise.

> NOTE: `<svelte:window>`, `<svelte:document>` and `<svelte:body>` accept any transition directives, which have no effect there, so duplicates and conflicts are not errors on them.

> NOTE: `in:` and `out:` may be combined on one element, each at most once. Placement of transition directives on special elements other than `<svelte:element>` is governed by [[ref:sec-special-elements]].

## Static semantics {#sec-transition-directive-static-semantics}

The **direction** of a transition directive is determined by its kind:

- [[req:transition.direction]] A `transition:` directive is **bidirectional**: it provides both the intro and the outro of its target, and a running intro or outro of it is reversed rather than restarted when the opposite transition is requested ([[ref:sec-transition-reversal]]). An `in:` directive provides only an intro, and an `out:` directive provides only an outro.

The **scope** of a transition directive is determined by its modifiers:

- [[req:transition.modifier.global]] A transition directive whose modifiers include `global` is **global**.
- [[req:transition.modifier.local]] A transition directive whose modifiers do not include `global` is **local**, whether or not its modifiers include `local`. Modifiers other than `local` and `global` are ignored; they are not an error (the reference implementation rejects them from 5.60.1 on, [[ref:sec-annex-f-later-changes]]).

The semantics of local and global transitions are given in [[ref:sec-intros-outros]].

The **function reference** of a transition directive is derived from its name. The name is split at each occurrence of `?.` or `.` into **parts**. The function reference is the expression obtained by starting with the first part as an identifier reference and, for each following part in order, until a part is empty:

- [[req:transition.name.member]] If the part is an IdentifierName consisting only of ASCII letters, ASCII digits, `_` and `$`, and not starting with a digit, a property access with that name (`a.b`, or `a?.b` if the part follows `?.`); otherwise a computed property access with the part as a string (`a["my-fn"]`).

The first part is resolved as an identifier reference in the scope of the element ([[ref:sec-scoping]]); it counts as a reference to the binding it resolves to. If the first part is not an IdentifierName, or is a reserved word (as in `in:my-fn`, `in:a{b}` or `transition:a:b`), the directive is still accepted ([[ref:transition.syntax]]), but its meaning is implementation-defined (Annex E).

> EXAMPLE: `in:fly` refers to the binding `fly`; `transition:t.slide` evaluates `t.slide`; `out:t?.fade` evaluates `t?.fade`.

## Runtime semantics: client {#sec-transition-directive-runtime}

When the target of a transition directive is created on the client, the implementation performs CreateTransitionManager ([[ref:sec-createtransitionmanager]]) for the directive. The function reference and the parameters expression are not evaluated at that point:

- [[req:transition.name.lazy]] The function reference of a transition directive MUST be evaluated each time a transition configuration is requested ([[ref:sec-gettransitionconfiguration]]), not when the element is created. Reassigning the variable it refers to changes the function used by later transitions of the same element.
- [[req:transition.params.lazy]] The parameters expression of a transition directive MUST likewise be evaluated each time a transition configuration is requested, with the values that the state it reads has in the flush that requests the transition, not when the element is created. This holds also when it reads state that nothing has read before, such as a `$derived` of a component whose content is being removed. The exception is a `$derived` that is owned by the content being removed and has been evaluated before: when a dependency of it has changed since, an outro reads its last value ([[ref:derived.inert.paused]]).
- [[req:transition.params.bind-this]] When the target of a transition directive also has a `bind:this` directive ([[ref:sec-bind-this]]), the element MUST have been assigned to the bound variable before the function reference and the parameters expression are evaluated for the target's first intro, so that they can read the element through that variable.

## Runtime semantics: server {#sec-transition-directive-server}

- [[req:transition.server]] Server rendering MUST ignore transition and animation directives: they contribute nothing to the HTML, their function references and parameters expressions are not evaluated, and their functions are not called.
