---
id: sec-bind-directive
title: The bind directive
---

## Directives {#sec-directives}

A **directive** is a start tag item whose name consists of a directive prefix, a colon and a directive name. The prefixes are `bind`, `on`, `class`, `style`, `use`, `in`, `out`, `transition`, `animate` and `let`. An attribute name that contains a colon but does not start with one of these prefixes followed by a colon is an ordinary attribute name ([[ref:sec-attributes]]).

```grammar
Directive ::= BindDirective / OnDirective / ClassDirective / StyleDirective / UseDirective / TransitionDirective / AnimateDirective / LetDirective
```

Each directive production is defined by the clause of its directive: `BindDirective` below, `OnDirective` and `LetDirective` with the legacy features ([[ref:sec-annex-b-legacy]]), `ClassDirective`, `StyleDirective` and `UseDirective` by [[ref:sec-element-directives]], and `TransitionDirective` and `AnimateDirective` by [[ref:sec-transitions]]. `Directive` is an alternative of `StartTagItem` and is tried before `Attribute` ([[ref:sec-attributes-syntax]]).

## Syntax {#sec-bind-directive-syntax}

```grammar
BindDirective ::= "bind:" AttributeName? _ ("=" _ AttributeValue / !["'])
```

The text matched by `AttributeName` (possibly empty) is the **directive text**. It is split at each `|`:

- the part before the first `|` is the **binding name**; it may contain further colons (in `bind:a:b` the binding name is `a:b`);
- each further part is a **modifier**.

The `AttributeValue`, if present, is the **directive value**.

- [[req:bind.syntax.value]] An implementation MUST accept every bind directive matched by `BindDirective`, subject to the early errors below. White space is allowed before and after `=` and inside the braces of the expression.
- [[req:bind.syntax.shorthand]] If the directive has no value, the binding expression is an identifier reference whose name is the binding name. If the binding name is an [IdentifierReference](https://tc39.es/ecma262/2025/#prod-IdentifierReference), the directive is equivalent to the one with that value: `bind:value` is equivalent to `bind:value={value}`. Any other binding name has no such value and never resolves to a binding, so the directive is rejected: `bind:this` by [[ref:bind.early.expression]], and any other name, such as `class` in `<C bind:class />`, by [[ref:bind.early.unresolved]] or, on an element, by the rules of [[ref:sec-bind-targets]].
- [[req:bind.syntax.quoted]] If the directive value is a quoted value that consists of exactly one expression tag and nothing else (`bind:value="{x}"`), the binding expression is the expression of that tag, as for the unquoted value.
- [[req:bind.syntax.modifiers]] Modifiers of a bind directive MUST be accepted and ignored: `bind:value|x` behaves as `bind:value`, on elements and on components.

Otherwise the binding expression is the expression of the `AttributeValueExpression`.

- [[req:bind.syntax.ts-erasure]] When the component is TypeScript ([[ref:ts.lang]]), TypeScript-only wrappers (`as` and angle-bracket type assertions, `satisfies`, non-null assertions) around the binding expression or around its parts MUST be erased before the rules of this chapter are applied ([[ref:sec-typescript-erasure]]): `bind:value={obj.a as string}` and `bind:value={value!}` are accepted and read and assign `obj.a` and `value`.

> NOTE: The grammar accepts an empty binding name and values that contain text, so that the early errors below can be reported. A quoted value without a preceding `=` is a syntax error of the start tag (`expected_token`).

## Static semantics: early errors {#sec-bind-directive-early-errors}

- [[req:bind.early.missing-name]] It is a compile error with code `directive_missing_name` if the binding name is empty (`bind:`, `bind:={x}`).
- [[req:bind.early.text-value]] It is a compile error with code `directive_invalid_value` if the directive value contains text or more than one expression tag: an unquoted text value, the value `/` before `>`, an empty quoted value, a quoted value that contains anything besides one expression tag, or an unquoted value of several expression tags (`bind:value={a}{b}`).
- [[req:bind.early.duplicate]] It is a compile error with code `attribute_duplicate` if a start tag, of an element or of a component, contains two `bind:` directives with the same binding name, or a `bind:` directive and an attribute ([[ref:sec-attributes]]) whose name equals the binding name, in either order, unless the binding name is `this`. Names are compared case-sensitively (`bind:value` and an attribute `VALUE` do not conflict). `bind:this` may occur any number of times, and `class:` and `style:` directives never conflict with a binding.
- [[req:bind.early.expression]] It is a compile error with code `bind_invalid_expression` if the binding expression is not a sequence expression, and is neither an identifier reference nor a member expression whose innermost object (following the object of member expressions) is an identifier reference. In particular, optional chains (`a?.b`), member expressions on `this`, on a call, on a `new` expression or on a literal, assignments, array and object literals, `await` expressions and operator expressions are rejected. A `bind:this` directive without a value is rejected with the same code, like `bind:this={this}`: `this` is not an identifier reference and cannot be assigned. Parentheses around an identifier, or around the object of a member expression, are allowed.
- [[req:bind.early.function-arity]] It is a compile error with code `bind_invalid_expression` if the binding expression is a sequence expression whose number of operands is not two.
- [[req:bind.early.parens]] It is a compile error with code `bind_invalid_parens` if the binding expression is a sequence expression enclosed in parentheses, that is, if a `(` that is not inside a comment occurs between the `{` that opens the expression and the start of the sequence expression.
- [[req:bind.early.unresolved]] It is a compile error with code `bind_invalid_value` if the binding name is not `this` and the binding expression is an identifier reference that does not resolve to a binding ([[ref:sec-resolvebinding]]), such as an undeclared or global name. A member expression whose innermost object does not resolve (such as `undeclared.x` or `window.x`) is not rejected, whatever the binding name, including `group`; and `bind:this` may target an identifier that does not resolve.
- [[req:bind.early.assignment]] A bind directive that is not a function binding is an assignment to its binding expression, and the early errors of [[ref:sec-assignments]] apply to it: for example `constant_binding` for a `const` or import binding, `each_item_invalid_assignment` for an each item in runes mode, and `snippet_parameter_assignment` for a snippet parameter.
- [[req:bind.early.group-function]] It is a compile error with code `bind_group_invalid_expression` if the binding name is `group` and the binding expression is a sequence expression, on any bound element, including components.
- [[req:bind.early.group-snippet]] It is a compile error with code `bind_group_invalid_snippet_parameter` if the binding name is `group`, the binding expression is a member expression, and its innermost object resolves to a parameter of a snippet block. (An identifier that is itself a snippet parameter is rejected by [[ref:bind.early.assignment]].)
- [[req:bind.early.await]] It is a compile error with code `illegal_await_expression` if the `experimental.async` option is `true` and the binding expression contains an await expression that is neither inside a function nor in the argument of a `$derived(...)` call ([[ref:async.enable.illegal-directive]]). For a function binding, the body of an arrow-function getter and the body of an arrow-function setter count as not inside a function, so an `await` directly in the body of an `async` arrow setter is rejected; an `await` inside a function nested in them is not. When the option is not `true`, such an await expression is rejected with `experimental_async` instead ([[ref:sec-async-enabling]]). Both apply only to a binding expression with a valid form: an expression that [[ref:bind.early.expression]], [[ref:bind.early.function-arity]], [[ref:bind.early.parens]] or [[ref:bind.early.group-function]] rejects, such as `bind:value={await x}` or `bind:value={(await o).x}`, is rejected with the code of that requirement instead.

> NOTE: The reference implementation finds the parentheses of [[ref:bind.early.parens]] by scanning the source backwards from the start of the sequence expression to the first `{` character, skipping `(` characters inside leading comments. A `{` inside such a comment ends the scan early, so `bind:value={(/* { */ () => v, (x) => (v = x))}` is accepted. This is a defect: the message of `bind_invalid_parens` says that the directive "must not have surrounding parentheses" (check added by sveltejs/svelte#14307, commit 5771b455c), and interference of comment text with this scan has been corrected twice as a bug (sveltejs/svelte#15016, corrected by sveltejs/svelte#15020, commit 973b51d16; sveltejs/svelte#19389, commit 3549a3e42), both times only for `(`. The corresponding test is an expected failure.

> NOTE: For [[ref:bind.early.unresolved]], the reference implementation rejects a `bind:group` directive whose member expression has an innermost object that does not resolve (`bind:group={window.x}`) by throwing an internal error that has no code ("Cannot find declaration for bind:group", an internal assertion since commit fe8a9ce31), while it accepts the same expression with other binding names. Svelte 4 rejected such an expression for every binding name with a coded diagnostic (`binding-undeclared`); Svelte 5 dropped that rule for member expressions, and the steps after the assertion handle an unresolved object (`binding?.kind`). An uncaught internal error is a defect in any case; that the directive is accepted, rather than rejected with a code, is inferred from the other binding names. The corresponding test is an expected failure.

> NOTE: The reference implementation accepts `bind:this` without a value and generates client code with the assignment `this = $$value`, which is a syntax error, so the generated module cannot be loaded. This is a defect. The corresponding tests are expected failures. No source states a code for this case; `bind_invalid_expression` is inferred from `bind:this={this}`.

> NOTE: An await expression as the whole binding expression (`bind:value={await x}`) is neither an identifier nor a member expression and is rejected by [[ref:bind.early.expression]].

The compile warning `bind_invalid_each_rest`, for bindings to members of an each block rest element, is defined by [[ref:each.bind-rest]]. Which bound elements accept which binding names is specified by [[ref:sec-bind-targets]]. Special elements that do not accept directives report their own codes (for example `svelte_head_illegal_attribute`, `svelte_boundary_invalid_attribute`, `slot_element_invalid_attribute` and `title_illegal_attribute`), defined by [[ref:sec-special-elements]] and [[ref:sec-annex-b-legacy]].

## Static semantics {#sec-bind-directive-static-semantics}

A bind directive whose binding expression is a sequence expression `get, set` is a **function binding**; `get` is its **getter expression** and `set` its **setter expression**. Every other bind directive is an **assignment binding**.

> NOTE: The operands of a function binding need not be functions syntactically. A read-only binding ([[ref:sec-bind-targets-table]]) never calls its getter, so the getter may be any expression, such as `null` in `bind:clientWidth={null, update}`.

### BindingAccessors ( directive ) {#sec-bindingaccessors}

The abstract operation BindingAccessors returns a Record with fields \[\[Get\]\] and \[\[Set\]\], two abstract closures that the runtime semantics of every binding use to read and to assign the bound value.

```algorithm
BindingAccessors(directive)
1. If directive is a function binding, then
   a. Let Get be a new abstract closure with no parameters that performs the following steps:
      i. Let getter be ? Evaluate(the getter expression of directive).
      ii. Return ? Call(getter, undefined).
   b. Let Set be a new abstract closure with parameter v that performs the following steps:
      i. Let setter be ? Evaluate(the setter expression of directive).
      ii. Perform ? Call(setter, undefined, « v »).
      iii. Return unused.
   c. Return the Record { [[Get]]: Get, [[Set]]: Set }.
2. Let target be the binding expression of directive.
3. Let Get be a new abstract closure with no parameters that performs the following steps:
   a. Return ? Evaluate(target).
4. Let Set be a new abstract closure with parameter v that performs the following steps:
   a. Perform the assignment target = v, with the semantics of an assignment in the template ([[ref:scope.assign.template-runtime]]).
   b. Return unused.
5. Return the Record { [[Get]]: Get, [[Set]]: Set }.
```

All expressions are evaluated in the scope of the directive. For an assignment binding, the binding expression, including computed member keys, is evaluated again by every call of \[\[Get\]\] and \[\[Set\]\]. Whether the getter and setter expressions of a function binding are evaluated once or on every call is implementation-defined; the functions they evaluate to are called on every call.

\[\[Set\]\] has the semantics of an assignment in the template: assigning a `$state` binding sets its source; assigning a member of a state proxy sets the property through the proxy; assigning a store subscription `$store` calls the store's `set` method ([[ref:sec-store-subscription-assignment]]); assigning a prop assigns the prop ([[ref:sec-props-rune]]); assigning a variable that is not state assigns the variable without notifying its readers.

- [[req:bind.accessors.derived]] When the binding expression is a derived variable declared with `let`, \[\[Set\]\] MUST override the derived ([[ref:derived.override.binding]]): the bound value is the assigned value until one of the dependencies of the derived changes, and the binding then reflects the re-evaluated value. A derived declared with `const` cannot be bound ([[ref:derived.override.const-binding]]).
