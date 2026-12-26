---
id: sec-use-directive
title: The use directive (actions)
---

An **action** is a function that is called with an element when the element is mounted. It is applied with a `use:` directive whose name refers to the function and whose optional value is passed to it as a parameter.

## Syntax {#sec-use-directive-syntax}

```grammar
UseDirective ::= "use:" UseDirectiveNamePart ("|" UseDirectiveNamePart)* UseDirectiveValue
UseDirectiveNamePart ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=|]*
UseDirectiveValue ::= _ "=" _ AttributeValue / !(_ ["'])
```

The abstract syntax of a `use:` directive ([[ref:sec-element-directives-terminology]]) is:

- its **name**: the first `UseDirectiveNamePart` match;
- its **modifiers**: the List of the following `UseDirectiveNamePart` matches, in source order;
- its **value**: absent if `UseDirectiveValue` matched the empty string, and otherwise the `AttributeValue` match, interpreted as an attribute value ([[ref:sec-attribute-values]]).

The **parameter expression** of a `use:` directive is the expression of its value, which is a single expression value (see the early errors below); a directive without a value has no parameter expression.

- [[req:use.syntax]] An implementation MUST accept every `use:` directive matched by `UseDirective` on a regular element, a `<svelte:element>`, `<svelte:window>`, `<svelte:document>` or `<svelte:body>`, subject to the early errors below. White space is allowed around `=`, and a value consisting of a single expression chunk may be quoted (`use:a="{x}"` is equivalent to `use:a={x}`).
- [[req:use.modifiers]] Modifiers of a `use:` directive MUST be accepted and ignored: `use:a|b` behaves as `use:a`.
- [[req:use.sequence]] The parameter expression MAY be an unparenthesized sequence expression (`use:a={x, y}`); its value is the value of the sequence expression.

> NOTE: A start tag may contain several `use:` directives, including several with the same name; each is applied independently ([[ref:use.multiple]]).

## Static semantics: early errors {#sec-use-directive-early-errors}

- [[req:use.name.missing]] It is a compile error with code `directive_missing_name` if the name of a `use:` directive is empty (as in `use:` or `use:|x`).
- [[req:use.value.invalid]] It is a compile error with code `directive_invalid_value` if a `use:` directive has a value that is not a single expression value: a value containing a text chunk (including the empty quoted value `""` and the value `/` of [[ref:attr.value.slash]]) or a value with more than one chunk (as in `{a}{b}` or `"{a}{b}"`).
- [[req:use.component]] It is a compile error with code `component_invalid_directive` if a `use:` directive is placed on a component ([[ref:sec-component-elements]]), including `<svelte:component>` and `<svelte:self>`.
- [[req:use.await]] It is a compile error with code `illegal_await_expression` if the parameter expression of a `use:` directive contains an `await` expression that is not inside a nested function. (Without the `experimental.async` compile option such an expression is already rejected with `experimental_async`, [[ref:sec-async-enabling]].)

Whether `use:` directives are allowed on other special elements (`<svelte:head>`, `<svelte:boundary>`, `<svelte:options>`, `<svelte:fragment>`, `<slot>`, `<title>` inside `<svelte:head>`) is specified by [[ref:sec-special-elements]].

## Static semantics: the action reference {#sec-use-directive-static-semantics}

The **action reference** of a `use:` directive is an ECMAScript expression derived from its name. The name is split at each occurrence of `?.` or `.` into **parts** (the separators are kept). The action reference is obtained by starting with the first part as an identifier reference and, for each following part in order, stopping at the first empty part:

- if the part is an IdentifierName consisting only of ASCII letters, ASCII digits, `_` and `$`, and not starting with a digit, a property access with that name (`a.b`, or `a?.b` if the part follows `?.`);
- otherwise a computed property access with the part as a String (`a["b-c"]`, or `a?.["b-c"]` if the part follows `?.`).

- [[req:use.name.scope]] The first part MUST be resolved as an identifier reference in the scope of the host element ([[ref:sec-scoping]]), and counts as a reference to the binding it resolves to: an each block context, a snippet parameter or a `{@const}` declaration that shadows an outer binding of the same name is the binding used.

> NOTE: In the reference implementation, the name is resolved during the walk that declares the bindings, and not after it, as the identifiers of expressions are. When the shadowing binding is declared later in that walk (the value of a `{:then}` or `{:catch}` branch, or a `{@const}` tag or a snippet that follows the element in its fragment), the reference is therefore credited to the outer binding: `non_reactive_update` is emitted for an outer variable that the template does not use, and `export_let_unused` is missing for a shadowed prop. The action that runs is the right one. The names of transition directives and component elements and the `style:` shorthand are affected in the same way. This is a defect of the reference implementation ([[ref:sec-annex-f-directive-name-scope]]).

- [[req:use.name.member]] A name containing `.` MUST refer to a property of the object named by the first part (`use:a.b.c` applies the function `a.b.c`, called as a method of `a.b`).
- [[req:use.name.optional]] A name containing `?.` MUST use an optional property access at that point: `use:a?.b` applies no action, and throws no error, when `a` is `undefined` or `null`.
- [[req:use.name.computed]] A part that is not an IdentifierName of ASCII letters, digits, `_` and `$` MUST be accessed as a computed property with that String as key (`use:a.b-c` applies `a["b-c"]`).

If the first part of the name is not an IdentifierName, or is a reserved word, the meaning of the directive is implementation-defined (Annex E).

## Runtime semantics: client {#sec-use-directive-runtime}

The `use:` directives of an element are applied, together with its attach tags, as specified by [[ref:sec-element-directive-ordering]]: after the element has been created, its attributes and directives other than actions and attachments applied, its content created, and the element inserted into the document.

### ApplyAction ( directive, el ) {#sec-applyaction}

```algorithm
ApplyAction(directive, el)
1. Perform CreateEffect(user, actionFn), where actionFn is a closure with no parameters that performs the following steps when called:
   a. Let payload be ? Untrack(callAction), where callAction is a closure with no parameters that performs the following steps when called:
      i. If directive has a parameter expression, let args be « el, ? Evaluate(the parameter expression) »; otherwise let args be « el ».
      ii. Return ? Evaluate the ECMAScript expression actionRef?.(...args), where actionRef is the action reference of directive; if the name of directive contains neither `.` nor `?.`, the this value of the call is implementation-defined (Annex E).
   b. If ToBoolean(payload) is false, set payload to OrdinaryObjectCreate(%Object.prototype%).
   c. If directive has a parameter expression and ToBoolean(? GetV(payload, "update")) is true, then
      i. Let initialized be false.
      ii. Let previous be OrdinaryObjectCreate(%Object.prototype%).
      iii. Perform CreateEffect(render, updateFn), where updateFn is a closure with no parameters that performs the following steps when called:
           1. Let value be ? Evaluate(the parameter expression).
           2. Perform DeepReadState(value).
           3. If initialized is true and SafeEquals(previous, value) is false, then
              a. Set previous to value.
              b. Perform ? Invoke(payload, "update", « value »).
      iv. Set initialized to true.
   d. If ToBoolean(? GetV(payload, "destroy")) is true, return a new function with no parameters that performs ? Invoke(payload, "destroy", « ») and returns undefined.
   e. Return undefined.
2. Return unused.
```

The effect created in step 1 is a `user` effect ([[ref:sec-createeffect]]) and is a child of the effect that creates the element. The call of step 1.a is untracked, so the effect runs once, and its teardown, the function returned in step 1.d, runs when the element's effects are destroyed ([[ref:sec-destroyeffect]]). Whether the reads of the `update` and `destroy` properties in steps 1.c and 1.d are tracked is implementation-defined (Annex E): in the reference they are, so when the action returns a state proxy and one of these properties is changed, the effect re-runs, which calls `destroy` and then calls the action again.

The `render` effect of step 1.c.iii is a child of that user effect; it runs once synchronously when it is created (with initialized false, so `update` is not called), and again whenever a signal read while evaluating the parameter expression, by DeepReadState, or synchronously by a call of `update` changes. It is an **action update effect**: when a flush re-runs it, it runs after the DOM changes of the blocks and before the user effects (step 8 of [[ref:sec-processbatch]]).

### DeepReadState ( value ) {#sec-deepreadstate}

DeepReadState makes the calling reaction depend on every property of every state proxy ([[ref:sec-state-proxies]]) that is value itself or the value of a property of value. An Array that is not a state proxy, and a function, are not traversed.

```algorithm
DeepReadState(value)
1. If value is not an Object, or IsCallable(value) is true, or value is an EventTarget, return unused.
2. If value is a state proxy, perform DeepRead(value, a new empty List) and return unused.
3. If value is not an Array, then for each String key k enumerated by a `for-in` statement over value, in order:
   a. Let p be ? Get(value, k).
   b. If p is a state proxy, perform DeepRead(p, a new empty List).
4. Return unused.
```

### DeepRead ( value, visited ) {#sec-deepread}

DeepRead reads every property of value, at any depth, so that the calling reaction depends on every signal behind them.

```algorithm
DeepRead(value, visited)
1. If value is not an Object, or IsCallable(value) is true, or value is an EventTarget, or visited contains value, return unused.
2. Append value to visited.
3. If value is a Date, call value.getTime().
4. For each String key k enumerated by a `for-in` statement over value, in order: let p be Completion(Get(value, k)); if p is a normal completion, perform DeepRead(p's value, visited), ignoring any exception.
5. Let proto be value.[[GetPrototypeOf]](). If proto is not one of %Object.prototype%, %Array.prototype%, %Map.prototype%, %Set.prototype% and %Date.prototype%, then for each own property of proto that has a getter, call the getter with value as this value, ignoring any exception.
6. Return unused.
```

**Calling the action.**

- [[req:use.call]] On mount, the action MUST be called once, as by the ECMAScript call `actionRef?.(...args)` (for a name containing `.` or `?.`, the this value is the object of the last property access; for other names it is implementation-defined), with the host element as its only argument when the directive has no value, and with the host element and the value of the parameter expression (two arguments) when it has one. An exception thrown while evaluating the parameter expression or the action reference (for example `use:a.b` when `a` is `undefined`), or thrown by the action, is thrown from the effect that applies the action and is handled as an error of that effect ([[ref:sec-handleerror]]).
- [[req:use.timing]] When the action is called, the host element MUST already be in the document, with its attributes, its `class:` and `style:` directives and its content applied.
- [[req:use.untracked]] The call of the action, including the evaluation of the action reference and of the parameter expression, MUST be untracked: a change of state read during the call does not call the action again.
- [[req:use.not-reapplied]] When the binding named by the action reference is reassigned, the action MUST NOT be applied again; the already applied action stays in effect.
- [[req:use.nullish]] If the action reference evaluates to `undefined` or `null`, no action is applied and no error is thrown. The parameter expression, if the directive has one, is still evaluated once (step 1.a.i of ApplyAction).
- [[req:use.not-callable]] If the action reference evaluates to a value that is neither callable nor `undefined` or `null`, a `TypeError` MUST be thrown from the effect that applies the action (and is handled as an error of that effect, [[ref:sec-handleerror]]).
- [[req:use.effect-context]] The action MUST be called while an effect is active, so that `$effect` may be used inside it ([[ref:sec-effects]]); effects it creates are destroyed with the host element.
- [[req:use.multiple]] Each `use:` directive MUST be applied independently, also when several directives of one element have the same name.

**The return value.**

- [[req:use.return.ignored]] If the action returns a falsy value, or a value without truthy `update` and `destroy` properties, the return value MUST be ignored.
- [[req:use.update]] If the directive has a parameter expression and the action returns an object whose `update` property is truthy, then whenever a signal read while evaluating the parameter expression (or by DeepReadState) changes, the parameter expression MUST be re-evaluated and, subject to [[ref:use.update.comparison]], `update` MUST be called as a method of the returned object with the new value as its only argument. `update` is not called on mount. An exception thrown by `update` is thrown from the effect that applies the action and is handled as an error of that effect ([[ref:sec-handleerror]]).
- [[req:use.update.after-blocks]] When `update` is called because of a change, the DOM changes that the blocks of the component make for the same change MUST have been applied, also when an effect made the change: with `use:a={items}` on an element that contains `{#each items as item (item)}`, `update(items)` sees the rows in the new order.
- [[req:use.update.comparison]] `update` MUST be called when the re-evaluated value is not equal under SafeEquals ([[ref:sec-safeequals]]) to the value passed in the previous `update` call; before the first `update` call, every re-evaluation calls `update` (even if the value equals the value the action was called with). In particular an object or function value always calls `update`.
- [[req:use.update.deep]] When the value of the parameter expression is a state proxy, or an object that is neither a state proxy, an Array nor a function and whose enumerable properties hold state proxies, a change of any property of those proxies whose key is a String, at any depth, MUST cause a re-evaluation and therefore an `update` call with the same object ([[ref:sec-deepreadstate]]). When the value is an Array that is not a state proxy, or a function, the state proxies it holds MUST NOT be read: a change of one of their properties does not call `update`.
- [[req:use.update.tracked]] Signals read synchronously by a call of `update` MUST be tracked by the effect that calls it: when one of them changes, the parameter expression MUST be re-evaluated and `update` called subject to [[ref:use.update.comparison]] (so it is called again for an object value, and not for an unchanged primitive value).
- [[req:use.update.absent]] `update` MUST NOT be called if the directive has no value, nor if the `update` property of the returned object is falsy when the action returns.
- [[req:use.destroy]] If the action returns an object whose `destroy` property is truthy, `destroy` MUST be called once, as a method of that object and with no arguments, when the host element is destroyed: after its outro transitions, if any, have finished and after it has been removed from the document ([[ref:use.order.destroy]]). An exception thrown by `destroy` is handled as an error thrown by a teardown function ([[ref:reactivity.error.teardown]]).

> EXAMPLE: In `<div use:tooltip={text}>`, the function `tooltip` is called with the `div` and the current value of `text` once the `div` is in the document. If it returns `{ update, destroy }`, a later change of `text` calls `update(newText)`, and `destroy()` is called when the `div` is removed.

**Hosts.**

- [[req:use.special-elements]] A `use:` directive on `<svelte:window>`, `<svelte:document>` or `<svelte:body>` MUST call the action with the `Window` object, the `Document` object, or the `body` element of the document respectively.
- [[req:use.svelte-element]] A `use:` directive on `<svelte:element>` MUST be applied to the element it renders; when the tag changes and a new element is created, the action of the old element is destroyed and the action is applied to the new element.

## Runtime semantics: server {#sec-use-directive-server}

- [[req:use.server]] Server rendering MUST NOT call actions, and MUST NOT evaluate the action reference or the parameter expression of a `use:` directive. A `use:` directive contributes nothing to the output.

## Runtime semantics: hydration {#sec-use-directive-hydration}

- [[req:use.hydrate]] When a component is hydrated, actions MUST be applied as on the client, to the existing elements of the server-rendered HTML (the element passed to the action is the element that was in the document before hydration).
