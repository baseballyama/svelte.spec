---
id: sec-props-rune
title: The `$props` rune
---

## Syntax {#sec-props-rune-syntax}

A **props declaration** is a `VariableDeclarator` whose initializer is a call with rune name `$props`. It has one of two forms:

- the **identifier form**, in which the declarator's target is a `BindingIdentifier`:

  ```svelte
  <script>
  	let props = $props();
  </script>
  ```

- the **pattern form**, in which the target is an `ObjectBindingPattern` whose properties are each either a `SingleNameBinding` (`a`, `a = fallback`), a property with a `BindingIdentifier` element (`key: name`, `key: name = fallback`), or a final `BindingRestProperty` (`...rest`):

  ```svelte
  <script>
  	let { a, b = 1, 'data-c': c, d = $bindable(), ...rest } = $props();
  </script>
  ```

The rune calls are ordinary ECMAScript syntax and are matched by `@Program` ([[ref:sec-script-element]]); this clause defines no grammar productions. The restrictions below are early errors.

In the pattern form, each property other than the rest property declares one **prop**. Its **prop name** is PropNameOf(key) ([[ref:sec-propnameof]]), its **local binding** is the `BindingIdentifier`, and its **fallback expression** is the initializer, if any. When the initializer is a call with rune name `$bindable`, the prop is **bindable** ([[ref:sec-bindable-rune]]) and its fallback expression is the argument of that call, if any.

## Static semantics: early errors {#sec-props-rune-early-errors}

- [[req:props.early.placement]] It is a compile error with code `props_invalid_placement` if a `$props()` call is not the initializer of a `VariableDeclarator` in the instance script ([[ref:sec-script-content]]) whose innermost enclosing scope ([[ref:sec-scope-tree]]) is the instance scope. In particular, `$props()` is rejected in the module script, in a `.svelte.js` or `.svelte.ts` module, inside a function, a nested block or the head of a `for` statement, as an expression statement, as the right-hand side of an assignment, as the object of a member expression, and in template expressions.
- [[req:props.early.placement-unbraced]] Because statements that create no scope do not change the innermost scope, a props declaration is accepted when its `VariableDeclaration` is a `var` declaration that is the body of an `if`, `while` or labelled statement without a block (`if (c) var p = $props();`, `l: var p = $props();`), and when it is the declaration of an `export` declaration (`export const p = $props();`).

> NOTE: When such a declaration is not executed (`if (false) var { a } = $props();`), the reference implementation still binds the props on the client (the declaration is compiled away and reads of `a` read the props object), while server rendering follows ECMAScript and leaves `a` undefined. The runtime behavior of a props declaration whose statement is not executed is implementation-defined (Annex E).
- [[req:props.decl.kinds]] The `VariableDeclaration` of a props declaration MAY be a `let`, `const` or `var` declaration, MAY contain other declarators, and MAY carry a type annotation when the component uses TypeScript ([[ref:sec-typescript]]).
- [[req:props.early.duplicate]] It is a compile error with code `props_duplicate` if a component contains more than one `$props()` call (and the second one has no `SpreadElement` argument, [[ref:props.early.spread-precedence]]). A `$props.id()` call ([[ref:sec-props-id]]) does not count as a `$props()` call.
- [[req:props.early.arguments]] It is a compile error with code `rune_invalid_arguments` if a `$props()` call has any argument.
- [[req:props.early.spread]] It is a compile error with code `rune_invalid_spread` if an argument of a `$props()` call is a `SpreadElement`.
- [[req:props.early.identifier]] It is a compile error with code `props_invalid_identifier` if the target of a props declaration is neither a `BindingIdentifier` nor an `ObjectBindingPattern` (for example, an `ArrayBindingPattern`).
- [[req:props.early.computed]] It is a compile error with code `props_invalid_pattern` if a property of the pattern form has a computed key.
- [[req:props.early.nested]] It is a compile error with code `props_invalid_pattern` if the element of a property of the pattern form, after removing its initializer, is not a `BindingIdentifier` (a nested object or array pattern).
- [[req:props.early.illegal-name]] It is a compile error with code `props_illegal_name` if the prop name of a property of the pattern form starts with `$$`.
- [[req:props.early.illegal-member]] It is a compile error with code `props_illegal_name` if a `MemberExpression` that is not computed, anywhere in the component (instance script or template), has as object an `Identifier` that resolves ([[ref:sec-resolvebinding]]) to the rest binding of the pattern form or to the identifier-form binding, and its property `IdentifierName` starts with `$$` (for example `rest.$$slots` or `props.$$events`). A computed member expression (`props['$$events']`), a property name starting with a single `$` (`props.$foo`), and a member expression on the local binding of a prop (`a.$$x`) are not affected.

> NOTE: The reference implementation also rejects `rest[$$slots]`, a computed member access whose key is an identifier, and does not check a member access that precedes the props declaration in the source text. These are defects (Annex F).

> NOTE: The reference implementation applies `props_illegal_name` only when the key is an `IdentifierName`, and accepts `{ '$$foo': foo } = $props()`. This lets a component read `$$slots` and `$$events`, which the check was added to prevent (sveltejs/svelte#12184, fixed by sveltejs/svelte#12207, c42bb0427; in that issue a maintainer states the rule as "prop name starts with two dollar signs -> something from our internals -> error"). String-keyed properties were already supported then (sveltejs/svelte#11539, 65223363e). The check is unchanged on main at b3d8f3e68. This specification therefore applies it to every key form. A shorthand property such as `{ $$foo }` is rejected earlier with `dollar_prefix_invalid`, because it declares a binding whose name starts with `$` ([[ref:sec-dollar-prefix]]). A prop whose name starts with a single `$` is valid when it is renamed (`{ $a: a }`).

## Static semantics: warnings {#sec-props-rune-warnings}

- [[req:props.warn.custom-element]] When the component is compiled as a custom element ([[ref:sec-svelte-options-custom-element]]) and its `customElement` options do not include a `props` property, the compiler MUST emit a warning with code `custom_element_props_identifier` for a props declaration in the identifier form, and for one in the pattern form that has a rest property. No warning is emitted for a pattern without a rest property.
- [[req:props.warn.referenced-locally]] The compiler MUST emit a warning with code `state_referenced_locally` ([[ref:state.warn.referenced-locally]]) for a read of the local binding of a non-bindable prop, of the rest binding, or of the identifier-form binding, when the read occurs at the same function depth as the props declaration (that is, not inside a function, a `$derived` expression, a fallback expression of the props declaration, or an argument of an `$inspect` call). Reads of bindable props do not cause this warning.
- [[req:props.warn.referenced-locally-inspect]] A read inside an argument of an `$inspect(...)` call, including the `$inspect` call of the `.with` form, does not cause `state_referenced_locally` ([[ref:inspect.no-referenced-locally]]). A read in the callback expression of the `.with` form is not exempt.

## Static semantics {#sec-props-rune-static-semantics}

### PropNameOf ( key ) {#sec-propnameof}

```algorithm
PropNameOf(key)
1. If key is an IdentifierName, return the StringValue of key.
2. If key is a StringLiteral, return the SV of key.
3. Assert: key is a NumericLiteral.
4. Return ! ToString(the NumericValue of key).
```

### ExcludedPropNames ( declarator ) {#sec-excludedpropnames}

```algorithm
ExcludedPropNames(declarator)
1. Let names be a new empty List.
2. If the target of declarator is an ObjectBindingPattern, then
   a. For each property p of the pattern that is not a BindingRestProperty, do
      i. Append PropNameOf(the key of p) to names.
3. Return names.
```

### IsSimpleFallback ( expr ) {#sec-issimplefallback}

```algorithm
IsSimpleFallback(expr)
1. If expr is a Literal, an Identifier, an ArrowFunction or a FunctionExpression, return true.
2. If expr is a ConditionalExpression, return true if IsSimpleFallback is true for its test, its consequent and its alternate; otherwise return false.
3. If expr is a BinaryExpression or a LogicalExpression whose left operand is not a PrivateIdentifier, return true if IsSimpleFallback is true for both operands; otherwise return false.
4. Return false.
```

A fallback expression for which IsSimpleFallback is true is **simple**. For simple fallback expressions, several aspects of evaluation are implementation-defined ([[ref:sec-props-fallback]]). Parentheses are not significant (`(1)` is a Literal).

Every prop of a props declaration is classified as **written** if the component contains an assignment or update expression whose target is its local binding, or a member assignment or update rooted at its local binding, or a `bind:` directive whose expression is its local binding.

## Runtime semantics: client {#sec-props-rune-client}

When the instance script executes a props declaration with props object *P*, each binding declared by it is initialized as follows.

- The identifier form binds the identifier to CreateRestProps(*P*, « ») ([[ref:sec-createrestprops]]).
- The rest property of the pattern form binds its identifier to CreateRestProps(*P*, ExcludedPropNames(*declarator*)).
- [[req:props.rest.reassign]] The rest binding and the identifier-form binding are ordinary variables. Assigning to them is allowed: there is no compile error, and no warning other than `state_referenced_locally` ([[ref:props.warn.referenced-locally]]) for a name inside a destructuring assignment pattern or in the head of a `for`-`of` or `for`-`in` statement at the top level of the script, which counts as a read ([[ref:state.warn.referenced-locally]]); it changes only the variable, not the props object, and is not reactive: reactions and template expressions that read the variable are not updated by the assignment.

> NOTE: The reference implementation's client compiler rewrites every non-computed member read of the rest binding or of the identifier-form binding (`rest.x`, `props.x`) to a read of the props object (`$$props.x`), without checking whether the binding was reassigned (the "optimize prop access" branch of `client/visitors/Identifier.js`, added by sveltejs/svelte#12201, 33e44ea69). After `rest = { x: 'new' }`, a later `rest.x` on the client therefore still reads the props object, while server rendering reads the new object. The same optimization was already corrected once for a case where it changed the meaning of the program (props excluded from the rest object, sveltejs/svelte#16895, fixed by sveltejs/svelte#16898, 303750a12). This is a defect present at svelte 5.59.2 and unchanged on main at b3d8f3e68; no upstream issue was found. The tests `06-props/props-rest-reassign-member-read` and `06-props/props-identifier-reassign-member-read` fail on the client and in hydration. [[ref:props.rest.reassign]] states the intended behavior, which the server already follows.
- Every other property binds its local binding to the prop reference returned by InitializeProp(*P*, *name*, *fallback*, *bindable*, *written*) ([[ref:sec-initializeprop]]), where *name* is the prop name, *fallback* is the fallback expression or ~empty~, *bindable* indicates whether the prop is bindable, and *written* indicates whether the prop is written. Reading the local binding performs ReadPropReference ([[ref:sec-readpropreference]]); assigning to it performs WritePropReference ([[ref:sec-writepropreference]]).

### Reading props {#sec-props-reading}

- [[req:props.read.value]] Reading the local binding of a prop that has no locally assigned value ([[ref:props.reassign.local]], [[ref:props.reassign.parent-wins]]) yields the value of the property of the props object named by the prop name, when that value is not undefined. This holds for shorthand, renamed, string-keyed and numeric-keyed properties.
> NOTE: The reference implementation's client compiler reads a prop whose key is the empty string (`{ '': name } = $props()`) from the property named after the local binding (`name`) instead of the property `""`, because the client transform tests the key for truthiness (`else if (binding.prop_alias)` in `client/visitors/Program.js`, a check that dates back to sveltejs/svelte#9900, a9a5b11c7, and was carried over by sveltejs/svelte#12780, 57a7b0cd4). Server rendering and the other uses of the key compare it with `null` (`binding.prop_alias ?? name`) and read the property `""`. The defect is present at svelte 5.59.2 and unchanged on main at b3d8f3e68; the test `06-props/props-read-empty-string-key` fails on the client and in hydration. [[ref:props.read.value]] states the intended behavior, which the server already follows.
- [[req:props.decl.rename]] The local binding of a renamed property (`key: name`) is `name`; the prop it reads is named by `key`.
- [[req:props.read.current]] Each read of a prop that has no locally assigned value reads the props object at the time of the read. A read that happens after the parent changed the value it passes, but before the change is flushed, yields the new value.
- [[req:props.read.reactive]] A read of a prop inside a reaction ([[ref:sec-term-reaction]]) makes the reaction depend on the signals read by the props object's property getter, so that the reaction re-runs when the value passed by the parent changes. This includes props passed with a spread attribute in the parent, and properties that the spread object acquires later.

### Fallback values {#sec-props-fallback}

- [[req:props.fallback.undefined]] When the value of the prop in the props object is undefined (including when the property is absent), reading the prop yields its fallback value. Values other than undefined, including null, 0 and the empty string, are used as they are.
- [[req:props.fallback.reapply]] The fallback applies on every read of a prop that has no locally assigned value and for which the value in the props object is undefined, including after the parent changed a previously defined value to undefined. After a local assignment, the assigned value is read, although the value in the props object is still undefined, until it is discarded ([[ref:props.reassign.fallback]]).
- [[req:props.fallback.init]] When the value of the prop in the props object is undefined when the props declaration is evaluated, the fallback expression is evaluated at that point, during initialization (step 4 of [[ref:sec-initializeprop]]), even if the prop is never read afterwards.
- [[req:props.fallback.lazy]] A fallback expression that is not simple ([[ref:sec-issimplefallback]]) is not evaluated if the value in the props object is not undefined when the props declaration is evaluated and at every later read. It is evaluated later only when a read needs the fallback value.
- [[req:props.fallback.reactive]] The fallback value is the value of a derived ([[ref:sec-derived]]) whose function evaluates the fallback expression. While the fallback is in use, a change of a signal read by the fallback expression updates the prop.
- [[req:props.fallback.memo]] As for every derived, the fallback expression is not re-evaluated while the signals it read are unchanged: when the prop becomes undefined again, the previously computed fallback value is reused.
- [[req:props.fallback.not-proxied]] The fallback value of a non-bindable prop is not converted to a state proxy: mutating a fallback object does not update anything that reads it. (Fallbacks of bindable props are, see [[ref:bindable.fallback.proxy]].)

For a simple fallback expression, the following are implementation-defined (Annex E): whether it is evaluated when the props declaration is evaluated even though the prop has a value (which is observable, for example through a `valueOf` call made by a binary operator, a variable that is still in its temporal dead zone, or a variable that is reassigned later); whether it is evaluated again later or its first value is reused; and, for a written prop, whether a read after a local assignment ([[ref:props.reassign.fallback]]) yields the fallback value or the locally assigned value.

> NOTE: The reference implementation evaluates a simple fallback expression once, when the props declaration is evaluated, whether or not the prop has a value, and uses that value as the fallback; it does not create a derived for it. An identifier that refers to a state variable, a derived, a prop or a store subscription is compiled to a signal read and is therefore treated as not simple. For a bindable prop, a fallback expression that the reference implementation may need to convert to a state proxy (for example an identifier whose declaration initializes it with an object literal, or a conditional expression) is also treated as not simple. Every other fallback expression is evaluated lazily as specified by [[ref:sec-propvalue]].

### Reassigning props {#sec-props-reassign}

- [[req:props.reassign.local]] Assigning a value to the local binding of a prop that is not bound (IsBoundProp is false) changes the value read through that binding in the component, and does not change the parent's state or the props object.
- [[req:props.reassign.update-expression]] An update expression (`++`, `--`) on the local binding of a prop MUST evaluate like one on an ordinary variable that holds the prop's value: the old value is converted with ToNumeric, so a String becomes a Number and a BigInt changes by `1n`, and the postfix form yields the converted old value.
- [[req:props.reassign.parent-wins]] A locally assigned value is kept until a signal read by the props object's property getter changes or, while the getter yields undefined, the value of a fallback expression that is not simple changes; the prop then again reads the props object. If the parent writes its state without changing it (for example `value = value`), the local value is kept.

> NOTE: An assignment that follows a change of the parent's value directly, with no read or flush in between, is lost in the reference implementation when the assigned value equals the one that the prop had before the change: the local value is an override of a derived, which has this defect ([[ref:sec-annex-f-override-stale]]).

- [[req:props.reassign.fallback]] For a prop with a fallback expression that is not simple, if a signal read by the props object's property getter changes after a local assignment and the getter still yields undefined, the prop reads its fallback value again; the locally assigned value is discarded.
- [[req:props.reassign.element-binding]] A `bind:` directive on an element whose expression is the local binding of a non-bindable prop makes the prop written. Values written by the binding (for example by user input) are local assignments ([[ref:props.reassign.local]]): the component reads them, and the parent's state and the props object are not changed.
- [[req:props.reassign.not-proxied]] An object assigned to a non-bindable prop is not converted to a state proxy.
- [[req:props.reassign.for-head]] When the local binding of a prop is the target of the head of a `for`-`in` or `for`-`of` statement, each value that the statement assigns MUST be assigned as by an assignment expression ([[ref:props.reassign.local]]).

> NOTE: The reference implementation does not treat such a head as an assignment: for `let { a = 1 } = $props()`, `for (a of list)` throws or has no effect on the client, depending on the declaration. For example, a written prop `a` in `for (a in { x: 1, y: 2 })` is compiled to a call in the head (`for (a() in ...)`), so executing the statement throws a `ReferenceError` (invalid left-hand side) instead of assigning the prop. This is a defect with the two causes of [[ref:state.decl.for-head]]; the tests `06-props/assign-for-of-head` and `06-props/assign-for-in-head` are expected failures.

### Mutating props {#sec-props-mutation}

- [[req:props.mutate.plain]] Mutating a property of a prop value that is not a state proxy changes the object but does not update anything that reads it, except in the cases of [[ref:bindable.mutation.notify]] and when the property is an accessor whose setter writes state, such as a state field of a class instance ([[ref:sec-state-fields]]).
- [[req:props.mutate.proxy]] Mutating a property of a prop value that is a state proxy owned by an ancestor updates every reader of that state, in the parent and in the child.
- [[req:props.mutate.warning]] In development mode, the runtime MUST emit a warning with code `ownership_invalid_mutation` ([[ref:state.dev.ownership-mutation]], which defines this warning for all props) when a component evaluates an assignment expression or an update expression whose target is a member expression *m* and all of the following hold: the innermost object of *m* is the local binding of a prop of the pattern form, declared in shorthand form (`{ name }`, `{ name = fallback }`) or renamed (`{ key: name }`); the prop is identified by its prop name, not by its local binding; every property of the member chain of *m* is a non-computed `IdentifierName`, or a computed `Identifier` or `Literal`; the prop has not been assigned locally; the prop is present in the props object with a value that is not undefined, and not bound; the component has a parent component; and every value reached from the value of the prop by the keys of the chain, except the last key, is a state proxy. No warning is emitted when the prop is bound, when it is absent from the props object or its value there is undefined (so its fallback, if any, is in use), or in production mode.
- [[req:props.ownership.binding]] In development mode, when a component passes the local binding of one of its props declared in shorthand form, or a member expression whose innermost object is that binding, to a child component with `bind:`, and that prop is present in the props object and not bound, and the value of the bound expression is a state proxy, the runtime MUST emit a warning with code `ownership_invalid_binding` when the child component is created ([[ref:state.dev.ownership-binding]]). No warning is emitted when the component itself received the prop with `bind:`.

Whether `ownership_invalid_mutation` is emitted in the other cases (a member chain with another kind of computed key, a prop that was assigned locally, a member expression in a destructuring assignment target or in the head of a `for`-`in` or `for`-`of` statement, a logical assignment that short-circuits and so assigns nothing), and whether `ownership_invalid_binding` is emitted for a renamed prop or for a prop that was assigned locally, is implementation-defined (Annex E). These warnings are diagnostics only.

> NOTE: The reference implementation identifies the prop by its local binding name and follows the member chain from the props object rather than from the local value. It therefore never warns for a member chain with another kind of computed key (`obj[k.key]++`), and, after a local assignment, warns according to the parent's value rather than the local one. For a renamed prop it never emits `ownership_invalid_mutation` (unless the props object happens to have a property named like the local binding, in which case that property is checked). This contradicts [[ref:props.mutate.warning]] and [[ref:state.dev.ownership-mutation]]: the compiler passes the prop name to the runtime check separately and uses it only in the message. It is a reference defect, described with its evidence in the NOTE of [[ref:state.dev.ownership-mutation]]; the test `04-state/dev-ownership-mutation-renamed` is an expected failure.

### Rest props {#sec-props-rest}

- [[req:props.rest.contents]] The rest object of the pattern form exposes exactly the properties of the props object whose keys are not in ExcludedPropNames and are not implementation-reserved; its own keys are listed in the order of the props object. This includes a property destructured with a numeric key: `{ 1: one, ...rest }` excludes the key `"1"` from the rest object.

> NOTE: The reference implementation's client compiler puts the number itself, not the string `"1"`, in the set of excluded keys, so the property stays visible on the rest object (in `ownKeys`, `get` and `has`). Server rendering excludes it, so the two disagree. This is a defect: numeric keys are supported deliberately (sveltejs/svelte#10854, fixed by sveltejs/svelte#11539, 65223363e), the runtime declares the set as `Set<string>`, the compiler casts the key to a string without converting it, and the compiler's other uses of the key convert it (`exclude_props`, added by sveltejs/svelte#16898, 303750a12, and `prop_alias`). It is present at svelte 5.59.2 and unchanged on main at b3d8f3e68. [[ref:props.rest.contents]] states the intended behavior, which the server already follows.
- [[req:props.identifier.contents]] The object bound by the identifier form exposes exactly the properties of the props object that are not implementation-reserved, including `children` when the parent passed content ([[ref:sec-snippets-children]]).
- [[req:props.rest.reactive]] Reading a property of the rest object or of the identifier-form object reads the props object at the time of the read, with the same dependency tracking as [[ref:props.read.reactive]].
- [[req:props.rest.readonly]] Assigning a property of the rest object or of the identifier-form object does not change it. In development mode, the runtime MUST throw a runtime error with code `props_rest_readonly`. In production mode, the [[Set]] internal method returns false, so the assignment throws a `TypeError` in strict mode code.

### CreateRestProps ( P, excluded ) {#sec-createrestprops}

CreateRestProps returns a Proxy exotic object ([ECMA-262 §10.5](https://tc39.es/ecma262/#sec-proxy-object-internal-methods-and-internal-slots)) whose handler behaves as follows. *Reserved* is the implementation-defined list of reserved keys, all of which start with `$$`; a key is **hidden** if it is in *excluded* or in *Reserved*.

```algorithm
CreateRestProps(P, excluded)
1. Let hidden be the list-concatenation of excluded and Reserved.
2. Return a Proxy exotic object R whose handler has the following traps:
   a. get(target, key): if key is in hidden, return undefined; otherwise return ? Get(P, key).
   b. has(target, key): if key is in hidden, return false; otherwise return ? HasProperty(P, key).
   c. getOwnPropertyDescriptor(target, key): if key is in hidden, return undefined; if ? HasProperty(P, key) is true, return the PropertyDescriptor { [[Value]]: ? Get(P, key), [[Enumerable]]: true, [[Configurable]]: true }; otherwise return undefined.
   d. ownKeys(target): return the elements of ? P.[[OwnPropertyKeys]]() that are not in hidden, in order.
   e. set(target, key, value): if in development mode, throw a runtime error with code `props_rest_readonly`; otherwise return false.
```

The behavior of the other internal methods of the returned object is implementation-defined.

### InitializeProp ( P, key, fallback, bindable, written ) {#sec-initializeprop}

A **prop reference** is a Record with fields [[Props]], [[Key]], [[Fallback]] (an expression or ~empty~), [[FallbackDerived]] (a derived or ~empty~), [[Bindable]], [[Setter]] (a function or ~empty~) and [[Local]] (a derived or ~empty~).

```algorithm
InitializeProp(P, key, fallback, bindable, written)
1. Let ref be a new prop reference with [[Props]] P, [[Key]] key, [[Fallback]] fallback, [[FallbackDerived]] ~empty~, [[Bindable]] bindable, [[Setter]] ~empty~ and [[Local]] ~empty~.
2. If bindable is true and IsBoundProp(P, key) is true, set ref.[[Setter]] to a function that performs ? Set(P, key, v, true) for its argument v.
3. Let initial be ? Get(P, key).
4. If initial is undefined and fallback is not ~empty~, then
   a. Perform ? FallbackValue(ref).
   b. If ref.[[Setter]] is not ~empty~, throw a runtime error with code `props_invalid_value`.
5. If written is false, return ref.
6. If ref.[[Setter]] is not ~empty~, return ref.
7. Set ref.[[Local]] to CreateDerived(() => PropValue(ref)).
8. Return ref.
```

The error in step 4.b is specified in [[ref:bindable.bind-undefined]]. Step 4.a is what makes the fallback expression evaluated during initialization ([[ref:props.fallback.init]]).

### PropValue ( ref ) {#sec-propvalue}

```algorithm
PropValue(ref)
1. Let value be ? Get(ref.[[Props]], ref.[[Key]]).
2. If value is not undefined, return value.
3. If ref.[[Fallback]] is ~empty~, return undefined.
4. Return ? FallbackValue(ref).
```

### FallbackValue ( ref ) {#sec-fallbackvalue}

```algorithm
FallbackValue(ref)
1. Assert: ref.[[Fallback]] is not ~empty~.
2. If ref.[[FallbackDerived]] is ~empty~, then
   a. If ref.[[Bindable]] is true, set ref.[[FallbackDerived]] to CreateDerived(() => MaybeProxy(? Evaluate(ref.[[Fallback]]))).
   b. Else, set ref.[[FallbackDerived]] to CreateDerived(() => ? Evaluate(ref.[[Fallback]])).
3. Return Get(ref.[[FallbackDerived]]).
```

MaybeProxy(*v*) is CreateStateProxy(*v*) ([[ref:sec-state-proxies]]) when *v* is an array or a plain object, and *v* otherwise.

### ReadPropReference ( ref ) {#sec-readpropreference}

```algorithm
ReadPropReference(ref)
1. If ref.[[Local]] is ~empty~, return ? PropValue(ref).
2. Return Get(ref.[[Local]]).
```

### WritePropReference ( ref, value ) {#sec-writepropreference}

```algorithm
WritePropReference(ref, value)
1. If ref.[[Setter]] is not ~empty~, then
   a. Perform ? Call(ref.[[Setter]], undefined, « value »).
   b. Return value.
2. Assert: ref.[[Local]] is not ~empty~.
3. If ref.[[Bindable]] is true, let stored be MaybeProxy(value); else let stored be value.
4. Perform Set(ref.[[Local]], stored).
5. Return value.
```

Setting a derived (step 4) gives it a value until one of its dependencies changes, at which point it is re-evaluated ([[ref:sec-derived]]). This is what makes the parent's next change win ([[ref:props.reassign.parent-wins]]).

> NOTE: The reference implementation also returns the cached value of a prop reference without re-evaluating it when the prop is read after the component has been destroyed, or from a teardown function after a local assignment. Reads in these situations are implementation-defined. If the prop was assigned locally and never read before the component was destroyed, there is no cached value, and the reference returns an internal marker, a Symbol with the description `uninitialized`.

## Runtime semantics: server {#sec-props-rune-server}

- [[req:props.server.fallback]] During server rendering ([[ref:sec-term-server-rendering]]), a props declaration is evaluated as an ECMAScript destructuring of the props object with implementation-reserved properties removed: each prop is bound to the value of the props object, or, if that value is undefined, to the value of its fallback expression evaluated at that point; the rest binding and the identifier-form binding are ordinary objects.

Server rendering of a component evaluates its instance script once, so reactivity, local assignment and mutation have no observable effect on the server beyond what the script and template read.
