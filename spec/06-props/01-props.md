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

- [[req:props.early.placement]] It is a compile error with code `props_invalid_placement` if a `$props()` call is not the initializer of a `VariableDeclarator` whose `VariableDeclaration` is a statement at the top level of the instance script ([[ref:sec-script-content]]). In particular, `$props()` is rejected in the module script, in a `.svelte.js` or `.svelte.ts` module, inside a function or a nested block, as an expression statement, as the right-hand side of an assignment, as the object of a member expression, and in template expressions.
- [[req:props.decl.kinds]] The `VariableDeclaration` of a props declaration MAY be a `let`, `const` or `var` declaration, MAY contain other declarators, and MAY carry a type annotation when the component uses TypeScript ([[ref:sec-typescript]]).
- [[req:props.early.duplicate]] It is a compile error with code `props_duplicate` if a component contains more than one `$props()` call. A `$props.id()` call ([[ref:sec-props-id]]) does not count as a `$props()` call.
- [[req:props.early.arguments]] It is a compile error with code `rune_invalid_arguments` if a `$props()` call has any argument.
- [[req:props.early.spread]] It is a compile error with code `rune_invalid_spread` if an argument of a `$props()` call is a `SpreadElement`.
- [[req:props.early.identifier]] It is a compile error with code `props_invalid_identifier` if the target of a props declaration is neither a `BindingIdentifier` nor an `ObjectBindingPattern` (for example, an `ArrayBindingPattern`).
- [[req:props.early.computed]] It is a compile error with code `props_invalid_pattern` if a property of the pattern form has a computed key.
- [[req:props.early.nested]] It is a compile error with code `props_invalid_pattern` if the element of a property of the pattern form, after removing its initializer, is not a `BindingIdentifier` (a nested object or array pattern).
- [[req:props.early.illegal-name]] It is a compile error with code `props_illegal_name` if the prop name of a property of the pattern form starts with `$$`.

> NOTE: The reference implementation applies `props_illegal_name` only when the key is an `IdentifierName`, and accepts `{ '$$foo': foo } = $props()`. That is inconsistent with the purpose of the check (names starting with `$$` are reserved for the implementation, see [[ref:sec-props-conventions]]), so this specification applies it to every key form. A shorthand property such as `{ $$foo }` is rejected earlier with `dollar_prefix_invalid`, because it declares a binding whose name starts with `$` ([[ref:sec-dollar-prefix]]). A prop whose name starts with a single `$` is valid when it is renamed (`{ $a: a }`).

## Static semantics: warnings {#sec-props-rune-warnings}

- [[req:props.warn.custom-element]] When the component is compiled as a custom element ([[ref:sec-svelte-options-custom-element]]) and its `customElement` options do not include a `props` property, the compiler MUST emit a warning with code `custom_element_props_identifier` for a props declaration in the identifier form, and for one in the pattern form that has a rest property. No warning is emitted for a pattern without a rest property.
- [[req:props.warn.referenced-locally]] The compiler MUST emit a warning with code `state_referenced_locally` ([[ref:state.warn.referenced-locally]]) for a read of the local binding of a non-bindable prop, of the rest binding, or of the identifier-form binding, when the read occurs at the same function depth as the props declaration (that is, not inside a function, a `$derived` expression, or a fallback expression of the props declaration). Reads of bindable props do not cause this warning.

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

Every prop of a props declaration is classified as **written** if the component contains an assignment or update expression whose target is its local binding, or a member assignment or update rooted at its local binding, or a `bind:` directive whose expression is its local binding.

## Runtime semantics: client {#sec-props-rune-client}

When the instance script executes a props declaration with props object *P*, each binding declared by it is initialized as follows.

- The identifier form binds the identifier to CreateRestProps(*P*, « ») ([[ref:sec-createrestprops]]).
- The rest property of the pattern form binds its identifier to CreateRestProps(*P*, ExcludedPropNames(*declarator*)).
- Every other property binds its local binding to the prop reference returned by InitializeProp(*P*, *name*, *fallback*, *bindable*, *written*) ([[ref:sec-initializeprop]]), where *name* is the prop name, *fallback* is the fallback expression or ~empty~, *bindable* indicates whether the prop is bindable, and *written* indicates whether the prop is written. Reading the local binding performs ReadPropReference ([[ref:sec-readpropreference]]); assigning to it performs WritePropReference ([[ref:sec-writepropreference]]).

### Reading props {#sec-props-reading}

- [[req:props.read.value]] Reading the local binding of a prop yields the value of the property of the props object named by the prop name, when that value is not undefined. This holds for shorthand, renamed, string-keyed and numeric-keyed properties.
- [[req:props.decl.rename]] The local binding of a renamed property (`key: name`) is `name`; the prop it reads is named by `key`.
- [[req:props.read.current]] Each read of a prop reads the props object at the time of the read. A read that happens after the parent changed the value it passes, but before the change is flushed, yields the new value.
- [[req:props.read.reactive]] A read of a prop inside a reaction ([[ref:sec-term-reaction]]) makes the reaction depend on the signals read by the props object's property getter, so that the reaction re-runs when the value passed by the parent changes. This includes props passed with a spread attribute in the parent, and properties that the spread object acquires later.

### Fallback values {#sec-props-fallback}

- [[req:props.fallback.undefined]] When the value of the prop in the props object is undefined (including when the property is absent), reading the prop yields its fallback value. Values other than undefined, including null, 0 and the empty string, are used as they are.
- [[req:props.fallback.reapply]] The fallback applies on every read for which the value in the props object is undefined, including after the parent changed a previously defined value to undefined.
- [[req:props.fallback.lazy]] The fallback expression is evaluated only when a read needs the fallback value; it is not evaluated if the value in the props object is never undefined when read.
- [[req:props.fallback.reactive]] The fallback value is the value of a derived ([[ref:sec-derived]]) whose function evaluates the fallback expression. While the fallback is in use, a change of a signal read by the fallback expression updates the prop.
- [[req:props.fallback.memo]] As for every derived, the fallback expression is not re-evaluated while the signals it read are unchanged: when the prop becomes undefined again, the previously computed fallback value is reused.
- [[req:props.fallback.not-proxied]] The fallback value of a non-bindable prop is not converted to a state proxy: mutating a fallback object does not update anything that reads it. (Fallbacks of bindable props are, see [[ref:bindable.fallback.proxy]].)

> NOTE: A fallback expression consisting only of literals and identifiers that do not refer to reactive state is observably the same whether it is evaluated eagerly or lazily; implementations may evaluate such expressions eagerly.

### Reassigning props {#sec-props-reassign}

- [[req:props.reassign.local]] Assigning a value to the local binding of a prop that is not bound (IsBoundProp is false) changes the value read through that binding in the component, and does not change the parent's state or the props object.
- [[req:props.reassign.parent-wins]] A locally assigned value is kept until a signal read by the props object's property getter changes; the prop then again reads the props object. If the parent writes its state without changing it (for example `value = value`), the local value is kept.
- [[req:props.reassign.not-proxied]] An object assigned to a non-bindable prop is not converted to a state proxy.

### Mutating props {#sec-props-mutation}

- [[req:props.mutate.plain]] Mutating a property of a prop value that is not a state proxy changes the object but does not update anything that reads it.
- [[req:props.mutate.proxy]] Mutating a property of a prop value that is a state proxy owned by an ancestor updates every reader of that state, in the parent and in the child.
- [[req:props.mutate.warning]] In development mode, when a component mutates (by assignment or update expression) a property reached from the local binding of a prop through state proxies only, the prop is present in the props object and not bound, and the component has a parent component, the runtime MUST emit a warning with code `ownership_invalid_mutation` ([[ref:state.dev.ownership-mutation]], which defines this warning for all props). No warning is emitted when the prop is bound, when it is absent from the props object (so its fallback is in use), or in production mode.
- [[req:props.ownership.binding]] In development mode, when a component passes the local binding of one of its props to a child component with `bind:`, and that prop is present in the props object, not bound, and its value is a state proxy, the runtime MUST emit a warning with code `ownership_invalid_binding` when the child component is created ([[ref:state.dev.ownership-binding]]). No warning is emitted when the component itself received the prop with `bind:`.

### Rest props {#sec-props-rest}

- [[req:props.rest.contents]] The rest object of the pattern form exposes exactly the properties of the props object whose keys are not in ExcludedPropNames and are not implementation-reserved; its own keys are listed in the order of the props object.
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

A **prop reference** is a Record with fields [[Props]], [[Key]], [[Fallback]] (an expression or ~empty~), [[FallbackDerived]] (a derived or ~empty~), [[Bindable]], [[Setter]] (a function or ~empty~), [[Local]] (a derived or ~empty~) and [[Destroyed]].

```algorithm
InitializeProp(P, key, fallback, bindable, written)
1. Let ref be a new prop reference with [[Props]] P, [[Key]] key, [[Fallback]] fallback, [[FallbackDerived]] ~empty~, [[Bindable]] bindable, [[Setter]] ~empty~ and [[Local]] ~empty~.
2. If bindable is true and IsBoundProp(P, key) is true, set ref.[[Setter]] to a function that performs ? Set(P, key, v, true) for its argument v.
3. Let initial be ? Get(P, key).
4. If initial is undefined and fallback is not ~empty~, then
   a. If ref.[[Setter]] is not ~empty~, throw a runtime error with code `props_invalid_value`.
5. If written is false, return ref.
6. If ref.[[Setter]] is not ~empty~, return ref.
7. Set ref.[[Local]] to CreateDerived(() => PropValue(ref)).
8. Return ref.
```

The error in step 4.a is specified in [[ref:bindable.bind-undefined]].

### PropValue ( ref ) {#sec-propvalue}

```algorithm
PropValue(ref)
1. Let value be ? Get(ref.[[Props]], ref.[[Key]]).
2. If value is not undefined, return value.
3. If ref.[[Fallback]] is ~empty~, return undefined.
4. If ref.[[FallbackDerived]] is ~empty~, then
   a. If ref.[[Bindable]] is true, set ref.[[FallbackDerived]] to CreateDerived(() => MaybeProxy(? Evaluate(ref.[[Fallback]]))).
   b. Else, set ref.[[FallbackDerived]] to CreateDerived(() => ? Evaluate(ref.[[Fallback]])).
5. Return Get(ref.[[FallbackDerived]]).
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

> NOTE: The reference implementation also returns the cached value of a prop reference without re-evaluating it when the prop is read after the component has been destroyed, or from a teardown function after a local assignment. Reads in these situations are implementation-defined.

## Runtime semantics: server {#sec-props-rune-server}

- [[req:props.server.fallback]] During server rendering ([[ref:sec-term-server-rendering]]), a props declaration is evaluated as an ECMAScript destructuring of the props object with implementation-reserved properties removed: each prop is bound to the value of the props object, or, if that value is undefined, to the value of its fallback expression evaluated at that point; the rest binding and the identifier-form binding are ordinary objects.

Server rendering of a component evaluates its instance script once, so reactivity, local assignment and mutation have no observable effect on the server beyond what the script and template read.
