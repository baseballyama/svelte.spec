---
id: sec-legacy-state
title: Legacy state
---

In a legacy component there is no `$state` rune. Instead, the variables of the instance script that the template or a reactive statement can observe are reactive implicitly: assigning them, or mutating the objects they hold, updates everything that depends on them. Reactivity is triggered by assignment, not by reading or mutating through other references.

## Static semantics: legacy state {#sec-legacy-state-classification}

### IsLegacyState ( binding, component ) {#sec-islegacystate}

```algorithm
IsLegacyState(binding, component)
1. Assert: component is a legacy component and binding is an instance binding of component.
2. If binding is a prop ([[ref:sec-legacy-props]]), is implicitly declared by a reactive statement ([[ref:sec-legacy-reactive-implicit]]) or is declared by an import declaration ([[ref:legacy.state.import-mutation]]), return false (it is reactive by those clauses).
3. If binding is updated, then
   a. If binding has a reference in the template of component (anywhere in the template, including inside functions defined in it, event handlers and directive values), return true.
   b. If binding has a reference inside a reactive statement of component ([[ref:sec-legacy-reactive-declarations]]), return true.
4. If binding is declared with let, var or const (not by a function or class declaration), then
   a. If binding is referenced in the collection expression of an each block of the template one of whose context bindings ([[ref:sec-legacy-each-item-assignment]]) is updated, return true.
   b. If binding is an element of EachCollectionBindings(b) ([[ref:sec-eachcollectionbindings]]) for an each block b of the template one of whose context bindings is mutated (it is the root of the target of an assignment or update expression whose target is a member expression, or of a `bind:` directive whose expression is a member expression), return true.
5. Return false.
```

> NOTE: The reference implementation (svelte 5.59.2) fails this requirement for class declarations, which is a bug. The declaration of a class is never compiled to a source, but a class referenced in the collection expression of an each block whose item is updated is turned into legacy state, so it is read as a source and the component throws when the collection expression is evaluated on the client; the server renders it. The same defect was acknowledged and fixed for imports (sveltejs/svelte#13876, fixed by sveltejs/svelte#13892, commit 4cf2d4a90) and function declarations (sveltejs/svelte#17393, fixed by sveltejs/svelte#17431, commit ac7c7646b), and Svelte 4 renders such a component. Step 4 excludes class declarations; making them sources, as Svelte 4 did, would be another remedy, so only the crash is a violation ([[ref:legacy.state.each-item-class]]). A class declaration that is itself updated (step 3), as by `Counter.n += 1` with a reference in the template, is classified in other code, which those two changes do not concern, but its declaration is not compiled to a source either and the component throws on the client ([[ref:legacy.state.mutated-class]], test `91-legacy/state-mutated-class`); whether it is to become reactive as in Svelte 4 is the same open question.

An instance binding for which IsLegacyState is true is **legacy state**. Apart from the store names of [[ref:store.sub.legacy-reassigned-let]], which are legacy state also when they are declared in the module script and when no step above applies, a module-script binding is never legacy state, and neither is a binding declared inside a function of the instance script.

- [[req:legacy.state.assignment]] Assigning a binding that is legacy state (with `=`, a compound assignment operator or an update expression) MUST update every part of the template and every reactive statement that depends on it, at the next flush.
- [[req:legacy.state.classification]] An instance binding that is not legacy state MUST NOT be reactive: assigning it (for example inside a function of the instance script, when the binding is referenced neither in the template nor in a reactive statement) causes no update, no `beforeUpdate` or `afterUpdate` callback and no reactive statement to run.
- [[req:legacy.state.const-mutation]] A `const` binding that is mutated in the component (an assignment or update expression whose target is a member expression rooted at it) and referenced in the template is legacy state: the mutation MUST update the template.
- [[req:legacy.state.module-script]] Bindings of the module script, other than the store names of [[ref:store.sub.legacy-reassigned-let]], MUST NOT be reactive in legacy mode: assigning them, even from the template, does not update the template.

> NOTE: Whether a binding is legacy state depends only on static analysis of the component. A variable that is assigned only inside a function of the instance script and read only by other functions of the instance script is not legacy state even when those functions are called from the template.

## Runtime semantics: legacy state {#sec-legacy-state-runtime}

Each legacy state binding is held in a source ([[ref:sec-createsource]]) created when its declaration is evaluated, with the initializer value (or undefined) as initial value and with the equality function

- SafeEquals ([[ref:sec-safeequals]]) if the component is not immutable;
- StrictEquals ([[ref:sec-strictequals]]) if the component is immutable ([[ref:sec-legacy-immutable]]).

A read of the binding is Get of its source. A write is performed as follows.

### LegacyAssign ( binding, value ) {#sec-legacyassign}

```algorithm
LegacyAssign(binding, value)
1. Let s be the source of binding.
2. Perform Set(s, value) ([[ref:sec-set]]).
3. Return value.
```

### LegacyMutate ( binding, mutation ) {#sec-legacymutate}

*mutation* is an assignment or update expression whose target is a member expression rooted at *binding* (for example `obj.a.b = 1`, `arr[i]++`, `obj.n += 1`).

```algorithm
LegacyMutate(binding, mutation)
1. Let result be ? Evaluate(mutation), reading binding with Untrack.
2. Let s be the source of binding.
3. Perform Set(s, the current value of s) ([[ref:sec-set]]).
4. Return result.
```

Because the source of a mutated binding is set to the same object, the mutation invalidates the binding only if the equality function considers an object unequal to itself, which SafeEquals does and StrictEquals does not.

- [[req:legacy.state.mutation]] An assignment or update expression whose target is a member expression rooted at a legacy state binding MUST invalidate that binding as a whole: every expression that reads the binding (not only those that read the mutated property) is updated, and every reactive statement that depends on the binding runs again.
- [[req:legacy.state.equality]] Assigning a legacy state binding of a component that is not immutable MUST NOT invalidate the binding when the old and the new values are the same primitive value or are both NaN, and MUST invalidate it when the new value is an object, even the same object.
- [[req:legacy.state.method-call]] Calling a method that mutates the value of a legacy state binding (for example `arr.push(x)`) is not an assignment and MUST NOT invalidate the binding.
- [[req:legacy.state.self-assignment]] A self-assignment (`arr = arr`) of a legacy state binding whose value is an object MUST invalidate the binding.
- [[req:legacy.state.import-mutation]] An assignment or update expression whose target is a member expression rooted at an import binding of the instance script MUST invalidate that import: the template expressions that read it are updated. An import is not legacy state, so the mutation is not a change of an update signal of the component ([[ref:sec-legacy-lifecycle-client]]).

> NOTE: The equality of a legacy state binding decides whether a write is stored at all: a value that compares equal to the current value is not stored, and reactions are not invalidated (step 1 of [[ref:sec-internalset]]). For example, after `z = -0` while `z` holds `0`, reading `z` yields `+0` (SafeEquals and StrictEquals both consider `0` and `-0` equal), so `1 / z` is `Infinity`.

## Assignment to each block context bindings {#sec-legacy-each-item-assignment}

In runes mode, assigning a binding declared by the context pattern of an each block is an error ([[ref:scope.assign.each-item]]). In legacy mode it is permitted, and writes through to the collection.

### EachCollectionBindings ( block ) {#sec-eachcollectionbindings}

*block* is an each block of a legacy component. The result is the bindings of its collection expression, followed transitively through implicitly declared reactive bindings ([[ref:sec-legacy-reactive-implicit]]).

```algorithm
EachCollectionBindings(block)
1. Let result be a new empty List.
2. Let Add(b) be the following steps:
   a. If result contains b, return.
   b. Append b to result.
   c. If b is implicitly declared by a reactive statement, then let r be the last reactive statement, in source order, whose body is an assignment expression that assigns b, and for each dependency d of r ([[ref:sec-legacy-reactive-dependencies]]), perform Add(d).
3. For each binding b referenced by an identifier in the collection expression of block that is not declared by a function declaration, perform Add(b).
4. Return result.
```

A binding declared with `let` (or `var`) and then assigned by a reactive statement is not implicitly declared, so EachCollectionBindings does not follow it to the dependencies of that statement.

### LegacyEachItemAssign ( binding, value ) {#sec-legacyeachitemassign}

*binding* is a binding declared by the context pattern of an each block *b* (the whole context when the pattern is an identifier, or a binding of a destructuring pattern) in a legacy component. Let *collection* be the array of the current iteration of *b* and *i* the index of the item.

```algorithm
LegacyEachItemAssign(binding, value)
1. If the context pattern of b is an identifier, perform ? Set(collection, ToString(i), value, true).
2. Else, perform ? PutValue on the place in collection[i] that binding was destructured from (for example collection[i].n for the pattern { n }), with value.
3. Invalidate every legacy state binding (and every implicitly declared reactive binding) that is an element of EachCollectionBindings(b), or of EachCollectionBindings(e) for an each block e that encloses b, as by LegacyMutate, and invalidate every prop that is such an element as by a mutation of the prop ([[ref:legacy.props.mutation-unbound]]). Also invalidate every such element that is a binding declared by the context pattern of an each block e that encloses b: the item of the current iteration of e is treated as changed, so that every template expression that references it is evaluated again.
4. Return value.
```

A mutation whose target is rooted at a context binding of *b* (for example `item.n += 1`) performs step 3 of LegacyEachItemAssign after the mutation, and evaluates to the value of the mutation.

> NOTE: In the reference implementation both evaluate to `undefined`, because the call that performs step 3 is the last element of the generated sequence expression. This is a defect ([[ref:sec-annex-f-each-item-value]]).

A binding declared by a rest element of the context pattern is not the value of a place in the item but a new object ([[ref:each.bind-rest]]). Assigning or mutating it writes nothing to the collection. Whether later reads of the binding yield the written value is implementation-defined (Annex E).

- [[req:legacy.state.each-item-assign]] In a legacy component, assigning (or binding with `bind:`) a binding declared by the context pattern of an each block MUST write the value into the corresponding element (or property of the element) of the collection, and MUST invalidate the bindings of EachCollectionBindings of the block.
- [[req:legacy.state.each-item]] Mutating an each block item (an assignment whose target is a member expression rooted at a context binding) MUST invalidate the legacy state bindings referenced in the collection expression of the each block, so that everything that depends on them is updated (step 4 of IsLegacyState makes them legacy state).
- [[req:legacy.state.each-item-transitive]] When the collection expression references an implicitly declared reactive binding, mutating an item (or binding a property of it with `bind:`) MUST also invalidate the dependencies of the reactive statement that assigns that binding, transitively, so that the statements and template expressions that depend on them run again. A binding declared with `let` and assigned by a reactive statement MUST NOT be followed in this way.
- [[req:legacy.state.each-item-enclosing]] Assigning or mutating an item of an each block nested in other each blocks MUST also invalidate the legacy state bindings, implicitly declared reactive bindings and props of EachCollectionBindings of the enclosing each blocks.
- [[req:legacy.state.each-item-class]] A component in which a binding declared by a class declaration is referenced in the collection expression of an each block whose item is updated MUST be instantiated normally. Whether the update then makes the parts of the template that depend on the class run again is implementation-defined (Annex E). (The reference implementation fails this requirement; see the NOTE in [[ref:sec-islegacystate]].)
- [[req:legacy.state.mutated-class]] A component in which a binding declared by a class declaration is mutated and referenced in the template MUST be instantiated normally. (The reference implementation fails this requirement; see the NOTE in [[ref:sec-islegacystate]].)

## Select elements with bind:value {#sec-legacy-select-indirect}

- [[req:legacy.state.select-indirect]] In a legacy component, when a `select` element has a `bind:value` directive whose expression is an identifier or a member expression rooted at a binding *s*, a mutation whose target is a member expression rooted at *s* (for example `s.label = 'X'`) MUST also invalidate, as by LegacyMutate ([[ref:sec-legacymutate]]), every legacy state binding other than *s* that is referenced inside the `select` element (in its attributes and directives and in its content, including nested scopes, such as the collection of an each block that renders its `option` elements). Assigning *s* itself does not do this, and without `bind:value` a mutation of *s* invalidates only *s*.

## Template expressions {#sec-legacy-template-expressions}

In runes mode, and in an unmarked legacy component, the dependencies of a template expression are the signals read while it is evaluated ([[ref:sec-get]]). In a marked legacy component, an expression that contains a call, a member expression or an assignment has **static dependencies** instead:

### LegacyTemplateDependencies ( expression ) {#sec-legacytemplatedependencies}

```algorithm
LegacyTemplateDependencies(expression)
1. Let deps be a new empty List.
2. For each binding b referenced by an identifier in expression (including inside functions in expression), do
   a. If b is a declared binding that is legacy state, a prop, an implicitly declared reactive binding, a store subscription, an import binding, a binding declared by the template (an each context, a let: directive, a snippet parameter, ...), $$props or $$restProps, append b to deps.
3. Return deps.
```

The expression is then evaluated as follows: each binding of LegacyTemplateDependencies(expression) is read (with Get, and for props, imports, `$$props`, `$$restProps`, and the bindings of `let:` directives, const tags and the `then` and `catch` branches of await blocks, then with ReadNestedState of the value, so that changes to nested deeply reactive state are dependencies), and then the expression is evaluated with Untrack ([[ref:sec-untrack]]).

### ReadNestedState ( value ) {#sec-readnestedstate}

```algorithm
ReadNestedState(value)
1. If value is not an Object, return.
2. If value is a state proxy ([[ref:sec-state-proxies]]), read every enumerable property of value, and of the objects found in this way, recursively, and return.
3. If value is an array, return.
4. For each enumerable property key k of value (own or inherited), do
   a. Let v be value[k].
   b. If v is a state proxy, perform ReadNestedState(v).
```

Whether state is also read that is nested more deeply in objects that are not state proxies (a state proxy in an array, or in an object that is a property of an object) is implementation-defined (Annex E).

Whether state nested in the value of an each context or of a snippet parameter is read (so whether `{item.v}` is updated when `item` is a state proxy whose property `v` changes) is implementation-defined too. The slot props object that a slot element passes to a snippet block is an exception: a change of one of its slot props MUST update the expressions that read that property of the parameter ([[ref:legacy.slot.interop-snippet]]).

> NOTE: The reference implementation reads the nested state of the bindings listed above and not that of each contexts and snippet parameters. A legacy component is not meant to follow deeply reactive state that other modules create with runes: the maintainers call its loss in marked legacy components, since sveltejs/svelte#16100, expected (sveltejs/svelte#17677, sveltejs/svelte#16203).

- [[req:legacy.template.coarse]] In a marked legacy component, a template expression that contains a call MUST be updated when, and only when, one of its static dependencies changes; state that is read only inside the called function is not a dependency. The `this` expression of `svelte:component` and of `svelte:element` is an exception: it MUST be evaluated again when one of its static dependencies changes that its last evaluation read, but whether it is also evaluated again when a static dependency changes that its last evaluation did not read (for example `b` in `f(a ? c : b)` while `a` is true), or when state read only inside a called function changes, is implementation-defined ([[ref:sec-annex-e-legacy]]).
- [[req:legacy.template.unmarked]] In an unmarked legacy component, a template expression MUST depend on the signals read during its evaluation, as in runes mode (including state read inside called functions).

## The immutable option {#sec-legacy-immutable}

A legacy component is **immutable** when its `svelte:options` element has the attribute `immutable` with the value `true` (or no value) ([[ref:sec-svelte-options]]), or when it has no such attribute and the `immutable` compile option is `true` ([[ref:sec-compile-options]]). An `immutable` attribute takes precedence over the compile option ([[ref:options.combine.element-wins]]), so `immutable={false}` makes the component not immutable whatever the option. Runes-mode components behave as if immutable; the option has no other effect on them.

- [[req:legacy.immutable.equality]] In an immutable component, the sources of legacy state bindings and of implicitly declared reactive bindings MUST use StrictEquals: assigning the same object does not invalidate the binding, and a mutation (which sets the same object) does not either. This includes a mutation that a child component makes through `bind:`.

> NOTE: The reference implementation crashes, or renders nothing, when an immutable component mutates a binding that it never assigns. This is a defect ([[ref:sec-annex-f-immutable-mutated]]); the test `91-legacy/immutable-mutated-not-assigned` is an expected failure.

A mutation that did not invalidate the binding can become visible later: a template expression that is evaluated again for another reason reads the current value of the object. Whether a change of an unrelated binding causes such an evaluation, as when the implementation updates several expressions of a fragment together, is implementation-defined (Annex E).

- [[req:legacy.immutable.svelte-options]] `<svelte:options immutable />` MUST have the same effect as the `immutable` compile option, and `<svelte:options immutable={false} />` MUST make the component not immutable when the compile option is `true`.
- [[req:legacy.immutable.props]] In an immutable component, a prop that the parent did not bind MUST be considered changed only when the parent passes a value that is not StrictEquals to the previous one; a mutation of the object, by the parent or by the component itself, does not change the prop. (For a bound prop, see [[ref:sec-createlegacyprop]].) Without `immutable`, a prop whose value is an object is considered changed whenever the parent invalidates it ([[ref:legacy.props.object-change]]).
- [[req:legacy.immutable.deprecated]] The compiler MUST emit the warning `options_deprecated_immutable` when the `immutable` attribute of `svelte:options` is present in a component in runes mode. A `svelte-ignore` comment before the `svelte:options` element does not suppress the warning, because the element is not a node of the root fragment ([[ref:sec-svelte-ignore-scope]]). (The `immutable` compile option itself is warned about by option validation, [[ref:sec-compile-options]].)
