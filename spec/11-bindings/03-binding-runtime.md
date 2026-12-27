---
id: sec-bind-runtime
title: Runtime model of bindings
---

## Setting up a binding {#sec-bind-runtime-setup}

When a bound element that is a regular element or `svelte:element` is instantiated, each of its `bind:` directives is **set up**: the runtime computes BindingAccessors(directive) ([[ref:sec-bindingaccessors]]) and performs the operation that the clause of the binding name defines, with the element and the accessors. Bindings of `svelte:window`, `svelte:document` and `svelte:body` are set up as specified by [[ref:sec-special-elements]]; bindings on components by [[ref:sec-bind-component-props]]; `bind:this` by [[ref:sec-bind-this]].

- [[req:bind.runtime.after-attributes]] A binding other than `bind:this` MUST be set up after the attributes of its element, including spread attributes, have been applied for the first time, so that the binding observes them (for example the `type` of an `input` given by a spread attribute).
- [[req:bind.runtime.spread]] When a regular element has a spread attribute and a binding whose property the spread object also provides (for example `value` or `checked`), the bound value MUST win when the binding is set up, whatever the order of the spread attribute and the directive in the start tag, since the binding is set up after the attributes ([[ref:bind.runtime.after-attributes]]). When the spread attribute is later applied again with an object that provides the property with another value than before, the element property takes the value of the spread, and the bound value is not assigned (until an event of the binding). When the value is the same as before (SameValue), the property is left as it is (step 6.c of [[ref:sec-applyspreadattributes]]).
> NOTE: In async mode, when only the attributes of an element read a variable that a step of the instance script declares, the reference implementation sets the binding up before it applies the attributes, so a spread attribute replaces the bound value. This is a defect ([[ref:sec-annex-f-binding-before-blocked-attributes]]).

- [[req:bind.runtime.after-blockers]] In async mode ([[ref:sec-async-enabling]]), a binding (including `bind:this` and function bindings) whose expression reads a binding declared or assigned in a step of the instance script ([[ref:sec-async-script]]) MUST be set up after that step has completed, so that it reads the value the step gave.
- [[req:bind.runtime.update]] When an element changes in a way that a two-way or read-only binding observes (the events of [[ref:sec-bind-targets-table]] and the notifications defined by the clause of the binding), the runtime MUST read the element property and call \[\[Set\]\] with it synchronously, during the dispatch of the event. Readers of the bound value are then updated as for any other assignment ([[ref:sec-reactivity]]): template content that depends on it is updated by the next flush.
- [[req:bind.runtime.member]] For an assignment binding whose binding expression is a member expression, \[\[Set\]\] assigns the property denoted by the expression at the time of the assignment: computed keys are evaluated again for every assignment, and \[\[Get\]\] reads the same property.
- [[req:bind.runtime.function]] For a function binding, the runtime MUST obtain the value to write to the element by calling the getter, and MUST call the setter with the new value instead of assigning; nothing else is assigned.
- [[req:bind.runtime.function-readonly]] A read-only binding MUST NOT call the getter of a function binding, so any getter expression, including `null`, is allowed.
- [[req:bind.runtime.store]] When the binding expression is a store subscription `$store`, \[\[Set\]\] MUST call the `set` method of the store with the new value ([[ref:sec-store-subscription-assignment]]); on elements and on components alike. When the binding expression is a member expression whose innermost object is `$store` (`$user.name`), \[\[Set\]\] MUST assign the property of the current store value and then call the `set` method of the store with that value ([[ref:store.sub.mutate]]).

- [[req:bind.runtime.set-untracked]] The \[\[Set\]\] calls made by a binding after an event MUST happen outside of any reaction ([[ref:sec-reactivity-tracking]]), even when the event is dispatched while an effect is running: `$effect.tracking()` is false in a setter called by them, and the signals they read are not dependencies of that effect. They are allowed even when the element changes while an effect is running (for example when a focused element is removed).

> NOTE: The reference implementation calls the setters of some bindings, for example `bind:open`, `bind:textContent` and those of media elements, inside the reaction that dispatches the event ([[ref:sec-annex-f-binding-setter-tracked]]).

### Two-way bindings {#sec-bind-runtime-two-way}

A two-way binding keeps the element up to date with the bound value through a **binding effect**: an effect (kind `render` unless the clause of the binding says otherwise) that calls \[\[Get\]\], so that it depends on the signals read by the binding expression or getter, and writes the result to the element as the clause of the binding specifies. The binding effect runs when the binding is set up, and again whenever one of those signals changes.

### Read-only bindings {#sec-bind-runtime-read-only}

- [[req:bind.readonly.initial]] Unless the clause of the binding says otherwise, a read-only binding MUST call \[\[Set\]\] with the current value of the element property when it is set up, and again after each of its events.
- [[req:bind.readonly.not-written]] Assigning the bound value of a read-only binding MUST NOT change the element.

### BindProperty ( element, property, events, accessors, direction ) {#sec-bindproperty}

The abstract operation BindProperty is used by the bindings of [[ref:sec-bind-targets-table]] that read and write a single property of the element and are notified by events.

```algorithm
BindProperty(element, property, events, accessors, direction)
1. Let handler be a new abstract closure with no parameters that performs the following steps:
   a. Let value be ? Get(element, property).
   b. Perform ? accessors.[[Set]](value).
   c. Return unused.
2. For each event name e of events, add an event listener for e to element that performs handler().
3. If direction is two-way, then
   a. Create a binding effect that performs the following steps:
      i. Let value be ? accessors.[[Get]]().
      ii. Perform ? Set(element, property, value, true).
4. Else,
   a. Perform handler().
5. Return unused.
```

- [[req:bind.property.bidirectional]] A two-way binding set up with BindProperty (`indeterminate`, `open`) MUST write the bound value to the property without conversion when it is set up and whenever it changes, and MUST NOT write the property back to the bound value when it is set up.
- [[req:bind.property.readonly]] A read-only binding set up with BindProperty (`naturalWidth`, `naturalHeight`, `videoWidth`, `videoHeight`, `duration`) MUST assign the current value of the property when it is set up, and again after each of its events.

## Event ordering {#sec-bind-runtime-events}

The listeners that a binding adds to its element are added with `addEventListener` on the element itself.

- [[req:bind.runtime.handler-order-delegated]] For an event that is delegated ([[ref:sec-event-delegation]]), such as `input` and `change`, the handler of an event attribute on the bound element MUST observe the bound value already assigned by the binding.
- [[req:bind.runtime.handler-order-direct]] For an event that is not delegated, such as `toggle`, the handler of an event attribute on the bound element MUST likewise observe the bound value already assigned by the binding, whatever their order in the start tag ([[ref:event.attach.after-bindings]]).

> NOTE: The reference implementation adds the listener of the event attribute before the listeners of the bindings for an event that is not delegated, so the handler observes the bound value before the binding assigns it. This is the defect of [[ref:sec-annex-f-attach-order]]; the test `11-bindings/handler-order-non-delegated` is an expected failure. An earlier version of this requirement stated the order of the reference implementation and contradicted [[ref:event.attach.after-bindings]].

## Development mode diagnostics {#sec-bind-runtime-dev}

- [[req:bind.dev.non-reactive]] In development mode on the client, for an assignment binding in runes mode whose binding expression is a member expression `o.p` (or `o[k]`) whose innermost object is not a store subscription, the runtime MUST check the binding with CheckBindingReactivity below and emit the runtime warning `binding_property_non_reactive` at most once for that binding. For `bind:this` on a regular element or `svelte:element`, this applies only when the bound element has an enclosing if, each, await or key block in the template of the component; for `bind:this` and prop bindings on a component, it applies wherever the component is. The warning is not emitted for function bindings, and it is suppressed by a `svelte-ignore binding_property_non_reactive` comment that applies to the bound element ([[ref:sec-svelte-ignore]]).

### CheckBindingReactivity ( directive ) {#sec-checkbindingreactivity}

CheckBindingReactivity is performed when the binding is set up, in an effect (kind `render`), so it runs again whenever a signal read by its step 2 changes.

```algorithm
CheckBindingReactivity(directive)
1. If the warning has already been emitted for directive, return.
2. Let object be ? Evaluate(o) and key be the property key denoted by the member expression (evaluating k for o[k]), both tracked.
3. If evaluating o read a store value indirectly, return. This is the case when o is, or is reached from, the item of an each block whose collection expression references a store subscription `$store`, or a prop of the component that the parent binds to a store subscription or to a member of one (`bind:obj={$store}`).
4. Read object[key] in a new tracking context (a nested effect), and let dependencies be the signals that the read depends on.
5. If dependencies is empty, emit a runtime warning with code `binding_property_non_reactive` and remember that it has been emitted for directive.
```

The check therefore happens again when the object is replaced: binding to `o.a` where `o` is first a state proxy and later a plain object emits the warning after the replacement.

The development mode warning `ownership_invalid_binding`, emitted when a component binds a prop that it did not receive as bound, is specified by [[ref:props.ownership.binding]].

> NOTE: The reference implementation defines the runtime error codes `bind_not_bindable` and `bind_invalid_export` but never emits them; a conforming implementation does not reject a binding to a prop that is not bindable ([[ref:bindable.not-bindable]]).

## Interaction with actions {#sec-bind-runtime-actions}

When a regular element has both `bind:` directives (other than `bind:this`) and `use:` directives, the bindings are set up in an effect, after the element has been inserted; the relative order of setting up the bindings and running the actions is implementation-defined.
