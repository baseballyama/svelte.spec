---
id: sec-bind-form-controls
title: Bindings of form controls
---

This clause specifies `bind:value` on `input` and `textarea`, `bind:checked`, `bind:indeterminate`, `bind:group` and `bind:files`. `bind:value` on `select` is specified by [[ref:sec-bind-select]].

Two values are **the same** if SameValue holds for them after replacing each state proxy by the object it proxies ([[ref:sec-state-proxies]]).

## Form reset {#sec-bind-form-reset}

The bindings of this clause and of [[ref:sec-bind-select]] register a **reset handler** on their element. When a `reset` event is dispatched to a form (the runtime listens on the document in the capture phase), the runtime waits until the dispatch of the event has finished and the browser has reset the controls (at least for a microtask), and then, if the event was not canceled, runs the reset handlers of every element of the form's `elements` collection, in that order. An element with several such bindings (for example `bind:checked` and `bind:group`) runs their reset handlers in the order the bindings were set up.

- [[req:bind.form-reset.canceled]] If any listener prevented the default action of the `reset` event (its `defaultPrevented` attribute is true when its dispatch has finished), the runtime MUST NOT run the reset handlers, so the bound values stay unchanged.

- [[req:bind.form-reset.pending-flush]] A flush whose microtask was queued before the `reset` event was dispatched ([[ref:batch.microtask-order]]) MUST be performed before the reset handlers run: when the program assigns state and then calls `form.reset()` in the same task, the handlers see the options, default values and group members of the updated DOM.

The order of the reset handlers and of a flush that is scheduled after the dispatch has started, for example by an assignment that follows `form.reset()` in the same task, is implementation-defined ([[ref:sec-annex-e-11-bindings]]).

> NOTE: The reference implementation reads `defaultPrevented` in a microtask. In an event that the browser dispatches (a click on a reset button), microtasks run between the listeners, so this is before the listeners of the form are called ([[ref:sec-annex-f-native-reset-cancel]]).

## bind:value on input and textarea {#sec-bind-value}

An `input` is **number-like** if its `type` property is `number` or `range` at the time of the conversion. ToBoundNumber(s) is null if s is the empty String, and ToNumber(s) otherwise.

### BindValue ( input, accessors ) {#sec-bindvalue}

```algorithm
BindValue(input, accessors)
1. Let Resync be a new abstract closure with parameter written that performs the following steps:
   a. Let current be ? accessors.[[Get]]().
   b. If current is not written (strict inequality), set the value property of input to current, or to the empty String if current is undefined or null, keeping the selection where possible.
2. Add a listener for `input` to input that performs the following steps:
   a. If in development mode and the type property of input is `checkbox`, throw a runtime error with code `bind_invalid_checkbox_value`.
   b. Let value be the value property of input; if input is number-like, set value to ToBoundNumber(value).
   c. Perform ? accessors.[[Set]](value).
   d. After the next tick ([[ref:sec-tick]]), perform Resync(value).
3. Register a reset handler that performs step 2 with the defaultValue property of input in place of its value property.
4. If the runtime is hydrating and the defaultValue property of input differs from its value property, or Untrack(accessors.[[Get]]) is undefined or null and the value property of input is not the empty String, then
   a. Let value be the value property of input; if input is number-like, set value to ToBoundNumber(value).
   b. Perform ? accessors.[[Set]](value).
5. Create a binding effect that performs the following steps:
   a. If in development mode and the type property of input is `checkbox`, throw a runtime error with code `bind_invalid_checkbox_value`.
   b. Let value be ? accessors.[[Get]]().
   c. If input is number-like and value is ToBoundNumber(the value property of input), return.
   d. If the type property of input is `date`, value is falsy and the value property of input is the empty String, return.
   e. If value is not the value property of input (strict inequality), set the value property of input to value, or to the empty String if value is undefined or null.
6. Return unused.
```

Setting the value property converts the value to a String (DOM), and the element then applies its [value sanitization algorithm](https://html.spec.whatwg.org/multipage/input.html#value-sanitization-algorithm) (HTML): for a text input it removes line breaks (`"a\nb"` becomes `"ab"`), and for a number input a String that is not a valid floating-point number becomes the empty String. The bound value itself is not changed. The value is written as a property: the binding does not set the `value` content attribute. The value property of some inputs reflects the attribute, though ([value modes](https://html.spec.whatwg.org/multipage/input.html#dom-input-value) "default" and "default/on" of HTML: `hidden`, `submit`, `image`, `reset`, `button`, `checkbox` and `radio`); on these, the write of the property sets the attribute.

- [[req:bind.value.initial]] When the binding is set up, the value property of the input MUST be set to the bound value (so that it holds that value converted to a String and sanitized, as described above), or to the empty String if the bound value is `undefined` or `null`; such a nullish value is not changed when the input is empty.
- [[req:bind.value.property]] `bind:value` MUST write the value property and MUST NOT set the `value` content attribute of the element on the client, except that the write of the property sets the attribute where the property reflects it (for example on an input of type `hidden`).
- [[req:bind.value.input-event]] After an `input` event on the element, the binding MUST assign the value property of the element (a String).
- [[req:bind.value.number]] For a number-like input, the binding MUST assign ToNumber of the value property, or null if the value property is the empty String.
- [[req:bind.value.number-same]] For a number-like input, the binding effect MUST NOT write the value property when ToBoundNumber of its current value is the bound value (so that `00` typed by the user is not replaced by `0`).
- [[req:bind.value.resync]] After an `input` event, once the next tick has passed, if the bound value (read again through \[\[Get\]\]) is not the value that the binding assigned, the value property MUST be set to the bound value. This shows values that a function binding or a setter transformed or rejected.
- [[req:bind.value.default-value]] If the bound value is `undefined` or `null` when the binding is set up and the input's value property is not the empty String (for example because of a `defaultValue` attribute), the binding MUST assign the value of the input, converted as for an `input` event.
- [[req:bind.value.form-reset]] On a form reset ([[ref:sec-bind-form-reset]]), the binding MUST assign the defaultValue property of the input, converted as for an `input` event.
- [[req:bind.value.textarea]] `bind:value` on a `textarea` MUST behave as on a text input. The children of the `textarea` give its initial value ([[ref:sec-textarea-value]]): a bound value that is neither `undefined` nor `null` replaces it when the binding is set up, and a nullish bound value takes it by [[ref:bind.value.default-value]].
- [[req:bind.value.checkbox]] In development mode, if the type property of an input with `bind:value` is `checkbox` when the binding effect runs or when an `input` event is handled, the runtime MUST throw a runtime error with code `bind_invalid_checkbox_value`.

> NOTE: The documentation of the reference implementation says that an empty or invalid number input yields `undefined`; the implementation yields `null`, which this specification requires.

- [[req:bind.value.date-partial]] If the type property of the input is `date`, the bound value is falsy and the value property of the input is the empty String, the binding effect MUST NOT write the value property (step 5.d). This keeps a partially typed date intact: while a date is incomplete, its value property is the empty String.

In addition, the binding effect of BindValue does not write the value property in the following case:

- [[req:bind.value.focused-deferred]] If the input is the focused element of its document when the binding effect runs, and the batch whose state the binding effect observes ([[ref:sec-async-batches]]) is one in which the `input` listener of this binding (or step 4) assigned the bound value, and no other code has written the bound value in this batch after that assignment, the binding effect MUST NOT write the value property. So when updates started by typing are deferred by asynchronous work, committing an earlier batch does not replace what the user typed since.
- [[req:bind.value.focused-programmatic]] A focused input MUST otherwise be written as usual: when its bound value is changed by other code (for example an event handler), in a batch that the binding did not start, or in one that merges into the batch of the binding after the `input` listener assigned the value, the binding effect writes the value property.

> NOTE: The reference implementation compares only the batch, so when an event handler clears the bound value while the batch started by typing is still pending, the focused input keeps the old text ([[ref:sec-annex-f-focused-merged]]).

> NOTE: A `$effect` that changes the bound value in response to the value the binding assigned (for example to clamp it) runs while the batch of the binding is committed; its write goes to a new batch ([[ref:sec-flushbatch]]), which the binding did not start, so the focused input is written.

## bind:checked and bind:indeterminate {#sec-bind-checked}

### BindChecked ( input, accessors ) {#sec-bindchecked}

```algorithm
BindChecked(input, accessors)
1. Add a listener for `change` to input that performs ? accessors.[[Set]](the checked property of input).
2. Register a reset handler that performs ? accessors.[[Set]](the defaultChecked property of input).
3. If the runtime is hydrating and the defaultChecked property of input differs from its checked property, or Untrack(accessors.[[Get]]) is undefined or null, perform ? accessors.[[Set]](the checked property of input).
4. Create a binding effect that sets the checked property of input to ToBoolean(? accessors.[[Get]]()).
5. Return unused.
```

- [[req:bind.checked.initial]] When the binding is set up and whenever the bound value changes, the checked property MUST be set to ToBoolean of the bound value.
- [[req:bind.checked.nullish]] If the bound value is `undefined` or `null` when the binding is set up, the binding MUST assign the checked property of the input (`false` unless `defaultChecked` is set).
- [[req:bind.checked.change-event]] After a `change` event, the binding MUST assign the checked property.
- [[req:bind.checked.form-reset]] On a form reset, the binding MUST assign the defaultChecked property.
- [[req:bind.indeterminate]] `bind:indeterminate` is BindProperty(input, `indeterminate`, « `change` », accessors, two-way) ([[ref:sec-bindproperty]]): the indeterminate property is set to the bound value, and read back after `change` events (when clicking clears it).

## bind:group {#sec-bind-group}

The **group value** of an `input` is the value of its `value` attribute, not converted to a String; it is `undefined` if the element has no `value` attribute. When the `value` attribute changes, the group value changes, and the binding effect below runs again.

### Binding groups {#sec-bind-group-identity}

Group bindings are partitioned into **binding groups** statically and dynamically:

1. Two `bind:group` directives of a component, evaluated in the same component instance, are in the same static group if their binding expressions have the same **key path** and their identifier references (excluding non-computed property names) resolve to the same bindings, in the same order. The key path of an expression is the sequence, in source order, of its identifier names, its literal values, and `this`, with computed member keys marked as computed. (So `bind:group={a[i]}` and `bind:group={a[j]}` are in different static groups even when `i` and `j` are equal.)
2. For a directive inside each blocks, let the **contributing each blocks** be the enclosing each blocks, from the innermost outwards, such that the binding expression, or the collection expression of an inner contributing each block, references a binding declared by the each block: its context, its index, or a const or declaration tag that is a direct child of its body. Within a static group, two members are in the same binding group if, for every contributing each block, they belong to the same item of that block. When an each block is rendered several times, because an enclosing each block that does not contribute has several items, items of its different renderings are the same if they have the same key or, without a key expression, the same index.

- [[req:bind.group.identity]] Members whose binding expressions are in different static groups MUST be in different binding groups, and members bound to the same expression outside each blocks MUST be in one binding group.
- [[req:bind.group.per-instance]] Binding groups belong to a component instance: group bindings set up in different instances MUST be in different binding groups, even when they come from the same directive of the same component and are bound to the same value (for example through a `$bindable` prop). A change of a checkbox in one instance assigns an array built from the members in that instance only.
- [[req:bind.group.each]] Group bindings whose binding expression references the context or index of an each block, or a const or declaration tag that is a direct child of its body, MUST form a separate binding group for each item of that each block.

> NOTE: The key path does not contain operators or template literals, so `bind:group={a[u + 1]}` and `bind:group={a[u - 1]}` are in one static group although they bind different places. This follows the reference implementation; whether it is intended is unclear.

> NOTE: The reference implementation deviates from these rules in four ways. It chooses the group of an item of a keyed each block by the index of the item when the binding is set up, so that items inserted or moved later can share a group (`90-formal-pkg-11-bindings-07/defect-keyed-items`; sveltejs/svelte#19300, open, proposes a correction). It decides by name whether an each block contributes, so that a declaration in a nested block that shadows the context splits a group (`defect-shadowed-item`), and an input in the else branch of an each block is taken for a member of an item, which throws a `ReferenceError` (`defect-each-else`). It joins the parts of the key path without escaping, so that two different String keys can give the same key path (`defect-key-path-strings`). These are defects; the tests are expected failures.

### BindGroup ( group, input, accessors ) {#sec-bindgroup}

```algorithm
BindGroup(group, input, accessors)
1. Let isCheckbox be true if the `type` attribute of input is `checkbox`, and false otherwise.
2. Append input to the members of group. At the next microtask, sort the members of group in document order.
3. Add a listener for `change` to input that performs the following steps:
   a. Let value be the group value of input.
   b. If isCheckbox is true, set value to a new Array of the group values of the members of group whose checked property is true, in member order, without duplicates (SameValueZero), and without the group value of input if its checked property is false.
   c. Perform ? accessors.[[Set]](value).
4. Register a reset handler that performs ? accessors.[[Set]](a new empty Array if isCheckbox is true, null otherwise).
5. Create a binding effect that performs the following steps:
   a. Let value be ? accessors.[[Get]]().
   b. If isCheckbox is true, then
      i. If value is falsy, set value to a new empty Array.
      ii. Set the checked property of input to ? Invoke(value, "includes", « the group value of input »).
   c. Else, set the checked property of input to true if value and the group value of input are the same, and false otherwise.
6. When the binding is destroyed, remove input from the members of group.
7. Return unused.
```

- [[req:bind.group.radio]] For a radio button (a group member whose type is not `checkbox`), the binding MUST set the checked property to true if its group value and the bound value are the same and to false otherwise, when the binding is set up and whenever the bound value changes, except for a member that hydration keeps as the user changed it until the bound value changes ([[ref:bind.hydrate.group]]); and a `change` event MUST assign its group value.
- [[req:bind.group.checkbox]] For a checkbox, the checked property MUST be true exactly when the bound array includes its group value (an `undefined` or `null` bound value counts as an empty array), and a `change` event MUST assign a new array of the group values of the checked members of the binding group; when the event unchecks the member, its group value is left out, even if another checked member has the same group value (step 3.b).
- [[req:bind.group.order]] The array assigned by a checkbox group MUST list the group values in the document order of the members. Members are put in document order at the microtask after a member is added; when members are moved in the document without a member being added (for example by a keyed each block), the order of the array is implementation-defined.
- [[req:bind.group.value-identity]] Group values MUST NOT be converted: an object given as the `value` attribute is assigned and compared by identity (same value).
- [[req:bind.group.no-duplicates]] The array assigned by a checkbox group MUST contain each group value once (SameValueZero), even when several checked members have the same group value.
- [[req:bind.group.member-removal]] When a group binding is destroyed (for example because its element is removed by an if block), its element MUST be removed from the members of the binding group: it no longer contributes to the arrays assigned by the other members.
- [[req:bind.group.form-reset]] On a form reset, a radio group binding MUST assign null and a checkbox group binding MUST assign a new empty array, whatever the default checkedness of the members.

## bind:files {#sec-bind-files}

### BindFiles ( input, accessors ) {#sec-bindfiles}

```algorithm
BindFiles(input, accessors)
1. Add a listener for `change` to input that performs ? accessors.[[Set]](the files property of input).
2. Register a reset handler that performs the following steps:
   a. If the host provides DataTransfer, set the files property of input to the files of a new DataTransfer.
   b. Perform ? accessors.[[Set]](the files property of input).
3. If the runtime is hydrating and the files property of input is not null, perform ? accessors.[[Set]](the files property of input).
4. Create a binding effect that sets the files property of input to ? accessors.[[Get]]().
5. Return unused.
```

- [[req:bind.files.form-reset]] On a form reset, the binding MUST give the input a new empty FileList if the host provides `DataTransfer`, and then assign the files property of the input.
- [[req:bind.files]] `bind:files` MUST assign the FileList of the input after each `change` event, and MUST set the files property of the input to the bound value when the binding is set up and whenever the bound value changes (the files setter ignores values that are not FileList objects, such as `undefined`).
