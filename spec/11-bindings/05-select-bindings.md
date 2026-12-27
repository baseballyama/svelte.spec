---
id: sec-bind-select
title: Binding the value of a select
---

The **option value** of an `option` element is the value remembered for it by [[ref:html.option.value]] or [[ref:html.option.implicit-value]] (the value of its `value` attribute, or of its single expression tag, not converted to a String) if there is one, and its value property otherwise. The multiple-ness of a bound `select` is static ([[ref:bind.target.select-multiple]]).

### SelectOptions ( select, value, mounting ) {#sec-selectoptions}

```algorithm
SelectOptions(select, value, mounting)
1. If select has the multiple attribute, then
   a. If value is undefined or null, return unused.
   b. If value is not an Array, then
      i. Emit a runtime warning with code `select_multiple_invalid_value`.
      ii. Return unused.
   c. For each option o of select's options, set the selected property of o to ? Invoke(value, "includes", « the option value of o »).
   d. Return unused.
2. For each option o of select's options, in tree order, do
   a. If the option value of o and value are the same ([[ref:sec-bind-form-controls]]), set the selected property of o to true and return unused.
3. If mounting is false or value is not undefined, set the selectedIndex property of select to -1.
4. Return unused.
```

### BindSelectValue ( select, accessors ) {#sec-bindselectvalue}

```algorithm
BindSelectValue(select, accessors)
1. Let mounting be true.
2. Let ReadSelection be a new abstract closure with parameter query that performs the following steps:
   a. If select has the multiple attribute, return a new Array of the option values of the options of select that match query, in tree order.
   b. Let option be the first option of select that matches query; if there is none, let option be the first option of select that does not match `[disabled]`.
   c. If option is null, return null.
   d. Return the option value of option.
3. Add a listener for `change` to select that performs the following steps:
   a. Let value be ReadSelection(`:checked`).
   b. Perform ? accessors.[[Set]](value).
   c. Remember value as the current value of select.
4. Register a reset handler that performs step 3 with the query `[selected]` ([[ref:sec-bind-form-reset]]).
5. Create an effect (kind `user`, so that it runs after the options inside the select have been updated) that performs the following steps:
   a. Let value be ? accessors.[[Get]]().
   b. Perform SelectOptions(select, value, mounting).
   c. If mounting is true and value is undefined, then
      i. If select has the multiple attribute, then
         1. If at least one option of select matches `:checked`, set value to ReadSelection(`:checked`) and perform ? accessors.[[Set]](value).
      ii. Else,
         1. Let option be the first option of select that matches `:checked`.
         2. If option is not null, set value to the option value of option and perform ? accessors.[[Set]](value).
   d. Remember value as the current value of select.
   e. Set mounting to false.
6. Return unused.
```

When the options of the `select` change (options are inserted or removed, at any depth, or the `value` attribute of an option changes), the runtime performs SelectOptions(select, the current value of select, false) after the mutation has been observed (no later than the end of the next task); it does not assign the bound value. When only the text of an option without a `value` attribute changes, so that its option value changes ([[ref:bind.select.option-text-value]]), whether the runtime does the same is implementation-defined ([[ref:sec-annex-e-11-bindings]]).

- [[req:bind.select.single]] For a single `select`, the binding MUST select the first option whose option value is the same as the bound value, when the binding is set up and whenever the bound value changes.
- [[req:bind.select.no-match]] If no option of a single `select` matches and the bound value is not `undefined`, or the binding has already been set up, no option is selected (selectedIndex is -1).
- [[req:bind.select.initial-undefined]] If the bound value of a single `select` is `undefined` when the binding is set up, the selection is left as it is, and the binding MUST assign the option value of the selected option, if any. This is the option that the host has selected by then ([selectedness setting algorithm](https://html.spec.whatwg.org/multipage/form-elements.html#selectedness-setting-algorithm)): an option with the `selected` attribute or, if all options are static, the first option that is not disabled. When blocks or components insert options, the option that the host selects depends on the order in which the options were inserted, which is implementation-defined ([[ref:sec-annex-e-11-bindings]]).
- [[req:bind.select.option-text-value]] An option without a `value` attribute and without a single expression tag has its value property, that is its text, as option value.
- [[req:bind.select.value-identity]] Option values MUST NOT be converted to Strings for matching and assignment: an object given as an option value is assigned to the binding itself.
- [[req:bind.select.change-event]] After a `change` event, a single `select` binding MUST assign the option value of the selected option, or, if no option is selected, of the first option that is not disabled, or null if there is none.
- [[req:bind.select.multiple]] For a `select` with the `multiple` attribute, the binding MUST select exactly the options whose option value the bound array includes, and after a `change` event MUST assign a new array of the option values of the selected options in tree order.
- [[req:bind.select.multiple-nullish]] If the bound value of a multiple `select` is `undefined` or `null`, its selection MUST be left unchanged.
- [[req:bind.select.multiple-invalid]] If the bound value of a multiple `select` is neither nullish nor an Array, the runtime MUST emit the runtime warning `select_multiple_invalid_value`, in development and in production mode, and leave the selection unchanged.
- [[req:bind.select.multiple-initial-undefined]] If the bound value of a multiple `select` is `undefined` when the binding is set up and at least one option is selected, the binding MUST assign a new array of the option values of the initially selected options. If no option is selected, the binding MUST NOT assign the bound value.
- [[req:bind.select.options-change]] When an option of a bound `select` is inserted or removed, at any depth, or the `value` attribute of an option changes, the runtime MUST select the options that match the current value again, without assigning the bound value.
- [[req:bind.select.default-value]] A `defaultValue` attribute of a bound `select` marks the options whose option value is the same as it (included in it, for `multiple`) with the `selected` attribute; a bound value that is not `undefined` takes precedence over it when the binding is set up, and an `undefined` bound value takes the value of the option it selects ([[ref:bind.select.initial-undefined]]).
- [[req:bind.select.form-reset]] On a form reset, the binding MUST assign the value read as for a `change` event, using the options that have the `selected` attribute instead of the selected options.

> NOTE: For [[ref:bind.select.multiple-initial-undefined]], the reference implementation performs step 5.c.ii above for multiple selects as well and assigns the option value of the first selected option instead of an array; it then emits `select_multiple_invalid_value` for the value it assigned itself. This is a defect: the documentation says that the bound variable of a `select multiple` "is an array with an entry corresponding to the `value` property of each selected `<option>`", that `selected` attributes of several options determine the initial selection "in the case of `<select multiple>`", and that the bound value takes precedence over it "if it's not `undefined`" (sveltejs/svelte#14289). The step dates from commit fe8a9ce31, when an `undefined` value of a multiple `select` threw; sveltejs/svelte#14816 (commit de8094910) made `null` and `undefined` valid ("to keep the selection as is") without adapting it. The corresponding test is an expected failure.

- [[req:bind.select.focused-deferred]] If the `select` is the focused element of its document when the effect of step 5 runs, and the batch whose state the effect observes ([[ref:sec-async-batches]]) is one in which the `change` listener of this binding assigned the bound value, and no other code has written the bound value in this batch after that assignment, the effect MUST NOT change the selection (steps 5.b to 5.e are skipped). So when updates started by the user are deferred by asynchronous work, committing an earlier batch does not change the selection back. When the bound value is changed by other code, also in a write that merges into the batch of the binding after the `change` listener assigned the value, the selection is updated as usual.

> NOTE: The reference implementation compares only the batch, as for inputs ([[ref:bind.value.focused-programmatic]]), so a focused `select` keeps showing the option that the user chose when a `change` handler assigns another value ([[ref:sec-annex-f-focused-select-merged]]).
