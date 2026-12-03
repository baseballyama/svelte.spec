---
id: sec-annex-e-11-bindings
title: Bindings
---

## Implementation-defined aspects of bindings {#sec-annex-e-11-bindings-list}

- Whether the getter and setter expressions of a function binding are evaluated once when the binding is set up or on every call ([[ref:sec-bindingaccessors]]).
- Which code is reported when a `bind:` directive violates several early errors of [[ref:sec-bind-directive]] and [[ref:sec-bind-targets]] at once, beyond the order fixed by ValidateBindTarget ([[ref:sec-validatebindtarget]]).
- The relative order of setting up the bindings of an element that also has `use:` directives and running its actions ([[ref:sec-bind-runtime-actions]]).
- How many ResizeObserver instances are used for dimension bindings and how they are shared between elements ([[ref:sec-bind-dimensions]]).
- The time, after hydration, at which the `value` and `checked` content attributes rendered by the server are removed from bound inputs, provided it is no later than a form reset ([[ref:bind.hydrate.remove-defaults]]).
- The order of the group values in the array assigned by a checkbox group after members of the binding group have been moved in the document without a member being added ([[ref:bind.group.order]]).
- The time at which a bound `select` reacts to changes of its options, provided it is no later than the end of the next task ([[ref:bind.select.options-change]]).
- Whether the text of expression tags in the content of an element with a content binding is updated when its `contenteditable` attribute has a static value other than `true` (for example `plaintext-only`, `false` or the empty String) ([[ref:bind.content.children-static]]).
- The selection kept in a text input when the binding rewrites its value after an `input` event ([[ref:bind.value.resync]]).
- Whether step 2.b of [[ref:sec-bindthis]], when it runs because content whose outros have finished is destroyed, reads the bound value through the teardown view of [[ref:transition.outro.teardown-view]] or reads its current value ([[ref:component.bind.this.dynamic]]). The reference reads it through the teardown view, so a `bind:this` on a dynamic component element whose old instance has outros becomes null when they finish, although the new instance is shown.
- How the runtime determines, for [[ref:bind.dev.non-reactive]], that a property read is not reactive, beyond the requirement that a read of a property of a plain object is not reactive and a read of a property of a state proxy is.
- The wording of the messages of `bind_invalid_name`, `bind_invalid_target`, `bind_invalid_value`, `bind_invalid_expression`, `bind_invalid_parens`, `bind_group_invalid_expression`, `bind_group_invalid_snippet_parameter`, `attribute_invalid_type`, `attribute_invalid_multiple`, `attribute_contenteditable_missing`, `attribute_contenteditable_dynamic`, `directive_missing_name`, `directive_invalid_value`, `bind_invalid_checkbox_value`, `select_multiple_invalid_value` and `binding_property_non_reactive`, including the suggestions of `bind_invalid_name`.
