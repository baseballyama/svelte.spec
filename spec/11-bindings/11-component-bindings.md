---
id: sec-bind-component-props
title: Binding component props
---

## Component bindings {#sec-component-bindings}

A `bind:` directive other than `bind:this` on a component element, `svelte:component` or `svelte:self` binds a prop of the child component. The binding name is the prop name; any name is accepted ([[ref:bind.target.component]]). `bind:this` on a component is specified by [[ref:sec-bind-this]].

When the component is instantiated, let *accessors* be BindingAccessors(directive) ([[ref:sec-bindingaccessors]]). The props object passed to the child ([[ref:sec-props-rune]]) has, for the binding name *n*, an accessor property whose getter returns ? *accessors*.\[\[Get\]\]() and whose setter performs ? *accessors*.\[\[Set\]\](*v*) for the assigned value *v*. Such a prop is **bound** ([[ref:sec-bindable-rune]]).

- [[req:bind.component.get]] Every read of a bound prop by the child MUST evaluate the binding expression (or call the getter) in the parent at the time of the read, so that the child observes the current value and depends on the signals that the expression reads. The exception is a prop that the child assigns and does not declare with `$bindable`: it is read through the derived \[\[Local\]\] of [[ref:sec-initializeprop]], which evaluates the expression (or calls the getter) again only after a signal that it read has changed.
- [[req:bind.component.set]] An assignment of a bound prop by the child (to a prop declared with `$bindable`, [[ref:bindable.bound.write]]) MUST call \[\[Set\]\], that is, assign the binding expression in the parent; the parent and every other reader of that expression observe the new value.
- [[req:bind.component.function]] For a function binding on a component, reads of the prop MUST call the getter, as specified by [[ref:bind.component.get]], and assignments of the bound prop ([[ref:bind.component.set]]) MUST call the setter with the assigned value; the parent's state changes only as the setter changes it.
- [[req:bind.component.dynamic]] On `svelte:component`, on `svelte:self` and on a component element whose component is dynamic ([[ref:sec-components]]), the bindings MUST apply to the instance that is current: when the component changes, the new instance receives the bound props (reading and assigning the same binding expressions), and `bind:this` assigns the new instance ([[ref:bind.this.component]]).
- [[req:bind.component.precedence]] A bound prop MUST take precedence over a prop of the same name given by a spread attribute of the same component element, whatever the order of the spread attribute and the directive. (An attribute of the same name is an early error, [[ref:bind.early.duplicate]].) This also holds for a prop bound with two functions; the reference implementation lets a spread attribute that follows such a directive win, which is a defect ([[ref:sec-annex-f-function-binding-spread]]).

Binding a prop that the child does not declare with `$bindable` is allowed; the child's assignments to it are then local ([[ref:bindable.not-bindable]]). Binding a prop whose bound value is `undefined` to a bindable prop with a fallback is a runtime error ([[ref:bindable.bind-undefined]]). Server rendering of bound props, including the propagation of values assigned by the child back to the parent, is specified by [[ref:sec-bindable-rune-server]].
