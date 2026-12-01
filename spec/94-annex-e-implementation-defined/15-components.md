---
id: sec-annex-e-15-components
title: Components
---

## Implementation-defined aspects of components {#sec-annex-e-15-components-list}

- The calling convention of a component (the arguments it receives, its return value, and whether it is a function), beyond the wrapper requirement of [[ref:component.function.wrapper]]. The reference implementation calls the component with an anchor node and the props object on the client, and with a renderer and the props object on the server ([[ref:sec-component-function]]).
- The behavior when the component of a static component element, or a value of a dynamic component element other than undefined and null, is not a component (the reference implementation calls the value as a function and propagates the resulting exception) ([[ref:sec-component-element-instantiation]]).
- The order in which the expressions of a parent's own template are evaluated relative to the instantiation of its child components. The reference implementation instantiates the children first and creates the effects that evaluate the parent's template expressions afterwards ([[ref:component.instance.order]]).
- Whether the expression of an attribute or spread attribute of a component element that does not depend on reactive state is evaluated when the props object is created or when the prop is read; whether an expression that depends on reactive state is evaluated when the child never reads the prop; and how many times such an expression is evaluated for several reads between two changes (the reference implementation evaluates non-reactive values once, eagerly, and memoizes non-trivial reactive expressions in a derived) ([[ref:sec-attributepropdefinition]]).
- Whether a component element whose content consists only of comments passes a `children` prop when comments are preserved (the `preserveComments` compile option) ([[ref:component.props.children-absent]]).
- The implementation-reserved properties of the props object passed to a child (keys starting with `$$`) ([[ref:sec-component-props-layers]]).
- Whether a component instance has a component context of its own when it calls no context or lifecycle function ([[ref:sec-currentcomponentcontext]]).
- Whether context set by an ancestor after a descendant has first called a context function is visible to that descendant (the reference implementation copies the ancestors' entries into the descendant's context map at its first call) ([[ref:sec-getcontextmap]]).
- Whether `setContext` may be called after the synchronous initialization of a component that is not compiled in experimental async mode (the reference implementation allows it; the value is visible to later `getContext` calls that use the same context map) ([[ref:context.set.after-init]]).
- Whether `getAllContexts` returns a new Map or the context map of the instance itself (the reference implementation returns the context map itself, so later `setContext` calls of the same instance are visible through it) ([[ref:sec-getallcontexts]]).
- The key used by `createContext` (the reference implementation uses a new empty object) ([[ref:sec-createcontext]]).
- The effect of calling `onMount` or `onDestroy` from a derived or an effect of a component after its initialization (the reference implementation creates a nested effect) ([[ref:sec-lifecycle-requirements]]).
- During server rendering: the behavior of `onDestroy` called outside the rendering of a component (the reference implementation throws a TypeError), whether `onDestroy` callbacks run when the rendering throws (the reference implementation runs them and keeps the rendering error), and the fact that `onMount`, `beforeUpdate` and `afterUpdate` do nothing even outside a component ([[ref:sec-lifecycle-requirements]]).
- The auxiliary nodes that `mount` inserts into the target (the reference implementation appends an empty text node as the anchor when no `anchor` is given, and removes it on `unmount`) ([[ref:sec-mount]]).
- The wording of the messages of `component_invalid_directive`, `event_handler_invalid_component_modifier`, `snippet_conflict`, `snippet_shadowing_prop`, `lifecycle_outside_component`, `lifecycle_legacy_only`, `lifecycle_function_unavailable`, `missing_context`, `set_context_after_init` and `lifecycle_double_unmount`.
- Which code is reported when a source text violates several of the early errors of this chapter at once.
