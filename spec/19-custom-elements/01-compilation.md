---
id: sec-custom-element-compilation
title: Compiling a component as a custom element
---

## Static semantics {#sec-custom-element-compilation-static}

A component is a **custom element component** if isCustomElement of its effective options is true ([[ref:sec-resolvecomponentoptions]]): either the `customElement` compile option is (or returns) `true`, or its `svelte:options` element has a `customElement` attribute whose value is not `null` ([[ref:sec-svelte-options-custom-element]]). The **custom element configuration** of the component is its customElementOptions Record ([[ref:sec-readcustomelementoption]]) if present, and otherwise an empty Record. Its fields [[Tag]], [[Props]], [[Shadow]] and [[Extend]] are used below; other properties of the object literal are ignored.

- [[req:ce.compile.option-alone]] A component whose `svelte:options` element has a `customElement` attribute with a tag name MUST be a custom element component, and its tag MUST be defined ([[ref:ce.compile.define]]), even when the `customElement` compile option is `false`. The compiler emits the warning `options_missing_custom_element` in that case ([[ref:options.element.missing-custom-element]]).
- [[req:ce.compile.null]] `customElement={null}` MUST NOT make a component a custom element component: when the `customElement` compile option is `false`, the component is an ordinary component. Parentheses around the value, as in `{(null)}` or `{({ tag: 'a-b' })}`, are not part of the expression and have no effect.

The following lists are determined by static analysis of a custom element component:

- The **slot names**: the value of the `name` attribute of each `slot` element of the template, or `"default"` for a `slot` element without one ([[ref:sec-special-elements-legacy]]), without duplicates.
- The **export names**: the exported name of each instance-script export of the component other than a prop (a function or constant exported with `export`, [[ref:sec-component-instantiation]]).
- The **declared props**: the props of the component that are declared individually, in declaration order. In runes mode these are the properties of the `$props()` destructuring pattern other than the rest element; in legacy mode, the `export let` and `export var` declarations ([[ref:sec-annex-b-legacy]]). The name of a declared prop is the name under which it is passed (the property key of the pattern, for example `b-az` in `let { 'b-az': baz } = $props()`), and never starts with `$$`.
- The **props definition** ([[ref:sec-props-definition]]).

### PropDefinition Records {#sec-props-definition}

A PropDefinition Record has the fields [[Name]] (a String), [[Attribute]] (a String or empty), [[Reflect]] (a Boolean) and [[Type]] (one of `"String"`, `"Number"`, `"Boolean"`, `"Array"`, `"Object"`, or empty).

```algorithm
PropsDefinition(component, configuration)
1. Let definition be a new empty list.
2. If configuration.[[Props]] is present, for each distinct key of the properties of configuration.[[Props]], in the order of first occurrence, with p the last property that has this key, do
   a. Let name be the key of p.
   b. Let d be the PropDefinition Record { [[Name]]: name, [[Attribute]]: the value of the `attribute` property of p's value if any and if it is not the empty String, else empty, [[Reflect]]: true if the value of its `reflect` property is true, else false, [[Type]]: the value of its `type` property if any, else empty }.
   c. If d.[[Type]] is empty and the top-level scope of the instance script (including the bindings of the module script that it sees, that is, those that no declaration of the instance script and no top-level snippet block shadows, [[ref:scope.top-level-snippet-shadows-module]]) has a binding named name whose initial value is a Boolean literal (`true` or `false`), set d.[[Type]] to "Boolean". The initial value of a declared prop is its fallback value; that of any other variable is its initializer (so `let x = false` counts even when `x` is not a prop, and `let x = $state(false)` does not). If a `var` is declared more than once, the last declaration counts, with or without an initializer; a `var` declared in a nested block or in the head of a `for` statement is a variable of the top-level scope and counts like a top-level declaration.
   d. Append d to definition.
3. For each declared prop name of component, in declaration order, do
   a. If definition contains no Record whose [[Name]] is name, append the PropDefinition Record { [[Name]]: name, [[Attribute]]: empty, [[Reflect]]: false, [[Type]]: empty } to definition.
4. Return definition.
```

> NOTE: A prop that is not declared individually (for example one that the component reads from a rest element or from `let props = $props()`) is part of the props definition only if it is listed in the `props` property of the configuration. This is why the compiler warns with `custom_element_props_identifier` when such a component has no `props` configuration ([[ref:props.warn.custom-element]]).

- [[req:ce.compile.boolean-inference]] A name listed in the `props` configuration without a `type` MUST be treated as having the type `"Boolean"` when a binding with that name in the top-level scope of the instance script has a Boolean literal as initial value: a declared prop (in runes mode or legacy mode) whose fallback value is a Boolean literal, or any other variable of the instance or module script initialized with a Boolean literal, whether or not it is a prop. The attribute values of that name are then converted to Booleans, also when they reach the component only through a rest element.
- [[req:ce.compile.no-inference-unlisted]] A declared prop that is not listed in the `props` configuration MUST have no type (its attribute values are passed as Strings), whatever its fallback value.

> NOTE: The reference implementation (svelte 5.59.2) does not follow PropsDefinition in three cases, which are defects. A `var` declared in a nested block has no initial value in its scope analysis (`Scope.declare` drops it, [[ref:sec-annex-f-block-var-initializer]]), so its name gets no type. A module variable that is shadowed by a top-level snippet block that is not hoisted still gives its name the type `"Boolean"` ([[ref:sec-annex-f-snippet-fold]]). A declared prop with the name of a property of `Object.prototype`, such as `toString`, is missing from the definition when it is not listed ([[ref:sec-annex-f-ce-constructor-name]]).

## Static semantics: warnings {#sec-custom-element-compilation-warnings}

- [[req:ce.compile.slot-no-deprecation]] In runes mode, a `slot` element in a custom element component MUST NOT cause the warning `slot_element_deprecated`, which it causes in other runes-mode components ([[ref:sec-special-elements-legacy]]): in a custom element component, `slot` elements are the way to render the element's light DOM children ([[ref:sec-custom-element-slots]]).

## Static semantics: early errors {#sec-custom-element-compilation-early-errors}

- [[req:ce.compile.slot-and-render-tag]] A custom element component MAY contain both `slot` elements and render tags: the compile error `slot_snippet_conflict`, which forbids that combination in other components ([[ref:sec-special-elements-legacy]]), MUST NOT be raised for a custom element component because of its `slot` elements. (It is still raised if the component also uses `$$slots`.)

## Runtime semantics: client {#sec-custom-element-compilation-client}

The client module of a custom element component, when evaluated, performs DefineComponentElement(component). The component is otherwise an ordinary component, with the differences listed in this sub-clause.

### DefineComponentElement ( component ) {#sec-definecomponentelement}

```algorithm
DefineComponentElement(component)
1. Let configuration be the custom element configuration of component.
2. If the `hmr` compile option is true, configuration.[[Tag]] is a non-empty String and customElements.get(configuration.[[Tag]]) is not undefined, return unused (no class is created and component.element is not set).
3. Let shadowInit be the Record { mode: "open" }.
4. If configuration.[[Shadow]] is "none", set shadowInit to empty.
5. Else if configuration.[[Shadow]] is an object literal, set shadowInit to the result of evaluating that object literal.
6. Let extend be empty. If configuration.[[Extend]] is present, set extend to the result of evaluating it.
7. Let C be ? CreateCustomElementClass(component, PropsDefinition(component, configuration), the slot names of component, the export names of component, shadowInit, extend) ([[ref:sec-createcustomelementclass]]).
8. If configuration.[[Tag]] is a non-empty String, perform ? customElements.define(configuration.[[Tag]], C).
9. Return unused.
```

- [[req:ce.compile.config-scope]] The expressions of `shadow` and `extend` MUST be evaluated at the end of the evaluation of the client module, in a scope that contains the top-level bindings of the module script, the bindings introduced by the import declarations of the instance script (import declarations are module-level in both scripts), and the snippets that are bindings of the module scope ([[ref:snippet.export.module-visible]]), but no other binding of the instance script or of the template. A reference to a state variable or derived of the module script reads or writes its value, as in the module script.

> NOTE: The reference implementation (svelte 5.59.2) emits the two expressions without transforming references to reactive variables (`transform-client.js` passes `ce.shadow` and `ce.extend` of the syntax tree unchanged), so they get the internal signal object instead of its value: with `let mixin = $state.raw((C) => C)`, reassigned somewhere, `extend: mixin` throws `extend is not a function` when the module is evaluated, `shadow: { mode }` passes an object as `mode` to `attachShadow`, and an assignment `count += 1` in a method of the class returned by `extend` replaces the signal and updates nothing. This is a defect: the same expressions work with a plain variable, and a reference to the variable anywhere else in the component gives its value. It dates from the first version of Svelte 5 (commit fe8a9ce31) for `extend` and from sveltejs/svelte#17088 (commit 0cbf718ae) for `shadow`.

When the component has `lang="ts"`, TypeScript syntax in the `extend` expression is removed like that of the scripts; only erasable syntax is supported there.

- [[req:ce.compile.element]] The value exported by the client module of a custom element component MUST have a property `element` whose value is the class C of DefineComponentElement (or the class returned by `extend`, [[ref:ce.class.extend]]). C is a constructor whose prototype inherits from `HTMLElement.prototype`.
- [[req:ce.compile.no-element]] The component of a component that is not a custom element component MUST NOT have an `element` property (its value is undefined).
- [[req:ce.compile.define]] If the configuration has a non-empty tag, evaluating the client module MUST define that tag in the global `customElements` registry with C, so that `customElements.get(tag)` is the `element` property of the component.
- [[req:ce.compile.define-twice]] If the tag is already defined in the global `customElements` registry when the client module is evaluated (for example by another component with the same tag), evaluating the module MUST throw the exception of `customElements.define` (a `NotSupportedError` DOMException), unless the `hmr` option is true.
- [[req:ce.compile.define-hmr]] If the `hmr` compile option is true and the tag is already defined when the client module is evaluated, evaluating the module MUST NOT throw and MUST NOT change the registry; the component then has no `element` property.
- [[req:ce.compile.no-define]] If the configuration has no tag, evaluating the client module MUST NOT define any custom element. The class can then be registered by user code with `customElements.define(name, Component.element)`, under any name.

The behavior when the tag is the empty String (which [[ref:sec-validatecustomelementtagname]] accepts) is implementation-defined (Annex E).

### Accessors {#sec-custom-element-accessors}

- [[req:ce.compile.accessors]] The object returned by `mount` or `hydrate` for a custom element component (and the instance created by a host, [[ref:sec-custom-element-lifecycle]]) MUST have, for each declared prop, an enumerable accessor property with the prop's name. Its getter returns the current value of the prop. In runes mode this holds although components that are not custom element components have no such accessors. The object MAY have other own properties (for example, in development mode, the reference implementation adds `$set`, `$on` and `$destroy`).
- [[req:ce.compile.accessor-sync]] Setting such an accessor property MUST update the prop and then perform Flush() ([[ref:sec-flush]]): when the assignment returns, the DOM and the effects that depend on the prop have been updated.
> NOTE: Because the accessor flushes, a parent whose template effect sets a declared prop of a hosted instance flushes inside its own flush. In the reference implementation (5.59.2, and main at commit 0dfc773fb), a later part of the same parent update, such as an each block that writes its item source, then creates a batch that the end of the outer traversal drops, so after `flushSync()` the each block still shows the old value until a later microtask flush (test `19-custom-elements/parent-flush-each-after-host-accessor`). This is the defect [[ref:sec-annex-f-inv-dropped-batch]]; the nested flush comes from the generated accessor, not from user code. sveltejs/svelte#18040 (commit d86cb5cc3) made the microtask path work and says that the underlying cause is still to be fixed.

- [[req:ce.compile.accessor-fallback]] In runes mode, setting such an accessor property to undefined MUST assign to the prop the fallback value that reading it would yield if the parent had passed undefined ([[ref:sec-fallbackvalue]]). This is an assignment ([[ref:sec-writepropreference]]): while the props object has a value for the prop, a later change of a signal read by the fallback expression does not change the prop. (The reference implementation fails this requirement for fallback expressions that read signals or create objects; see the NOTE below.)
- [[req:ce.compile.accessor-legacy-undefined]] In legacy mode, setting such an accessor property to undefined MUST set the prop to undefined: the initializer of an `export let` declaration is not used again ([[ref:sec-annex-b-legacy]]).

> NOTE: The reference implementation (svelte 5.59.2) copies the fallback expression of the source into the generated setter, without the transformation of reads that it applies to the declaration, and evaluates it at each assignment. A fallback expression that reads a state variable, a derived, another prop or a store therefore yields an internal object or a value computed from one, and an expression such as `[]` yields a new object each time ([[ref:sec-annex-f-ce-accessor-fallback]]).

### Styles {#sec-custom-element-styles}

- [[req:ce.compile.css-injected]] The styles of a custom element component MUST be injected by the compiled component, as with `css: "injected"` ([[ref:options.css.injected]]), whatever the value of the `css` option. Whether the compiler also returns them as separate CSS is implementation-defined ([[ref:sec-annex-e-styling]]); this requirement concerns only the style sheet that the compiled component adds itself. When an instance of the component is created, its style sheet is added to the root node of the instance's anchor: to the shadow root if the anchor is in a shadow tree, otherwise to the `head` of the document. A style sheet is added at most once per root node.

- [[req:ce.compile.css-before-effects]] The style sheet MUST be added when the first effects of the instance run (AppendStyles, [[ref:sec-css-output-injected-client]]), before the `$effect` and `onMount` callbacks of the instance first run: those callbacks find the `style` element in the root node (for example in `$host().shadowRoot`), and its rules apply to the nodes of the instance. It is not necessarily present synchronously after the instance is created; it is present after the next flush.

> NOTE: The reference implementation briefly added the style sheet only after the first user effects had run (5.36.0 to 5.36.13, sveltejs/svelte#16472). This was treated as a regression and fixed by sveltejs/svelte#16509 (commit 99452053af5d3280caa9773ac45f9c7cc6b9ad5d), which added the test `host-rune-access-injected-css`.

Because styles are added to a shadow root, styles of the document (including `:global(...)` rules of other components) do not apply inside the shadow root of a host, and the styles of the component do not apply outside it. Shadow tree encapsulation is defined by [DOM](https://dom.spec.whatwg.org/#shadow-trees) and [CSS Scoping](https://www.w3.org/TR/css-scoping-1/).
