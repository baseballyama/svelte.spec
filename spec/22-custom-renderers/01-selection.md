---
id: sec-custom-renderer-selection
title: Selecting the renderer of a component
---

The renderer of a component is decided at compile time, from the `experimental.customRenderer` compile option and the `customRenderer` attribute of `<svelte:options>`.

## The experimental.customRenderer compile option {#sec-custom-renderer-option}

The value of `experimental.customRenderer` is one of:

| Value | Meaning |
|---|---|
| absent (or `undefined`) | the feature is disabled |
| `true` | the feature is enabled; the default renderer module is null (the DOM) |
| a String that is not a relative path | the feature is enabled; the default renderer module is that String |
| a function | the feature is enabled; the function is called with a record `{ filename }` and returns the renderer module of that component: a String, or null for the DOM |

Values other than these, and Strings that are relative paths, are rejected with code `options_invalid_value` ([[ref:options.compile.custom-renderer-value]]). A relative path is rejected because the default renderer module is imported by every component and would be resolved relative to each of them; a function, which knows the filename of the component it is called for, may return a relative path.

- [[req:renderer.select.true]] When the option is `true`, a component whose `<svelte:options>` has no `customRenderer` attribute MUST be a DOM component: it renders to the DOM exactly as without the option (constructs that are errors in custom renderer components, such as `{@html ...}`, remain accepted).
- [[req:renderer.select.string]] When the option is a String, a component whose `<svelte:options>` has no `customRenderer` attribute MUST have that String as its renderer module.
- [[req:renderer.select.function]] When the option is a function, the compiler MUST call it with an object whose `filename` property is the `filename` compile option, for each component whose `<svelte:options>` has no `customRenderer` attribute; the String it returns is the renderer module of the component, and null makes it a DOM component.
- [[req:renderer.select.function-invalid]] When the function returns a value that is neither a String nor null (including undefined), compilation MUST fail with code `options_invalid_value`.

> NOTE: A function may not return undefined to disable the feature for one component: a component compiled without the feature does not take part in renderer selection at runtime ([[ref:sec-custom-renderer-mixing-disabled]]), so it would render with whatever renderer is current where it is used.

## The customRenderer attribute of svelte:options {#sec-custom-renderer-attribute}

The attribute is valid only when the option is set ([[ref:options.element.custom-renderer-disabled]]); its value is a single text or a single expression tag whose expression is a string literal or `null` ([[ref:options.element.custom-renderer-value]]).

- [[req:renderer.select.attribute]] A `customRenderer` attribute whose value is a String MUST make that String the renderer module of the component, whatever the value of the compile option is (`true`, a String or a function).
- [[req:renderer.select.attribute-null]] A `customRenderer` attribute whose value is null MUST make the component a DOM component, whatever the compile option is.

### ComponentRendererModule ( component, options ) {#sec-componentrenderermodule}

```algorithm
ComponentRendererModule(component, options)
1. Let option be options.experimental.customRenderer.
2. If option is undefined, return unset.
3. If the <svelte:options> element of component has a customRenderer attribute a, return the String or null value of a.
4. If option is true, return null.
5. If option is a String, return option.
6. Let result be ? Call(option, undefined, « { filename: options.filename } »).
7. If result is neither a String nor null, throw a compile error with code options_invalid_value.
8. Return result.
```

Step 3 is reached only when option is set: otherwise a `customRenderer` attribute is a compile error.

> NOTE: The reference implementation decides whether the `customRenderer` attribute is allowed by testing the truthiness of the option, so with the empty String as the option every `customRenderer` attribute (including `customRenderer={null}`) is rejected with `svelte_options_customrenderer_disabled`, although the empty String is otherwise accepted as a renderer module. [[ref:options.element.custom-renderer-disabled]] requires this rejection; the other effects of the empty String as the option are implementation-defined (Annex E).

## The renderer module {#sec-custom-renderer-module}

- [[req:renderer.select.resolution]] The client code of a custom renderer component MUST import its renderer module as an ECMAScript import declaration in the component would: a relative specifier is resolved relative to the component, and a bare specifier (a package name, an alias, a subpath import) like any other import of the component.
- [[req:renderer.select.default-export]] The renderer of the component MUST be the default export of its renderer module.

The renderer module is evaluated before the component module (it is one of its imports), whether or not the component is ever rendered.

> NOTE: If the String returned by ComponentRendererModule is the empty String, the reference implementation treats the component as a DOM component for rendering, but as a custom renderer component for the CSS rules of [[ref:sec-custom-renderer-css]]. This is implementation-defined (Annex E).

## Components compiled without the feature {#sec-custom-renderer-mixing-disabled}

A component compiled while the feature is disabled has no renderer: its instantiation does not change the current renderer. When such a component is rendered while the current renderer is null, it renders to the DOM. When it is rendered while a custom renderer is current (that is, when it is used inside a custom renderer component), the behavior is implementation-defined (Annex E). Programs that use custom renderers compile every component with the feature enabled.
