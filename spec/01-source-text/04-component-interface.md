---
id: sec-component-interface
title: The component module
---

Compiling a component for a target produces a JavaScript module, the **component module**. This clause specifies its exports. The text of the generated module, the private runtime modules it imports, and its non-exported structure are implementation-defined.

## Exports of the component module {#sec-component-module-exports}

- [[req:source.interface.default-export]] The default export of the component module MUST be the **component**: a value that, given to `mount` or `hydrate` of `svelte` (client target) or to `render` of `svelte/server` (server target), creates a component instance ([[ref:sec-components]], [[ref:sec-ssr]]). The component is the same value for every import of the module.
- [[req:source.interface.named-exports]] The named exports of the component module MUST be exactly the exports declared by the module script ([[ref:sec-component-structure]]): every `export` declaration of the module script, including re-exports with a `from` clause, contributes the exports it contributes in an ECMAScript module, with the same names and the same live-binding semantics (ECMA-262 [16.2.1.7](https://tc39.es/ecma262/#sec-source-text-module-records)). A component without a module script has no named exports.
- [[req:source.interface.module-exports-not-instance]] The exports of the module script MUST NOT be properties of the instance exports object of a component instance.

The component itself is a function in the reference implementation; what kind of value it is, and what happens if it is called directly or used in another way than described in this document, are implementation-defined (Annex E).

> NOTE: In legacy mode with `compatibility.componentApi: 4`, the component may also be used as a class with `new` (Annex B).

## Instance exports {#sec-component-instance-exports}

When a component in runes mode is instantiated by `mount` or `hydrate`, the value returned is the **instance exports object** of the instance. The same object is the value bound by `bind:this` on a component element ([[ref:sec-component-bindings]]). For each pair (*n*, *b*) of InstanceExports(*component*) ([[ref:sec-instanceexports]]), the object has a property named *n*:

- [[req:source.interface.instance-export-value]] Reading the property *n* MUST return the current value of the binding *b* at the time of the read. This includes a function declaration that the script reassigns and an import whose value the exporting module changes. If *b* is a state or derived binding, the read is a read of that signal ([[ref:sec-reactivity]]): reading it in a reactive context creates a dependency.
- [[req:source.interface.instance-export-functions]] Exported function declarations and `const` bindings MUST be available as properties with their values; calling an exported function calls the function declared in that instance.
- [[req:source.interface.instance-export-assign-state]] Assigning a value *v* to the property *n*, where *b* is a binding created by `$state` that was exported with an export specifier, MUST set the state of *b* to *v* as the assignment `b = v` in the instance script would if *b* were declared with `let`, also when *b* is a `const` binding: the state is set (to a deeply reactive proxy of *v* where `$state` would create one, [[ref:sec-state]]) and the instance updates.
- [[req:source.interface.instance-export-module-binding]] An export specifier in the instance script MAY name a binding of the module script; the property then reads the current value of that module-level binding.

> NOTE: Outside development mode, the reference implementation creates a data property for every exported binding that needs no signal and is not declared with `let` or `var`. For an import or a reassigned function declaration, the property then keeps the value that the binding had when the instance was created ([[ref:source.interface.instance-export-value]]). This is a defect ([[ref:sec-annex-f-exported-import]]): with the option `dev` the same program reads the current value.

Whether the properties are data properties or accessor properties, their attributes, the result of assigning to a property whose binding is not a `$state` binding exported with a specifier (for example a `const`, a function or a derived), and the prototype of the object are implementation-defined (Annex E). For legacy mode (props declared with `export let`, the `accessors` option), see Annex B.

Server rendering does not expose instance exports.
