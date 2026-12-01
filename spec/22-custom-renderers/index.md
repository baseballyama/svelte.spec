---
id: sec-custom-renderers
title: Custom renderers
---

By default the client runtime creates, arranges and updates DOM nodes. A **custom renderer** is an object, supplied by the program, that performs these operations on nodes of some other kind (scene objects, native views, terminal cells, plain JavaScript objects). A component that uses a custom renderer is written like any other component; the names and attributes of its elements have no meaning to the implementation, which passes them to the renderer.

```svelte
<svelte:options customRenderer="./renderer.js" />

<script>
	let { speed } = $props();
	let rotation = $state(0);
</script>

<mesh rotation={[0, rotation, 0]} onclick={() => (rotation += speed)}>
	<boxGeometry args={[1, 1, 1]} />
</mesh>
```

Custom renderers are an optional feature: they belong to the **custom-renderers** conformance profile ([[ref:sec-conformance-profiles]]) and are enabled by the `experimental.customRenderer` compile option.

This chapter specifies:

- how the renderer of each component is selected at compile time ([[ref:sec-custom-renderer-selection]]);
- which constructs a component that uses a custom renderer may not contain, and which validations do not apply to it ([[ref:sec-custom-renderer-static-semantics]]);
- the renderer interface and the `svelte/renderer` module ([[ref:sec-renderer-interface]]);
- how content is rendered through a renderer: the `renderer` option of `mount`, nodes, text, attributes, events and the other constructs ([[ref:sec-custom-renderer-rendering]]);
- crossings, where content that belongs to one renderer appears inside content that belongs to another ([[ref:sec-renderer-crossings]]);
- snippets and renderers ([[ref:sec-custom-renderer-snippets]]);
- server rendering, hydration and module resolution ([[ref:sec-custom-renderer-server]]).

The syntax and value validation of the `customRenderer` attribute of `<svelte:options>` are specified in [[ref:sec-svelte-options]] and the validation of the compile option in [[ref:sec-compile-options]]; this chapter specifies their meaning.

## Terms {#sec-custom-renderers-terms}

- A **renderer** is either the DOM, written null, or a **custom renderer**: an object with the operations listed in [[ref:sec-renderer-interface]].
- The **renderer module** of a component is the module specifier, if any, that ComponentRendererModule ([[ref:sec-componentrenderermodule]]) returns for it. The **renderer of a component** is the default export of its renderer module, or null when ComponentRendererModule returns null.
- A **custom renderer component** is a component whose renderer module is a String. A **DOM component** is any other component. When the feature is enabled, a DOM component has the renderer null; when it is disabled, it has no renderer at all ([[ref:sec-custom-renderer-mixing-disabled]]).
- Content **belongs** to a renderer: the nodes created for the template of a component belong to the renderer of that component, and the nodes created for a snippet belong to the renderer of the component that declared it ([[ref:sec-custom-renderer-snippets]]).
- The **current renderer** is a piece of runtime state: the renderer that node operations are performed with. It is null (the DOM) unless set by `mount` ([[ref:sec-custom-renderer-mount]]), by the instantiation of a component ([[ref:sec-custom-renderer-component-instantiation]]) or by a crossing ([[ref:sec-renderer-crossings]]). Every effect records the current renderer when it is created, and the current renderer is set to that recorded renderer whenever the effect or the block it belongs to runs, updates or removes nodes; it is restored afterwards.

The node kinds of a custom renderer are **fragment**, **element**, **text** and **comment**; they are what its `getNodeType` operation returns ([[ref:sec-renderer-interface]]). Where this chapter says that a node is *inserted*, *removed*, *created* or *read* while a custom renderer is current, the corresponding renderer operation is called.
