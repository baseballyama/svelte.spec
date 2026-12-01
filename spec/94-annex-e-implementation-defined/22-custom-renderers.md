---
id: sec-annex-e-custom-renderers
title: Custom renderers
---

## Implementation-defined aspects of custom renderers {#sec-annex-e-custom-renderers-list}

- The sequence of renderer calls: how often and in which order the tree is read (`getFirstChild`, `getLastChild`, `getNextSibling`, `getParent`, `getNodeType`, `getText`, `getAttribute`, `hasAttribute`), in which order nodes are created and inserted, whether a node is filled before or after it is inserted, and whether `setText` is called for the initial text of a text node ([[ref:sec-renderer-objects]]).
- The number, positions and data of the marker comments created in custom renderer content ([[ref:sec-custom-renderer-nodes]]), and of the marker nodes of crossings ([[ref:sec-crossrenderers]]).
- Whether an attribute written without a value is passed to `setAttribute` as the empty String or as true; the reference implementation passes true when the element also has a spread attribute or when the attribute name is one that it does not set statically in DOM components (`autofocus`, `muted`, `defaultValue`, `defaultChecked`), and the empty String otherwise ([[ref:renderer.attr.boolean]]).
- The order in which the attributes of an element are set, whether `setAttribute` is called again with an unchanged value, whether `removeAttribute` is called for an initial value that is null or undefined (the reference implementation calls it for null but not for undefined, and for both for `class` and `style`), and the formatting of the `class` and `style` Strings ([[ref:sec-custom-renderer-attributes]], [[ref:renderer.attr.nullish]]).
- The treatment of the spread key `__value`; the reference implementation passes it to `setAttribute` as the attribute `value` ([[ref:renderer.attr.spread]]).
- Whether the development-mode runtime warning `dynamic_void_element_content` is emitted for a `<svelte:element>` in custom renderer content whose `this` value is the name of an HTML void element and that has children; the reference implementation emits it ([[ref:renderer.tree.elements]]).
- The values passed for the attributes `value`, `checked`, `selected`, `defaultValue`, `defaultChecked` and `autofocus` ([[ref:sec-custom-renderer-attributes]]).
- Whether the options passed to `addEventListener` have a `passive` property ([[ref:sec-custom-renderer-events]]).
- The behavior of a component compiled without the feature that is rendered while a custom renderer is current ([[ref:sec-custom-renderer-mixing-disabled]]).
- The treatment of the empty String as a renderer module ([[ref:sec-custom-renderer-module]]), and as the value of the `experimental.customRenderer` compile option: the reference implementation then rejects every `customRenderer` attribute of `<svelte:options>`, including `customRenderer={null}`, with `svelte_options_customrenderer_disabled` ([[ref:sec-componentrenderermodule]]).
- What `parent` is when a crossing is created for content that is not directly inside an element ([[ref:renderer.cross.parent]]), and which host node `anchor` is.
- The relative order of crossings that share a container but whose host nodes are in different trees or whose host renderers differ ([[ref:sec-shared-containers]]).
- Whether `new` with a custom renderer component compiled with `compatibility.componentApi` set to 4 throws when the program uses delegated events: the reference implementation adds the delegated listeners to the target as if it were a DOM node, and throws a `TypeError` for a target without `addEventListener` ([[ref:renderer.mount.class-component-new]]).
- Whether the server module of a custom renderer component exports the exports of its module script, and whether its module script runs on the server ([[ref:sec-custom-renderer-server-rendering]]).
- Whether internal operations that only apply to the DOM (in the reference implementation, reaching them throws `custom_renderer_unsupported_operation`, which indicates a bug in the implementation) can be reached by a conforming program.
- The wording of the messages of `incompatible_with_custom_renderer`, `svelte_options_customrenderer_disabled`, `renderer_cannot_cross`, `snippet_renderer_mismatch`, `invalid_snippet_in_custom_renderer`, `custom_renderer_unavailable_on_server` and `custom_renderer_unsupported_operation`, and of `options_invalid_value` for `experimental.customRenderer`.
