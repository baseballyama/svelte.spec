---
id: sec-renderer-interface
title: The renderer interface
---

## The svelte/renderer module {#sec-svelte-renderer-module}

The public module `svelte/renderer` exports the function `createRenderer` and, for TypeScript, the types `Renderer`, `RendererConnection`, `RendererNodes` and `NodeType`.

- [[req:renderer.module.create-renderer]] `createRenderer(renderer)` MUST return its argument, unchanged. It exists to give the renderer object a type.

On the server, `svelte/renderer` is a stub ([[ref:sec-custom-renderer-module-resolution]]).

## Renderer objects {#sec-renderer-objects}

A custom renderer is an object with the following methods. The implementation calls them as methods of the renderer object (with the renderer as the this value) and never calls any other property of it. The node arguments are nodes that the renderer itself created (or the mount target, [[ref:sec-custom-renderer-mount]]); *element-or-fragment* means a node whose kind is element or fragment.

| Method | Called with | Must return / do |
|---|---|---|
| `createFragment()` | | a new fragment |
| `createElement(name)` | the element name, a String | a new element |
| `createText(data)` | a String | a new text node |
| `createComment(data)` | a String | a new comment |
| `getNodeType(node)` | a node | `"fragment"`, `"element"`, `"text"` or `"comment"` |
| `getText(node)` | a text node or comment | its text, or its data |
| `setText(node, text)` | a text node, a String | set its text |
| `getAttribute(element, name)` | an element, a String | the value of the attribute, or null if it is not set |
| `setAttribute(element, name, value)` | an element, a String, any value | set the attribute ([[ref:sec-custom-renderer-attributes]]) |
| `removeAttribute(element, name)` | an element, a String | remove the attribute |
| `hasAttribute(element, name)` | an element, a String | whether the attribute is set |
| `getFirstChild(node)` | an element-or-fragment | its first child, or null |
| `getLastChild(node)` | an element-or-fragment | its last child, or null |
| `getNextSibling(node)` | a node | its next sibling, or null |
| `getParent(node)` | a node | its parent, or null |
| `insert(parent, node, anchor)` | an element-or-fragment, a node, a child of parent or null | insert node into parent before anchor, or at the end when anchor is null; a node that is already in a tree is moved. Inserting a fragment inserts its children, in order, and leaves the fragment empty |
| `remove(node)` | a node | remove node from its parent |
| `addEventListener(element, type, handler, options)` | an element, a String, a function, an object | start calling handler for events of type ([[ref:sec-custom-renderer-events]]) |
| `removeEventListener(element, type, handler, options)` | the same | stop calling handler |
| `embed(context)` | optional; see [[ref:sec-renderer-crossings]] | a connection |
| `host(context)` | optional; see [[ref:sec-renderer-crossings]] | a connection |

The implementation relies on these methods behaving as described (a tree of nodes in which each node has at most one parent, and in which children are ordered); with a renderer that does not, the behavior is undefined. In particular the implementation uses `hasAttribute`, not the result of `getAttribute`, to decide whether an attribute is set, so a renderer may store null as the value of an attribute.

- [[req:renderer.interface.operations]] The implementation MUST NOT read any property of a renderer object other than the methods listed above. A renderer that has neither `embed` nor `host` MUST be usable for content that does not cross renderers.

The exact sequence of calls (how often the implementation reads the tree with `getFirstChild`, `getNextSibling` and `getParent`, in which order nodes are created and inserted, whether a node is created and filled before or after it is inserted, and whether `setText` is called for the initial text of a text node) is implementation-defined (Annex E). The implementation creates new nodes for each instance of a template; it never requires a renderer to clone nodes.
