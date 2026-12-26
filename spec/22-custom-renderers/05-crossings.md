---
id: sec-renderer-crossings
title: Crossings
---

A **crossing** is a place where content that belongs to one renderer (the **guest**) is rendered inside content that belongs to another (the **host**). Either may be the DOM (null). A crossing is created when a component or a snippet whose renderer is not the current renderer is rendered: a custom renderer component inside DOM content, a DOM component inside custom renderer content, content of one custom renderer inside content of another, a snippet passed from a component of one renderer to a component of another ([[ref:sec-custom-renderer-snippets]]), and `mount` with a renderer that is not the renderer of the component ([[ref:renderer.mount.identity]]).

- [[req:renderer.cross.when]] A crossing MUST be created exactly when the renderer of the component or snippet being rendered is not the current renderer (compared by identity). Content whose renderer is the current renderer is rendered in place.

At each crossing the renderers provide a **connection**: an object with

| Property | Meaning |
|---|---|
| `node` | optional: a node owned by the host that represents the guest content in the host tree |
| `container` | an element-or-fragment owned by the guest, into which the guest content is rendered |
| `destroy` | optional: a function called once the guest content has been removed |

## CrossRenderers ( guest, anchor, render ) {#sec-crossrenderers}

guest is the renderer of the content (null for the DOM); anchor is a node of the current renderer that marks the position of the content in the host tree; render is a step list that renders the content at the anchor it is given and returns a value (for a component, its instance exports object).

```algorithm
CrossRenderers(guest, anchor, render)
1. Let host be the current renderer.
2. Let parent be the parent of anchor (read with the host renderer; null if it has none).
3. If guest is not null and guest has an embed method, let connection be ? Call(guest.embed, guest, « { host, parent, anchor } »).
4. Else, if host is not null and host has a host method, let connection be ? Call(host.host, host, « { guest, parent, anchor } »).
5. Else, throw a runtime error with code renderer_cannot_cross.
6. Let node be connection.node if it is neither undefined nor null; otherwise a new marker node created with the host renderer (a comment created with `createComment` when host is a custom renderer, an empty text node when host is the DOM).
7. Insert node before anchor, with the host renderer. node is the content of the crossing in the host tree: it is moved and removed with the block that contains the crossing, like any other node.
8. Let container be connection.container.
9. Set the current renderer to guest.
10. Append to container, with the guest renderer, two new marker nodes start and end (comments for a custom renderer, empty text nodes for the DOM), and register the crossing with container ([[ref:sec-shared-containers]]).
11. If guest is null, make container a delegation root ([[ref:sec-createdelegationroot]]) until the crossing is destroyed.
12. Let result be the result of creating a branch effect ([[ref:sec-effects]]) that performs render with end as its anchor.
13. Set the current renderer to host (also when step 12 throws).
14. Register a teardown of the current effect (also when step 12 throws) that, when the crossing is destroyed:
    a. unregisters the crossing from container;
    b. removes, with the guest renderer, start, end and every node between them from container;
    c. ends the delegation root of step 11, if any;
    d. calls connection.destroy, if it is a function, with no arguments.
15. Return result.
```

The error of step 5, and an exception thrown by `embed` or `host` in step 3 or 4 (which is how a renderer rejects a position), are thrown synchronously by the rendering of the content (for example by `mount`, or by the update of the block that renders it), and are handled like any other error thrown while rendering ([[ref:sec-svelte-boundary]]).

### Requirements {#sec-renderer-crossings-requirements}

- [[req:renderer.cross.embed]] When the guest is a custom renderer with an `embed` method, the implementation MUST call it, with the guest as this value, with an object whose only properties are `host` (the host renderer, null for the DOM), `parent` and `anchor`; the host's `host` method MUST NOT be called.
- [[req:renderer.cross.host]] Otherwise, when the host is a custom renderer with a `host` method, the implementation MUST call it, with the host as this value, with an object whose only properties are `guest` (the guest renderer, null for the DOM), `parent` and `anchor`.
- [[req:renderer.cross.error]] When neither applies (in particular, when DOM content would be rendered inside content of a custom renderer without `host`, or content of a custom renderer without `embed` inside the DOM), the implementation MUST throw a runtime error with code `renderer_cannot_cross`. The error MUST be handled by the nearest `<svelte:boundary>` around the position of the content, like any other error thrown while rendering.
- [[req:renderer.cross.connection-error]] When `embed` or `host` throws, the exception MUST propagate as an error thrown while rendering the content: it is thrown by `mount` or handled by the nearest `<svelte:boundary>` around the position of the content, and no node is inserted for the crossing.
- [[req:renderer.cross.parent]] `parent` MUST be the host-owned parent of the position of the content: the host element when the component or snippet is directly inside an element, and otherwise the node that contains the position when the crossing is created, which may be a fragment that is not yet inserted anywhere. `anchor` MUST be a node of the host renderer at that position. Renderers MUST NOT assume that parent is connected to a document or that its layout is final.
- [[req:renderer.cross.node]] The `node` of the connection MUST be inserted into the host tree at the position of the content, and moved and removed with it, by the implementation.
- [[req:renderer.cross.no-node]] When the `node` of the connection is undefined or null, the implementation MUST insert in its place a new marker node created with the host renderer: an empty text node when the host is the DOM, and a comment created with `createComment` (not a text node) when the host is a custom renderer.
- [[req:renderer.cross.container]] The guest content MUST be rendered into the `container`, appended after the nodes it already has.
- [[req:renderer.cross.per-instance]] `embed` or `host` MUST be called once for each crossing, synchronously, when the component instance or snippet is rendered: each instance of a component has its own crossing.
- [[req:renderer.cross.teardown]] When a crossing is destroyed (its block is removed, or the root is unmounted), the implementation MUST remove the guest content from the container and the node from the host tree (directly, or by removing host content that contains it), and only then call `destroy`. For a crossing inside the content of another crossing that is destroyed with it, removing the node of the outer crossing from its host tree is enough: `destroy` of the inner crossing MAY be called while the inner node is still in the container of the outer one. Renderers do not remove the node or the content themselves.
- [[req:renderer.cross.custom-in-custom]] Content of a custom renderer MUST be able to cross into content of another custom renderer (through the guest's `embed` with a non-null `host`, or the host's `host` with a non-null `guest`).

The following hold across crossings, as if the content were rendered in place:

- [[req:renderer.cross.context]] Context ([[ref:sec-context]]) set by a component on one side of a crossing MUST be visible to the components on the other side.
- [[req:renderer.cross.reactivity]] Props passed across a crossing MUST stay reactive, and updates MUST be applied with the renderer that the content belongs to.
- [[req:renderer.cross.boundary]] An error thrown while rendering or updating content on either side of a crossing MUST be handled by the nearest `<svelte:boundary>` around it, whichever renderer that boundary belongs to; the crossing is destroyed with the content of the boundary.
- [[req:renderer.cross.mount-dom-target]] Mounting a custom renderer component with `mount` and a DOM target, without the `renderer` option, MUST render it across a crossing whose host is the DOM, whichever renderer is current when `mount` is called.
- [[req:renderer.cross.mount-dom-component]] Mounting a DOM component with `mount` and a `renderer`, into a target of that renderer, MUST render it across a crossing whose host is that renderer.

> NOTE: In the reference implementation, `mount` without the `renderer` option and `createClassComponent` do not make the DOM the current renderer. When they are called in the script or an effect of a custom renderer component, the operations of that component's renderer get the DOM target ([[ref:sec-annex-f-renderer-mount-current]]).

## DOM containers {#sec-dom-containers}

When the guest is the DOM, its content is in a DOM container that is usually not inside the target of a DOM `mount`, and may not be connected to a document.

- [[req:renderer.cross.dom-container-events]] Event attributes in DOM content rendered into a container MUST work as in any DOM content, including delegated events ([[ref:sec-event-delegation]]), whether or not the container is connected to a document. Events do not propagate from one renderer to another.

## Shared containers {#sec-shared-containers}

Several crossings can return the same container (for example several scenes drawn into one canvas). The content of each crossing stays between its own markers.

- [[req:renderer.cross.shared-container]] When several crossings share a container and all the crossings of the container have the same host renderer, the implementation MUST keep their contents in the container in the same order as their host nodes in the host tree. The order is restored after the initial render (no later than the next microtask after the crossings are created) and after each update that moves host nodes (for example a keyed each block, [[ref:renderer.construct.keyed-each]]), before the user effects of that update run.

### SyncSharedContainer ( container ) {#sec-syncsharedcontainer}

```algorithm
SyncSharedContainer(container)
1. Let crossings be the crossings registered with container, in the order of their contents in container.
2. If the crossings do not all have the same host renderer, return.
3. Group the crossings by the root of the host tree that contains their host node (with the host renderer, following parents up to a node without a parent or to a fragment).
4. Sort the crossings of each group by the tree order of their host nodes.
5. Let order be crossings, where the crossings of each group are replaced, in the positions they occupy, by the crossings of that group in sorted order.
6. Moving backwards from the second to last crossing of order, if the content of a crossing is not immediately before the content of the next one, move its nodes, from its start marker to its end marker, before the start marker of the next one, with the guest renderer.
7. Record order as the order of the crossings of container.
```

- [[req:renderer.cross.shared-container-nested]] Moving the content of a crossing can move the host nodes of crossings nested inside it, which can be registered with another shared container. Unless a shared container is **nested in itself** (a crossing registered with it has its host node in the content of the same container, directly or through the contents of other containers), the implementation MUST repeat SyncSharedContainer for all shared containers until no content moves, so that every shared container is in the order of its host nodes. When a shared container is nested in itself, the order of the contents in the shared containers, and whether the repetition ends, are implementation-defined (Annex E).

The order of crossings whose host nodes are in different trees, or of the crossings of a container whose crossings do not all have the same host renderer, is implementation-defined (Annex E).

> NOTE: Step 5 keeps the positions that the crossings of each tree occupy, so two containers that are nested in each other can change each other's order in every round. The reference implementation then does not return from the synchronization. A comment in its source gives the assumption: the repetition ends because "content only ever contains the host nodes of crossings nested deeper". Renderers that return a shared container should not let its content contain crossings that lead back to it.
