---
id: sec-element-directive-ordering
title: Order of actions and attachments
---

Actions ([[ref:sec-use-directive]]) and attachments ([[ref:sec-attach-tag]]) run in `user` effects ([[ref:sec-createeffect]]) created when their host element is created. Their order therefore follows the tree order of effects ([[ref:sec-effect-ordering]]). This clause states the resulting order in terms of the template.

## Application order {#sec-element-directive-application-order}

When an element is instantiated ([[ref:sec-instantiateregularelement]]), its attributes, `class:` and `style:` directives and its content are created first (including the elements, blocks and components of its content, and their actions and attachments). Then, for each `use:` directive and attach tag of the element, in source order, ApplyAction ([[ref:sec-applyaction]]) or ApplyAttachment ([[ref:sec-applyattachment]]) is performed.

> NOTE: This order determines when actions and attachments are called. When the values of `class:` and `style:` directives are evaluated is implementation-defined (Annex E), so the order in which they and an attachment expression are evaluated is not specified: for `<div class:on={a()} {@attach b()}></div>`, the reference calls `b` before `a`.

- [[req:use.order.element]] The actions and attachments of one element MUST run in the source order of their `use:` directives and attach tags, interleaved (for `<div use:a {@attach b} use:c>`, `a`, then `b`, then `c`).
- [[req:use.order.tree]] The actions and attachments of the elements inside an element other than `<svelte:element>` (including elements rendered by blocks and by components in its content) MUST run before those of the element itself. On mount, the actions and attachments of elements that are not nested within one another MUST run in document order. In a later flush, those that run MUST run in the order in which their effects are created ([[ref:reactivity.effect.order-update]]), which can differ from the document order: an each block creates its new items before an attachment inside an item that stays is applied again.
- [[req:use.order.effects]] On mount, actions and attachments MUST run after every `$effect.pre` of the component has run, after the `$effect`s of the components rendered inside their host element (unless the host element is rendered by `<svelte:element>`, [[ref:use.order.svelte-element]]), and before the top-level `$effect`s of the component whose template contains the host element.

- [[req:use.order.svelte-element]] The actions and attachments of an element rendered by `<svelte:element>` MUST run before those of the elements inside it and before the `$effect`s of the components inside it, on mount and when a new element is created because the tag changes. When they run, the content of the element has already been created and the element is in the document ([[ref:use.timing]]).

> NOTE: For `<svelte:element>`, the reference applies the element's actions and attachments before it creates the element's content, so their `user` effects precede those of the content in tree order. Since `user` effects run after the whole template has been created, the content is nevertheless in place when they run.

> EXAMPLE: For a component whose script has `$effect.pre(p)` and `$effect(e)` and whose template is `<div use:a><span {@attach b}></span><Child /></div>`, where `Child` has an `$effect(c)`, the functions run in the order `p`, `b`, `c`, `a`, `e`.

## Destruction order {#sec-element-directive-destruction-order}

When a host element is destroyed (because the block branch, component or effect that created it is destroyed), the effects created by ApplyAction and ApplyAttachment are destroyed with the effect that created the element ([[ref:sec-destroyeffect]]).

- [[req:use.order.destroy]] When an element is destroyed, the element MUST be removed from the document before the `destroy` functions of its actions and the cleanup functions of its attachments are called. The functions for all elements that one block removes in a flush, or that an unmount removes, MUST be called in the order in which [[ref:use.order.element]], [[ref:use.order.tree]] and [[ref:use.order.svelte-element]] place on mount the actions and attachments of the elements that exist then, whatever the times at which they were applied: those of the elements inside an element other than `<svelte:element>` before those of the element itself, those of an element rendered by `<svelte:element>` before those of the elements inside it, those of elements that are not nested within one another in document order, and for one element in the source order of its `use:` directives and attach tags. When several blocks remove elements in one flush, the functions for the elements that one block removes are called when that block runs ([[ref:reactivity.effect.order-update]]): an each block that removes an item does so before an if block inside an earlier item removes its content.
