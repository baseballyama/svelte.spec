---
id: sec-svelte-attachments
title: The svelte/attachments module
---

The module `svelte/attachments` exports helpers for attachments ([[ref:sec-attach-tag]]).

- [[req:lib.attachments.exports]] The module `svelte/attachments` MUST export the functions `createAttachmentKey` and `fromAction`.

## createAttachmentKey ( ) {#sec-createattachmentkey}

`createAttachmentKey()` returns a new **attachment key** ([[ref:sec-attachment-keys]]): a Symbol that the runtime recognizes as designating an attachment when it is the key of a property of an object spread onto an element ([[ref:sec-attach-spread]]).

- [[req:lib.attachments.key.symbol]] `createAttachmentKey()` MUST return a Symbol, and each call MUST return a Symbol that is different from every Symbol returned before.
- [[req:lib.attachments.key.spread]] A property whose key was returned by `createAttachmentKey()` and whose value is a function, in an object spread onto an element, MUST be applied as an attachment of the element ([[ref:attach.key]]), and MUST NOT produce an attribute.

The description of the Symbol is implementation-defined (Annex E).

## fromAction ( action [ , fn ] ) {#sec-fromaction}

`fromAction` converts an action (the function of a `use:` directive, [[ref:sec-use-directive]]) into an attachment. Its second argument, if given, is a function that returns the argument of the action (not the argument itself).

```algorithm
fromAction(action, fn)
1. If fn is undefined, set fn to a function that returns undefined.
2. Return a new function attachment of one argument element that performs:
   a. Let result be ? Untrack(a function that returns ? Call(action, undefined, « element, ? Call(fn, undefined) »)).
   b. If result is undefined or null, set result to a new empty object.
   c. Let update be ? Get(? ToObject(result), "update") and destroy be ? Get(? ToObject(result), "destroy").
   d. If ToBoolean(update) is true, then
      i. Let ran be false.
      ii. Perform CreateEffect(render, a function that performs: let arg be ? Call(fn, undefined); if ran is true, perform ? Call(update, undefined, « arg »)).
      iii. Set ran to true.
   e. If ToBoolean(destroy) is true, register destroy to be called, with no arguments and a this value that is not result, when the active effect (the effect of the attachment, [[ref:sec-applyattachment]]) is destroyed.
   f. Return undefined.
```

- [[req:lib.attachments.from-action.call]] When the attachment returned by `fromAction(action, fn)` is applied to an element, `action` MUST be called exactly once, with two arguments: the element and the value of `fn()` (or `undefined` when `fn` is not given).
- [[req:lib.attachments.from-action.untracked]] The call of `action`, including the call of `fn` that produces its argument, MUST be untracked: a change of a signal read during that call does not apply the attachment again and does not call `action` again.
- [[req:lib.attachments.from-action.update]] If `action` returns an object with a truthy `update` property, then whenever a signal read by `fn` changes, `fn` MUST be called again and `update` MUST be called with its value as the only argument. `update` is not called when the attachment is first applied.
- [[req:lib.attachments.from-action.update-after-blocks]] The effect of step 2.d.ii is an action update effect ([[ref:sec-applyaction]]): when `update` is called because of a change, the DOM changes that blocks make for the same change MUST have been applied ([[ref:use.update.after-blocks]]).
- [[req:lib.attachments.from-action.no-update]] If the result of `action` has no truthy `update` property, `fn` MUST NOT be called again after the action has been called.
- [[req:lib.attachments.from-action.destroy]] If `action` returns an object with a truthy `destroy` property, `destroy` MUST be called once, with no arguments, when the attachment is cleaned up (when its element is removed, or when the attach tag's expression changes to another value).
- [[req:lib.attachments.from-action.not-method]] `update` and `destroy` MUST NOT be called as methods of the object returned by `action`: their this value is not that object.
- [[req:lib.attachments.from-action.result]] When `action` returns `undefined`, `null`, or an object without `update` and `destroy`, the attachment MUST be applied without error and nothing further happens.

Whether `update` is called when `fn` is re-evaluated to the same value, how many times `fn` is called when the attachment is applied, and whether signals read by `update` itself become dependencies of the effect that calls it, are implementation-defined (Annex E).

> NOTE: Unlike the `use:` directive ([[ref:use.update]]), `fromAction` calls `update` and `destroy` as plain functions, and does not read the argument deeply: only the signals read by `fn` cause `update` to be called.
