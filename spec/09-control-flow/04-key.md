---
id: sec-key-block
title: The key block
---

## Syntax {#sec-key-block-syntax}

```grammar
KeyBlock ::= "{" _ "#key" __ @Expression _ "}" Fragment KeyBlockClose
KeyBlockClose ::= "{" _ "/key" _ "}"
```

- [[req:key.syntax]] An implementation MUST accept every key block matched by `KeyBlock`, subject to the early errors below, and MUST reject every other text that starts a key block.

The **key expression** of a key block is the expression of its opening tag; its **content** is the `Fragment`.

- [[req:key.no-continuation]] A key block has no continuation clauses: a continuation tag whose innermost open construct is a key block is rejected with `block_invalid_continuation_placement` ([[ref:block.continuation-placement]]).

## Static semantics: early errors {#sec-key-block-early-errors}

- [[req:key.opening-whitespace]] In runes mode, it is a compile error with code `block_unexpected_character` if white space occurs between `{` and `#` in the opening tag of a key block. White space between `{` and `/` of the closing tag is allowed, and in legacy mode both are allowed.

## Runtime semantics: client {#sec-key-block-runtime}

### CreateKeyBlock ( block, anchor ) {#sec-createkeyblock}

```algorithm
CreateKeyBlock(block, anchor)
1. Let slot be CreateBranchSlot(anchor).
2. Perform CreateEffect(block, a closure that performs the following steps when run):
   a. Let key be ? Evaluate(the key expression of block).
   b. If the component is in legacy mode, key is an Object and IsCallable(key) is false, set key to a new ordinary object.
   c. Perform UpdateBranchSlot(slot, key, a closure that instantiates the content of block before its argument).
   d. Return unused.
3. Return unused.
```

The block effect depends on the signals read while evaluating the key expression, and runs again when one of them changes. Step 2.b gives every evaluation of a non-callable object key in legacy mode a fresh key, so that the content is recreated whenever the block runs again ([[ref:sec-annex-b-legacy]]). A function key is compared like any other key.

- [[req:key.initial]] The content of a key block MUST be its fragment, rendered once.
- [[req:key.change]] When the block runs again and the key is not equal (SameValueZero) to the previous key, the existing content MUST be destroyed (after its outro transitions) and the content MUST be created anew: elements are new DOM nodes, and components inside it are instantiated again. The new content is created before the old content is destroyed (steps 3 and 4 of [[ref:sec-updatebranchslot]]): without outro transitions, an `$effect.pre` of a component instantiated in the new content first runs, while that component is initialized ([[ref:effect.pre.init]]), before the teardown functions of the effects in the old content, and those teardown functions run before the `$effect`s of the new content.
- [[req:key.equality]] Keys are compared with SameValueZero: a key that is `NaN` again, or that changes between `+0` and `-0`, is unchanged.
- [[req:key.same]] When the block runs again and the key is equal (SameValueZero) to the previous key, the content MUST be kept; only the parts that depend on changed state are updated.
- [[req:key.legacy-object]] In legacy mode, when the key is an object that is not callable, the content MUST be created anew each time the block runs again, even if the key is the same object (for example after `obj.x += 1` or `obj = obj`). A key that is a function or a primitive is compared as in [[ref:key.equality]], so the content is kept when the same value is assigned again.
- [[req:key.resume-outro]] When the block runs again and the key is equal (SameValueZero) to the key of earlier content that is still in the DOM because its outro transitions are running, the outro MUST be aborted and that content kept (its DOM nodes are not recreated), and the content of the current key MUST be removed after its outro transitions.
- [[req:key.transition]] When the key changes and the old content has outro transitions, the new content MUST be created immediately and inserted after the old content, which stays in the DOM until its outro transitions have finished. Intro transitions of the new content play ([[ref:sec-transitions]]).

## Runtime semantics: server {#sec-key-block-server}

- [[req:key.server]] Server rendering MUST output the HTML of the content of the key block.
- [[req:key.server.no-evaluation]] Server rendering MUST NOT evaluate the key expression.
