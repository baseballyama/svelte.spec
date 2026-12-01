---
id: sec-annex-e-control-flow
title: Control flow blocks
---

## Implementation-defined aspects of control flow blocks {#sec-annex-e-control-flow-list}

- The comments that the implementation inserts in the DOM and in server-rendered HTML around blocks, branches and each items (hydration markers), and the anchor nodes it uses to position block content ([[ref:sec-blocks-server]]).
- Which DOM nodes are moved, and in which order, when a keyed each block reorders its items; only the resulting order and the reuse of DOM nodes are specified ([[ref:each.keyed.order]], [[ref:each.keyed.reuse]]).
- Where the content of a removed each item, or of a removed if, key or await branch, sits relative to other content while its outro transitions run ([[ref:each.remove-transition]], [[ref:sec-updatebranchslot]]), beyond the requirement that new key block content is inserted after the outroing content ([[ref:key.transition]]).
- Whether the pending fragment of an await block is rendered, briefly, when the thenable settles before the task that renders the pending fragment would observe it (the order of that task relative to the thenable's own reaction jobs); for a native promise that is already settled the reference renders the pending fragment when a flush happens before the promise reaction job runs ([[ref:await.pending]]).
- Whether a test of an if block that has been evaluated before, and none of whose signals has changed, is evaluated again when the block runs, or its previous value is reused ([[ref:if.test-reevaluation]]); the reference reuses the value of a test that contains a call and evaluates every other test again.
- Whether the content of the items of a keyed each block is instantiated before `each_key_duplicate` is thrown ([[ref:sec-createeachblock]]).
- In production mode on the client, the value of a default value in the context pattern of an each block that refers to an identifier declared later in the same pattern ([[ref:each.context-pattern.tdz]]).
- In production mode, the behavior of a keyed each block whose key expression yields different values for the same element ([[ref:each.key.volatile]]).
- The order in which the elements of a collection, the key expressions, and the tests of nested blocks are evaluated relative to each other when a block is updated, beyond the requirements of [[ref:if.test-order]] and [[ref:sec-createeachblock]].
- The wording of the messages of `block_duplicate_clause`, `block_invalid_continuation_placement`, `block_invalid_elseif`, `block_invalid_placement`, `block_unclosed`, `block_unexpected_character`, `block_unexpected_close`, `each_key_without_as`, `expected_block_type`, `expected_pattern`, `block_empty`, `bind_invalid_each_rest`, `each_key_duplicate` (including whether it names the duplicate key and its indexes) and `each_key_volatile`.
