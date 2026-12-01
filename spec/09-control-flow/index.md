---
id: sec-control-flow
title: Control flow blocks
---

A **block** renders a part of the template conditionally, repeatedly, or depending on the state of a promise or on the identity of a value. This chapter specifies the four control flow blocks:

- the if block `{#if ...}` ([[ref:sec-if-block]]), which selects one of several branches by evaluating tests;
- the each block `{#each ...}` ([[ref:sec-each-block]]), which renders its body once per element of a collection;
- the key block `{#key ...}` ([[ref:sec-key-block]]), which recreates its content whenever the value of an expression changes;
- the await block `{#await ...}` ([[ref:sec-await-block]]), which selects a branch according to the state of a promise.

The snippet block `{#snippet ...}` shares the syntax of block tags and is a `Block`, but is specified by [[ref:sec-snippet-block]].

[[ref:sec-blocks]] specifies the syntax and semantics that all blocks share: the shape of block tags, the syntax error codes of misplaced, mismatched and unclosed block tags, the `block_empty` warning, and the branch selection operation used by if, key and await blocks.
