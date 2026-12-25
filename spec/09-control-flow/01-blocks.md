---
id: sec-blocks
title: Blocks
---

This clause specifies what the control flow blocks of this chapter, and the snippet block of [[ref:sec-snippet-block]], have in common.

## Syntax {#sec-blocks-syntax}

```grammar
Block ::= IfBlock / EachBlock / AwaitBlock / KeyBlock / SnippetBlock
```

A block is written with **block tags**:

- an **opening tag** starts with `{`, optional white space and `#` immediately followed by the name of the block (`if`, `each`, `await`, `key` or `snippet`), and ends with `}`;
- a **continuation tag** starts with `{`, optional white space and `:` immediately followed by a clause keyword (`else`, `then` or `catch`), and ends with `}`; it ends one clause of the block and starts the next;
- a **closing tag** consists of `{`, optional white space, `/` immediately followed by the name of the block, optional white space, and `}`.

Each clause of a block has a `Fragment` ([[ref:sec-fragments]]) as its content. Because a `Node` never starts with `{:` or `{/` (other than `{//` and `{/*`), a fragment inside a block ends in front of the next continuation or closing tag, which the block consumes.

The alternatives of `Block` start with distinct literals (`#if`, `#each`, `#await`, `#key`, `#snippet` after `{` and optional white space), so the order of the choice is not significant.

> NOTE: The grammar admits white space between `{` and `#` or `:`. In runes mode such white space is rejected for most tags by early errors of the individual blocks ([[ref:if.opening-whitespace]], [[ref:each.opening-whitespace]], [[ref:key.opening-whitespace]], [[ref:await.opening-whitespace]]). White space between `#`, `:` or `/` and the following name is never allowed.

## Static semantics: syntax error codes {#sec-blocks-syntax-errors}

A source text that is not matched by the grammar is rejected with a syntax error ([[ref:sec-grammar-notation-syntax-errors]]). This sub-clause gives the codes for the cases where the text stops being matchable at a block tag. The defaults of [[ref:sec-grammar-notation-syntax-errors]] apply to the other cases; in particular a missing `}` or other literal is `expected_token`, a missing required white space (for example `{#if(x)}`) is `expected_whitespace`, and an expression that the ECMAScript parser rejects (for example the empty expression of `{#if }`) is `js_parse_error`.

The **innermost open construct** at a position *p* is the innermost element (of any kind, [[ref:sec-elements]]) or block whose opening tag ends before *p* and whose content has not ended before *p*; if there is none, it is the component root.

The rules below for continuation tags, for closing tags and for the end of the source text outside a block tag apply where the source text is read as a `Fragment`. They do not apply inside another tag, inside a comment, or in the content of a `textarea`, `script` or `style` element, which contains no block tags; the rules of that construct give the code there. For example, `{:else}` and `{/if}` in a `textarea` are read as expression tags and rejected with `js_parse_error`, and a comment that is not closed is rejected as [[ref:markup.comment.unterminated]] says, also in a block that is not closed (`{#if a}<!-- b`).

- [[req:block.unknown-type]] When `{`, optional white space and `#` are not immediately followed by `if`, `each`, `await`, `key` or `snippet`, the code is `expected_block_type`. This includes white space after `#`, as in `{# if x}`.
- [[req:block.continuation-placement]] When a continuation tag (`{`, optional white space, `:`) occurs where the innermost open construct is not an if block, an each block or an await block (it is an element, a key block, a snippet block or the component root), the code is `block_invalid_continuation_placement`.
- [[req:block.close-unexpected]] When a closing tag (`{`, optional white space, `/` not followed by `/` or `*`) occurs where the innermost open construct is an element or the component root, the code is `block_unexpected_close`.
- [[req:block.close-mismatch]] When a closing tag occurs where the innermost open construct is a block, and the `/` is not immediately followed by the name of that block, the code is `expected_token`. This includes white space after `/`, as in `{/ if}`. If the name is followed by anything other than optional white space and `}`, the code is also `expected_token`.
- [[req:block.unclosed]] When the end of the source text is reached in a fragment and the innermost open construct is a block, the code is `block_unclosed`. When it is a regular element, the code is `element_unclosed` ([[ref:markup.error.element-unclosed]]).
- [[req:block.expression]] The expression of an opening or continuation tag is read with `@Expression` (or `@EachBlockExpression`); when it cannot be read the code is `js_parse_error`, and when it is followed by something other than what the block's grammar allows (for example `{#if a b}`) the code is `expected_token`.
- [[req:block.eof-in-tag]] When the end of the source text is reached inside a block tag, the code is the one that the rules of this chapter and the defaults give for the missing part: `expected_block_type` after `{#`; `expected_whitespace` where white space is required; `js_parse_error` where an expression is missing or not complete (`{#if (a`, `{#each a as b (`); `expected_identifier` where the index of an each block is missing (`{#each a as b,`); and `expected_token` for a missing literal (for example after the expression of `{#if a`, or after `{/` in a block). A rule for the placement or the order of a continuation or closing tag comes before the missing part: `{#if a}{:else}{:else` is rejected with `block_duplicate_clause`. The code is not `unexpected_eof`, except where bracket matching reaches the end: when the end of the source text is reached inside an unclosed `{` or `[` of the context pattern of an each block, or of the value or error pattern of an await block, or, when [TS] is true, inside an unclosed `<` of the type parameters of a snippet block ([[ref:sec-externalsnippetparameters]]), the code is the one that bracket matching gives ([[ref:sec-bracket-matching]]), that is `unexpected_eof`, or `unterminated_string_constant` inside an unclosed string or template literal.
- [[req:block.invalid-placement]] When `{` immediately followed by `#` occurs inside a quoted or unquoted attribute value ([[ref:sec-attributes]]) or inside the content of a `textarea` element, the code is `block_invalid_placement`. Blocks are not allowed in these places.

> NOTE: In the reference implementation the codes above follow from its reading strategy: an opening tag dispatches on the block name, a continuation or closing tag is interpreted relative to the innermost open construct, and the end of input is checked against the innermost open construct. The grammar of this chapter accepts exactly the same texts; the codes are specified separately because a PEG does not determine them. Clause-specific codes (`block_invalid_elseif`, `block_duplicate_clause`, `expected_pattern`, `expected_identifier`) are given by the clauses of the individual blocks.

## Static semantics: warnings {#sec-blocks-warnings}

A **clause fragment** of a block is the fragment of one of its clauses: the consequent of an if block or of an `{:else if}` clause, the fragment of an `{:else}` clause, the body and the `{:else}` fragment of an each block, the content of a key block, the pending, then and catch fragments of an await block, and the body of a snippet block.

- [[req:block.empty]] Emit a compile warning with code `block_empty` for each clause fragment whose nodes are exactly one text node whose source text, before character references are decoded ([[ref:sec-character-references]]), consists only of ECMAScript WhiteSpace and LineTerminator code points (the code points that `String.prototype.trim` removes, including U+00A0 and U+FEFF). No warning is emitted for a clause fragment without nodes, or whose single node is a comment or anything other than text. A character reference is not white space of the source text: `{#if a}&#32;{/if}` and `{#if a}&nbsp;{/if}` produce no warning, although their text decodes to white space.

> NOTE: A clause fragment without nodes (as in `{#if a}{/if}`) does not produce the warning: the reference assumes that the author is still typing. The warning can be suppressed with a `svelte-ignore` comment ([[ref:sec-diagnostic-codes]]).

## Runtime semantics: branches {#sec-blocks-branches}

If blocks, key blocks and await blocks render at most one **branch** at a time, chosen by a **branch key**. A branch is the content of one clause fragment, instantiated inside a `branch` effect ([[ref:sec-reactivity]]). Their client semantics are defined with a **branch slot**, a Record with the fields

- `[[Anchor]]`: a DOM node; the content of a newly created branch is inserted immediately before it;
- `[[Branches]]`: a List of Records `{ [[Key]], [[Effect]], [[Outroing]] }`, the branches whose content is currently in the DOM.

### CreateBranchSlot ( anchor ) {#sec-createbranchslot}

```algorithm
CreateBranchSlot(anchor)
1. Return the Record { [[Anchor]]: anchor, [[Branches]]: « » }.
```

### UpdateBranchSlot ( slot, key, render [ , immediate ] ) {#sec-updatebranchslot}

*render* is either empty or an abstract closure with one parameter, an anchor node, that instantiates a clause fragment ([[ref:sec-instantiatefragment]]) before that node. *immediate* is a Boolean, false if it is not given; only `<svelte:element>` passes true ([[ref:sec-createsvelteelement]]).

```algorithm
UpdateBranchSlot(slot, key, render, immediate)
1. Let selected be the element b of slot.[[Branches]] such that SameValueZero(b.[[Key]], key) is true, or empty if there is no such element.
2. If selected is not empty and selected.[[Outroing]] is true, then
   a. Set selected.[[Outroing]] to false.
   b. Perform ResumeEffect(selected.[[Effect]]).
3. Else if selected is empty and render is not empty, then
   a. Let effect be CreateEffect(branch, a closure that performs render(slot.[[Anchor]])).
   b. Set selected to the Record { [[Key]]: key, [[Effect]]: effect, [[Outroing]]: false }.
   c. Append selected to slot.[[Branches]].
4. For each element b of slot.[[Branches]] such that b is not selected and b.[[Outroing]] is false, do
   a. If immediate is true, remove b from slot.[[Branches]] and perform DestroyEffect(b.[[Effect]]), which removes its DOM nodes without playing outros.
   b. Else,
      i. Set b.[[Outroing]] to true.
      ii. Perform PauseEffect(b.[[Effect]]). When the outro transitions started by PauseEffect have finished (immediately if there are none), remove b from slot.[[Branches]] and perform DestroyEffect(b.[[Effect]]), which removes its DOM nodes.
5. Return unused.
```

The observable consequences are stated as requirements of the individual blocks: a branch whose key is selected again is kept (its DOM nodes are not recreated); a branch whose key is no longer selected is removed after its outro transitions; selecting a branch while it is outroing aborts the outro and keeps its DOM nodes; and new content is inserted at the anchor, that is, after the content of branches that are still outroing.

> NOTE: When a block runs in a batch whose DOM changes are deferred (for example while asynchronous work is pending, [[ref:sec-async]]), the reference creates the new branch outside the document and applies UpdateBranchSlot when the batch is committed. The resulting DOM is the same.

## Runtime semantics: server {#sec-blocks-server}

On the server, a block renders the HTML of the branch it selects, in place, and nothing for a clause that is not selected. The comments that an implementation adds around blocks and branches to support hydration are implementation-defined (Annex E).

## Runtime semantics: hydration {#sec-blocks-hydration}

When a component is hydrated ([[ref:sec-ssr-hydration]]), each block adopts the DOM nodes that server rendering produced for the branch it selects, instead of creating them. When the client selects a different branch than the server rendered (a hydration mismatch), the block removes the server-rendered content of the block and renders its branch as on the client; the rest of the component continues to hydrate. The individual blocks state this as requirements.
