---
id: sec-each-block
title: The each block
---

## Syntax {#sec-each-block-syntax}

```grammar
EachBlock ::= "{" _ "#each" __ @EachBlockExpression _ EachBlockContext? EachBlockIndex? EachBlockKey? _ "}"
    Fragment EachBlockElse? EachBlockClose
EachBlockContext ::= "as" __ @Pattern
EachBlockIndex ::= _ "," _ Identifier
EachBlockKey ::= _ "(" _ @Expression _ ")"
EachBlockElse ::= "{" _ ":else" _ "}" Fragment
EachBlockClose ::= "{" _ "/each" _ "}"
```

- [[req:each.syntax]] An implementation MUST accept every each block matched by `EachBlock`, subject to the early errors below, and MUST reject every other text that starts an each block.

The parts of an each block are:

- the **collection expression**, the expression of the match of `@EachBlockExpression` ([[ref:sec-externaleachblockexpression]]);
- the **context**, the pattern of `EachBlockContext`, if present: an identifier or a destructuring pattern (with default values and rest elements), and, when the component uses TypeScript, an optional type annotation;
- the **index**, the `Identifier` of `EachBlockIndex`, if present;
- the **key expression**, the expression of `EachBlockKey`, if present, with enclosing parentheses removed;
- the **body**, the `Fragment` after the opening tag;
- the **else fragment**, the `Fragment` of `EachBlockElse`, if present.

> NOTE: `@EachBlockExpression` stops in front of `as`, so that `{#each items as item}` is not read as the TypeScript assertion `items as item`, and it stops after the first operand of a comma expression, so that in `{#each items, i}` the `, i` is the index. Without an `as` clause, a parenthesized expression directly after the collection is part of the collection expression: `{#each f (x)}` iterates over the result of the call `f(x)` and has no key.

## Static semantics: syntax error codes {#sec-each-block-syntax-errors}

In addition to [[ref:sec-blocks-syntax-errors]]:

- [[req:each.pattern]] The context is read with `@Pattern`, and the codes are those of ExternalPattern ([[ref:sec-externalpattern]]): when `as` and white space are followed by a template reserved word (as in `{#each items as class}`), the code is `unexpected_reserved_word` ([[ref:sec-identifier-syntax-errors]]); when they are followed by neither an identifier nor `{` or `[`, the code is `expected_pattern`; a `{` or `[` whose brackets do not match is rejected with `expected_token`, one that is not closed before the end of the source text with `unexpected_eof` ([[ref:block.eof-in-tag]]), and one that does not start a valid destructuring pattern with `js_parse_error`.
- [[req:each.index-identifier]] When `,` (and optional white space) is not followed by an identifier, the code is `expected_identifier`; when it is followed by a reserved word, the code is `unexpected_reserved_word` ([[ref:sec-identifier-syntax-errors]]).
- [[req:each.else-duplicate]] When a second `{:else}` continuation tag occurs in an each block, the code is `block_duplicate_clause`.
- [[req:each.continuation-invalid]] When the `:` of a continuation tag of an each block is not immediately followed by `else`, or `else` is not followed by optional white space and `}` (for example `{:else if x}`), the code is `expected_token`.
- [[req:each.continuation-precedence]] A continuation tag whose `:` is immediately followed by `else` is a `{:else}` tag for [[ref:each.else-duplicate]], whatever follows `else`. So when both [[ref:each.else-duplicate]] and [[ref:each.continuation-invalid]] apply, the code is `block_duplicate_clause`: after `{:else}`, `{:elsewhere}`, `{:else foo}`, `{:else if c}` and `{:else` at the end of the source text are rejected with `block_duplicate_clause`, while `{:then}` is `expected_token`.

> NOTE: When [TS] is true and the text after `as` can be read as a type only in part (`{#each items as { b /* c */ = 1 }}`), the reference implementation reads the collection expression again after a failed attempt, but keeps the comments of that attempt and continues after the last of them. A comment inside or in place of the context therefore makes it reject valid each blocks with `expected_token`, and report `expected_token` where this clause requires `expected_pattern` (`{#each items as /* c */}`). Without TypeScript it conforms. This is a defect, corrected after the pinned version by sveltejs/svelte#19686 (commit a3bf48c1c). The corresponding tests are expected failures.

The defaults apply otherwise: for example, `as` not followed by white space (`{#each items as}`) is `expected_whitespace`, a missing `)` after the key expression or text after the key is `expected_token`, and an empty key `()` is `js_parse_error`.

## Static semantics {#sec-each-block-static-semantics}

### IsKeyedEachBlock ( block ) {#sec-iskeyedeachblock}

```algorithm
IsKeyedEachBlock(block)
1. If block has no key expression, return false.
2. If block has an index, and the key expression is an IdentifierReference whose name is the name of the index, return false.
3. Return true.
```

- [[req:each.keyed-determination]] An each block is **keyed** if and only if IsKeyedEachBlock(*block*) is true. An each block whose key expression is exactly its index (as in `{#each items as item, i (i)}`) is unkeyed and behaves as if it had no key expression, except that `animation_missing_key` is not reported for it ([[ref:animate.missing-key]]).

### Scope {#sec-each-block-scope}

- [[req:each.scope]] The collection expression and the else fragment are in the scope that encloses the each block. The context pattern, the index, the key expression and the body are in a new scope, child of the enclosing scope, in which the identifiers of the context pattern and the index are declared ([[ref:sec-scopes]]). Within it these declarations shadow bindings of the same names in enclosing scopes; outside it they are not visible.
- [[req:each.context-bindings]] Each identifier declared by the context pattern is an **each item binding**. In runes mode, an assignment or `bind:` directive (including `bind:this`) whose target is such an identifier is rejected with `each_item_invalid_assignment` ([[ref:scope.assign.each-item]]); assignments to members of it, and bindings to members of it, are allowed ([[ref:scope.assign.allowed]]).
- [[req:each.index-binding]] The index is a constant binding: an assignment to it is rejected with `constant_assignment` ([[ref:scope.assign.const]]), and a `bind:` directive whose target is the index is rejected with `constant_binding` ([[ref:scope.assign.binding-const]]), in runes mode and in legacy mode.

> NOTE: The reference implementation rejects `item = x` and `item++` but accepts a destructuring assignment whose target pattern contains an each item binding, as in `[item] = [x]`, and `for (item of xs)`. The check was added by sveltejs/svelte#10428 (commit 4fcd1cb1edab45b5240e5881335bf39976242ce9), in whose review a maintainer asked that reassignment be disallowed, and it tests only targets that are identifiers; the error documentation says that reassignment "is forbidden in runes mode", and a comment in the code generator states the same. This is a defect of the reference implementation; [[ref:scope.assign.each-item]] rejects it and the conformance test `each-item-destructuring-assignment` is an expected failure.

## Static semantics: early errors {#sec-each-block-early-errors}

- [[req:each.key-without-as]] It is a compile error with code `each_key_without_as` if the each block is keyed ([[ref:sec-iskeyedeachblock]]) and has no context.
- [[req:each.opening-whitespace]] It is a compile error with code `block_unexpected_character` if white space occurs between `{` and `#` in the opening tag of an each block. This applies in runes mode and in legacy mode. White space between `{` and `:` of the `{:else}` tag, and between `{` and `/` of the closing tag, is allowed.
- [[req:each.context-rune-name]] It is a compile error with code `state_invalid_placement` if the context is an identifier named `$state` or `$derived` ([[ref:sec-state-placement]]).

## Static semantics: warnings {#sec-each-block-warnings}

- [[req:each.bind-rest]] Emit a compile warning with code `bind_invalid_each_rest` for each `bind:` directive whose expression is an identifier, or a member expression whose innermost object is an identifier, that is declared by the context pattern of an enclosing each block inside a rest element (the rest identifier itself, as in `...rest`, or an identifier of a pattern nested in it, as in `...[third]`). Such a binding writes to the object or array created by the rest element, not to the item. In runes mode the identifier form is rejected earlier by [[ref:each.context-bindings]], so the warning is emitted for it only in legacy mode.

## Runtime semantics: client {#sec-each-block-runtime}

### EachCollectionToList ( value ) {#sec-eachcollectiontolist}

```algorithm
EachCollectionToList(value)
1. If IsArray(value) is true, return value.
2. If value is undefined or null, return a new empty Array.
3. Return ? Call(%Array.from%, %Array%, « value »).
```

[`Array.from`](https://tc39.es/ecma262/2025/#sec-array.from) uses the iterator of *value* if it has one, and otherwise treats *value* as array-like (an object without a `length` property, and a primitive other than a string, gives an empty array).

### EachItemKey ( block, value, index ) {#sec-eachitemkey}

```algorithm
EachItemKey(block, value, index)
1. If IsKeyedEachBlock(block) is false, return index.
2. Let env be a new environment in which the context pattern of block is bound to value (by destructuring) and the index of block, if any, is bound to index.
3. Return ? Evaluate(the key expression of block) in env.
```

### CreateEachBlock ( block, anchor ) {#sec-createeachblock}

An **each item** is a Record `{ [[Key]], [[Value]], [[Index]], [[Effect]] }` where `[[Value]]` and `[[Index]]` are sources.

```algorithm
CreateEachBlock(block, anchor)
1. Let items be a new empty List of each items.
2. Let fallback be empty.
3. Perform CreateEffect(block, a closure that performs the following steps when run):
   a. Let list be ? EachCollectionToList(? Evaluate(the collection expression of block)).
   b. Let length be the value of list's "length" property.
   c. Let keys be a new empty List.
   d. For each integer i from 0 to length - 1, do
      i. Let value be ! Get(list, ! ToString(i)).
      ii. Let key be ? EachItemKey(block, value, i).
      iii. If the component is compiled in development mode, then
         1. Let again be ? EachItemKey(block, value, i).
         2. If IsStrictlyEqual(key, again) is false, throw a runtime error with code each_key_volatile.
      iv. Append key to keys.
      v. If items contains an item whose [[Key]] is SameValueZero to key, then
         1. Perform Set(item.[[Value]], value) and Set(item.[[Index]], i).
         2. If item.[[Effect]] is paused because its outro transitions are running, perform ResumeEffect(item.[[Effect]]).
      vi. Else,
         1. Let item be the Record { [[Key]]: key, [[Value]]: CreateSource(value), [[Index]]: CreateSource(i), [[Effect]]: empty }.
         2. Set item.[[Effect]] to CreateEffect(branch, a closure that instantiates the body of block with the context pattern bound to Get(item.[[Value]]) and the index bound to Get(item.[[Index]])).
         3. Append item to items.
   e. If keys contains two elements k1 and k2 at different positions such that SameValueZero(k1, k2) is true, throw a runtime error with code each_key_duplicate.
   f. For each item of items whose [[Key]] is not SameValueZero to an element of keys, and that is not already paused, in the order of their effects in the [[Children]] of the block effect, do
      i. Perform PauseEffect(item.[[Effect]]). When its outro transitions have finished (immediately if there are none), remove item from items and perform DestroyEffect(item.[[Effect]]).
   g. Move DOM nodes so that, for the items whose keys are in keys, the content of the items appears before anchor in the order of keys, and reorder the effects of these items in the [[Children]] of the block effect in the same way.
   h. If length is 0 and block has an else fragment, then
      i. If fallback is empty, set fallback to CreateEffect(branch, a closure that instantiates the else fragment before anchor).
      ii. Else if fallback is paused, perform ResumeEffect(fallback).
   i. Else if fallback is not empty and not paused, then
      i. Perform PauseEffect(fallback). When its outro transitions have finished, perform DestroyEffect(fallback) and set fallback to empty.
   j. Return unused.
4. Return unused.
```

The context pattern is bound to the item's value as by a [BindingPattern](https://tc39.es/ecma262/2025/#prod-BindingPattern): each identifier it declares reads, when evaluated, the corresponding part of Get(item.`[[Value]]`), evaluating a default value only when the corresponding part is `undefined`. Two aspects differ on the client, where the parts are taken when an identifier is read, and are implementation-defined (Annex E): whether an element (or part) that a nested pattern cannot take apart, such as `null`, throws a `TypeError` when the body reads no identifier of that pattern, and what an array pattern does with a value that is not iterable. In runes mode, `[[Value]]` is a source with the equality of [[ref:sec-state-equality]], so a reused item is not updated when its new value is the same value.

Because the duplicate check (step 3.e) follows the loop, the keys of all elements, and in development mode the volatility checks of all elements, are computed before `each_key_duplicate` is thrown: when an earlier element has a duplicate key and a later element has a volatile key, development mode throws `each_key_volatile`. Whether the content of the items is instantiated before `each_key_duplicate` is thrown is implementation-defined (Annex E); the reference instantiates it.

#### Collections {#sec-each-block-collections}

- [[req:each.collection.array]] When the collection is an array (including a state proxy of an array), the elements are its elements at indices 0 to `length` - 1, in order.
- [[req:each.collection.nullish]] When the collection is `null` or `undefined`, the list is empty.
- [[req:each.collection.iterable]] When the collection is any other iterable (a `Set`, a `Map`, a string, the result of a generator, ...), the elements are the values produced by its iterator, in order. A string is iterated by code points.
- [[req:each.collection.array-like]] When the collection is a non-iterable object with a `length` property, the elements are its properties at indices 0 to `length` - 1 (`undefined` for missing ones).
- [[req:each.collection.other]] Any other value (a number, a boolean, a non-iterable object without `length`) gives an empty list, as `Array.from` does.

#### Rendering {#sec-each-block-rendering}

- [[req:each.render]] The content of an each block MUST be one instance of the body per element of the list, in list order, each with the context bound to the element and the index bound to its position.
- [[req:each.no-context]] An each block without a context renders the body once per element; only the index (if declared) is available to the body.
- [[req:each.fallback]] When the list is empty and the block has an else fragment, the content MUST be the else fragment. When the list becomes non-empty, the else fragment's content MUST be removed (after its outro transitions).
- [[req:each.fallback.resume-outro]] When the list becomes empty again while the content of the else fragment is still in the DOM because its outro transitions are running (step 3.h.ii of [[ref:sec-createeachblock]]), the outro MUST be aborted and that content kept: its DOM nodes are not recreated, and they stay in the block's place after the update.
- [[req:each.context-pattern]] When the context is a destructuring pattern, each declared identifier MUST evaluate to the corresponding part of the element, with default values applied to parts that are `undefined` and rest elements collecting the remaining properties or elements. A default value MAY refer to identifiers declared earlier in the same pattern, and a function in it MAY refer to any identifier of the pattern, including the one that it is the default value of.
- [[req:each.context-pattern.default-once]] A default value of the context pattern MUST be evaluated at most once for each element value bound to an item whose corresponding part is `undefined`, not each time an identifier is read in the body, as long as the signals that determine the part and those that the evaluation of the default value reads do not change. When one of them changes, the default value is evaluated again, at most once per change. The evaluations made by EachItemKey ([[ref:sec-eachitemkey]]) are not counted. In a legacy component, a mutation that invalidates the collection ([[ref:legacy.state.mutation]]) counts as a change of every element. This applies in development mode and in production mode, and on the server.
- [[req:each.context-pattern.tdz]] As for a BindingPattern, an identifier of the context pattern is not initialized before the part of the pattern that declares it: when the evaluation of a default value reads an identifier declared later in the same pattern (as `c` in `{ a, b = c, c }`) or the identifier that it is the default value of (as in `{ a = a }`), it MUST throw a ReferenceError during server rendering and, on the client, in development mode, both when the item is created and when it is updated. In production mode on the client the value of that default is implementation-defined (Annex E). A default value that is not evaluated has no effect.

> NOTE: The development-mode restriction is deliberate: the reference evaluates the identifiers eagerly, in order to detect such references, only in development mode.
- [[req:each.item.reactive]] The body of an item MUST reflect the current element of the list at the item's position: changes of the element itself (when the collection changes), and changes of deeply reactive state inside the element, update the content.
- [[req:each.bind-member]] A `bind:` directive whose expression is a member of the context (as in `bind:value={item.name}`), or a member of the collection accessed through the index (as in `bind:value={items[i].name}`), MUST write the bound value to that member of the element.

#### Keys {#sec-each-block-keys}

- [[req:each.key.equality]] Keys are compared with SameValueZero: `NaN` equals `NaN`, `+0` equals `-0`, and objects are equal only to themselves.
- [[req:each.key.duplicate]] When two elements of the list have equal keys, the block MUST throw a runtime error with code `each_key_duplicate`, both when the block is first rendered and when it is updated, in development mode and in production mode.
- [[req:each.key.volatile]] In development mode, when evaluating the key expression twice for the same element and index gives values that are not equal (IsStrictlyEqual), the block MUST throw a runtime error with code `each_key_volatile`. This includes a key that is `NaN` each time, although `NaN` is a usable key in production mode ([[ref:each.key.equality]]).

> NOTE: In production mode, what happens with a key expression that is not stable is not specified (Annex E).

#### Updates of keyed each blocks {#sec-each-block-keyed-updates}

When a keyed each block runs again with a new list:

- [[req:each.keyed.reuse]] An element whose key equals the key of an item currently rendered MUST reuse that item: its DOM nodes are kept (moved if necessary), not recreated.
- [[req:each.keyed.value-update]] When a reused item's element is a different value than before, the item's context MUST refer to the new value and its content MUST be updated accordingly.
- [[req:each.keyed.index]] The index of a reused item MUST be its new position.
- [[req:each.keyed.insert]] An element whose key does not equal the key of any rendered item MUST get a new item, whose content is created at the element's position.
- [[req:each.keyed.remove]] An item whose key is not among the keys of the new list MUST be removed, after its outro transitions ([[ref:sec-transitions]]).
- [[req:each.keyed.resume-outro]] When an element's key equals the key of a removed item whose content is still in the DOM because its outro transitions are running, the outro MUST be aborted and that item reused (its DOM nodes are kept).
- [[req:each.keyed.order]] After the update, the content of the items for the new list MUST appear in the DOM in list order.

> NOTE: An element with an `animate:` directive that is the only child of a keyed each block is animated from its previous position when the items are reordered ([[ref:sec-animate-directive]]); the placement rules for `animate:` (`animation_invalid_placement`, `animation_missing_key`) are specified there. Which DOM nodes are moved to achieve the order, and where the content of removed items that are still outroing sits relative to the other items, is implementation-defined (Annex E).

#### Updates of unkeyed each blocks {#sec-each-block-unkeyed-updates}

An unkeyed each block uses the index as the key ([[ref:sec-eachitemkey]]). Therefore:

- [[req:each.unkeyed.positional]] When an unkeyed each block runs again, the item at each position that existed before MUST keep its DOM nodes, and its context MUST refer to the new element at that position.
- [[req:each.unkeyed.grow]] When the list becomes longer, new items MUST be created for the new positions, after the existing items.
- [[req:each.unkeyed.shrink]] When the list becomes shorter, the items at the positions that no longer exist MUST be removed (after their outro transitions).
- [[req:each.unkeyed.resume-outro]] When the list becomes longer again while the item at a position that exists again is still in the DOM because its outro transitions are running, the outro of that item MUST be aborted and the item reused (its DOM nodes are kept, and its context refers to the new element at that position); the items at positions that still do not exist finish their outro.

#### Transitions {#sec-each-block-transitions}

- [[req:each.remove-transition]] The content of a removed item, and of an else fragment that is removed, MUST stay in the DOM until its outro transitions have finished ([[ref:sec-transitions]]).

> NOTE: When an each block is the only child of an element, the reference implementation removes all items at once by emptying that element when every remaining item is removed and none of them has outro transitions. This also removes the content of items that are still outroing from an earlier update. The comment on that fast path (in `pause_effects`) says that it applies when "we are removing all items, _and_ all outros finished synchronously", but items that are already outroing are not among the items it considers. This is a defect of the reference implementation; the conformance test `each-controlled-outro` is an expected failure. The same fast path also runs when the list becomes empty again while the else fragment is outroing: the reference empties the element, which removes the else fragment's nodes, and resumes the else fragment without them, so the element stays empty and the next non-empty list is not rendered either (conformance test `each-fallback-resume-outro-only-child`, also an expected failure). The same block followed by a sibling node behaves as specified.

> NOTE: When the list changes from one non-empty list to another while the content of the else fragment is outroing, the reference implementation removes that content at once: it pauses the else fragment again, finds no transitions because the fragment is already inert, and destroys it. This is a defect of the reference implementation; the conformance test `each-fallback-outro-list-changes` is an expected failure ([[ref:sec-annex-f-each-else-outro-again]]).

## Runtime semantics: server {#sec-each-block-server}

- [[req:each.server]] Server rendering MUST output, for each element of EachCollectionToList(*value*) in order, the HTML of the body with the context and index bound as in [[ref:each.render]]; if the list is empty and the block has an else fragment, the HTML of the else fragment.
- [[req:each.server.key]] Server rendering MUST NOT evaluate the key expression.

> NOTE: The reference server renderer converts the collection differently: a falsy value gives an empty list, a value whose `length` property is not `undefined` is indexed from 0 to `length` - 1, and any other value is passed to `Array.from`. This agrees with EachCollectionToList except in two cases. First, for an array-like whose `length` is not a non-negative integer Number (for example `2.5`, `-1`, `'0'` or `null`), the server does not apply ToLength: it renders an item for each integer index below the raw `length` (three items for `2.5`), and, because it tests `length !== 0`, it renders neither items nor the else fragment for `'0'`, `-1` or `null`, where the client renders the else fragment. Second, for values that have both a `length` property and an iterator, the server indexes by `length` instead of iterating; for a string containing code points outside the Basic Multilingual Plane it renders one item per UTF-16 code unit, so the server and the client disagree. The server conversion dates from sveltejs/svelte#8626 (Svelte 4, where the client used the same function); the Svelte 5 client has used `Array.from` for everything that is not an array since the rewrite (commit fe8a9ce31), and the documentation of each blocks says that values "are converted to arrays with `Array.from`" (sveltejs/svelte#17691, commit 7cdd8740c) without restricting this to the client. This is a defect of the reference implementation; the server modes of the conformance tests `each-collection-string-code-points`, `each-collection-length-and-iterator` and `each-collection-array-like-length` are expected failures.

## Runtime semantics: hydration {#sec-each-block-hydration}

- [[req:each.hydrate.mismatch]] When, during hydration, the server rendered the else fragment but the client list is not empty, or the server rendered items but the client list is empty, the implementation MUST remove the server-rendered content of the block and render the block as on the client, without throwing. This includes nodes that a `svelte:head` in that content rendered in `document.head`.
- [[req:each.hydrate.count]] When, during hydration, the server rendered *n* > 0 items and the client list has *m* > 0 elements with *m* ≠ *n*, the block MUST end up with the content of the *m* items in list order, without throwing. The content of an item at a position that both have is hydrated ([[ref:sec-hydration-repairs]]), and that of every other item is as if rendered by the client. When a render tag in an item that both have shows another snippet on the client than on the server, or a `svelte:element` in it has another tag, the result is implementation-defined (Annex E).

> NOTE: The reference implementation adopts the server-rendered items for the positions that both have; when it reaches the end of the server-rendered items it stops hydrating and creates the remaining items, and it removes server-rendered content after the last client item.

> NOTE: The reference implementation leaves the head content of the server's branch, or of the items that are removed, in `document.head`. This is a defect ([[ref:sec-annex-f-mismatch-hydrate-head]]).
