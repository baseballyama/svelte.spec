---
id: sec-each-placeholder
title: The `{#each}` block (placeholder)
placeholder: true
---

## Syntax {#sec-each-placeholder-syntax}

```grammar
EachBlock ::= EachBlockOpen Fragment EachBlockElse? EachBlockClose
EachBlockOpen ::= "{" _ "#each" __ @Expression __ "as" __ @Pattern
    EachBlockIndex? _ "}"
EachBlockIndex ::= _ "," _ Identifier
EachBlockElse ::= "{" _ ":else" _ "}" Fragment
EachBlockClose ::= "{" _ "/each" _ "}"
```

Nonterminals such as [[ref:sec-grammar-notation]] are defined in other chapters; `Identifier` links there.

## Static semantics: early errors {#sec-each-placeholder-early-errors}

- [[req:each.placeholder.key-without-as]] It is a compile error with code `each_key_without_as` if the block has a key but no `as` clause.

## Runtime semantics: client {#sec-each-placeholder-runtime}

- [[req:each.placeholder.reuse]] When the key of an item is equal (SameValueZero) to the key of an item in the previous iteration, the existing item block MUST be reused.

### EvaluateEachBlock ( block, anchor ) {#sec-evaluateeachblock}

```algorithm
EvaluateEachBlock(block, anchor)
1. Let collection be ? Evaluate(block.expression).
2. If collection is null or undefined, then
   a. Set collection to a new empty List.
3. For each element item of collection, do
   a. Let key be the result of evaluating `block.key` with item.
   b. Perform RenderItem(item, key). See [[ref:each.placeholder.reuse]].
4. Return unused.
```

### RenderItem ( item, key ) {#sec-renderitem}

```algorithm
RenderItem(item, key)
1. Assert: key is not undefined.
2. Return EvaluateEachBlock(item, key).
```

> EXAMPLE 1
>
> ```svelte
> <script>
> 	let items = $state([{ id: 1, name: 'a' }]);
> </script>
>
> {#each items as item (item.id)}
> 	<p class="item">{item.name} &lt; {'{'}</p>
> {:else}
> 	<p>empty</p>
> {/each}
>
> <style>
> 	p { color: red; }
> </style>
> ```

```js
const obj = { a: '<b>' };
```

```ts
type T = { x: number } & Record<string, unknown>;
```

```css
.a > .b { color: red; }
```

```html
<div class="x">{not svelte}</div>
```

> NOTE: An unknown reference renders in red: [[ref:sec-does-not-exist]].
