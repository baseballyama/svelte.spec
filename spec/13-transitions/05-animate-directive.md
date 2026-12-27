---
id: sec-animate-directive
title: The animate directive
---

## Syntax {#sec-animate-directive-syntax}

```grammar
AnimateDirective ::= "animate:" AnimateDirectiveName AnimateDirectiveModifier* AnimateDirectiveValue
AnimateDirectiveName ::= AnimateDirectiveNameChar*
AnimateDirectiveModifier ::= "|" AnimateDirectiveNameChar*
AnimateDirectiveNameChar ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=|]
AnimateDirectiveValue ::= _ "=" _ AttributeValue / !(_ ["'])
```

The **name**, **modifiers**, **value** and **parameters expression** of an animate directive are defined as for a transition directive ([[ref:sec-transition-directive-syntax]]), and its **function reference** is derived from its name as in [[ref:transition.name.member]].

- [[req:animate.syntax]] An implementation MUST accept every animate directive matched by `AnimateDirective` on a regular element or a `<svelte:element>`, subject to the early errors below. Modifiers are accepted and ignored.

## Static semantics: early errors {#sec-animate-directive-early-errors}

The **significant nodes** of a fragment are its nodes other than comments, `{@const}` tags ([[ref:sec-const-tag]]), declaration tags ([[ref:sec-declaration-tag]]), and text nodes whose text consists only of white space (code points that String.prototype.trim removes, including U+00A0 NO-BREAK SPACE, for example written as `&nbsp;`).

- [[req:animate.placement]] It is a compile error with code `animation_invalid_placement` if a regular element or a `<svelte:element>` with an animate directive is not a node of the body fragment or of the `{:else}` fragment of an each block, or if the body fragment of that each block has more than one significant node.
- [[req:animate.missing-key]] It is a compile error with code `animation_missing_key` if a regular element or a `<svelte:element>` with an animate directive is a node of the body fragment or of the `{:else}` fragment of an each block that has no key expression ([[ref:sec-each-block]]). A key expression that is the index of the block counts here, although the block is then not keyed ([[ref:each.keyed-determination]]) and nothing is animated.
- [[req:animate.duplicate]] It is a compile error with code `animation_duplicate` if a regular element or a `<svelte:element>` has more than one animate directive.
- [[req:animate.component]] It is a compile error with code `component_invalid_directive` if an animate directive is placed on a component.
- [[req:animate.name.missing]] It is a compile error with code `directive_missing_name` if the name of an animate directive is empty.
- [[req:animate.value.invalid]] It is a compile error with code `directive_invalid_value` if an animate directive has a value that is not a single expression chunk.
- [[req:animate.await]] It is a compile error with code `illegal_await_expression` if the parameters expression of an animate directive contains an `await` expression that is not inside a nested function (without the `experimental.async` compile option, or when the component is not in runes mode, the code is another one, as in [[ref:transition.await]]).

The rules are checked for each animate directive in source order, in the order listed: the placement rule first (with `animation_missing_key` checked before the count of significant nodes), then the rule against duplicates. For an element with two animate directives that is not correctly placed, the code is that of the placement error. An element in any position other than directly in a fragment of an each block, including inside another element or block within the body, is reported with `animation_invalid_placement`, whether or not the each block is keyed.

- [[req:animate.else-fallback]] An element with an animate directive in the `{:else}` fragment of a keyed each block whose body fragment has at most one significant node MUST be accepted. The directive has no effect at runtime: the `{:else}` fragment is never reordered.

> NOTE: The documentation describes the placement rule as "the only child of a keyed each block". The reference checks the number of significant nodes of the body fragment even when the element is in the `{:else}` fragment, so that an element there is accepted when the body has one significant node and rejected when it has two, independently of the `{:else}` fragment's other content. This specification follows the reference.

## Animation functions {#sec-animation-functions}

An animation function is called with the element, an object describing its old and new position, and the parameters, and returns a transition configuration ([[ref:sec-transition-configuration]]).

```ts
type AnimationFunction = (
	node: Element,
	animation: { from: DOMRect; to: DOMRect },
	params: any
) => TransitionConfig;
```

## Runtime semantics: client {#sec-animate-directive-runtime}

A keyed each block whose body has an element with an animate directive is **animated**. Each item of an animated each block has an **animation record** with the item's element, a rectangle **from**, and the transition run of its current animation, or empty.

When an animated each block updates its items ([[ref:sec-createeachblock]]), it performs AnimateEachUpdate in addition to the reconciliation of the each block.

### AnimateEachUpdate ( block, newItems ) {#sec-animateeachupdate}

```algorithm
AnimateEachUpdate(block, newItems)
1. Let moving be a new empty List.
2. Before the DOM is changed, for each item i of newItems that existed before this update and whose content is in the document, do
   a. Set the from rectangle of i's animation record to the result of calling getBoundingClientRect() on its element.
   b. Append i to moving.
3. For each item i of moving whose removal had started and that is selected again by this update, unfix it ([[ref:animate.unfix]]) and remove i from moving.
4. Create the new items of block and move the existing items to their new positions.
5. For each item i that is removed by this update, set the from rectangle of i's animation record to the result of calling getBoundingClientRect() on its element, and read the computed `position`, `width` and `height` of its element. When this has been done for all such items, set the inline position, width and height of each of them, and then apply the translation to each of them ([[ref:sec-animate-fix]]).
6. Remove the items that are removed by this update (performing PauseTransitions for them, [[ref:sec-outros]]).
7. In a microtask after the DOM has been updated (which Flush drains, [[ref:sec-flush]]), for each item i of moving, perform ApplyAnimation(i's animation record).
```

Step 5 measures the removed items after step 4 has inserted the new items and moved the existing ones, so their from rectangles, and the translation applied when they are fixed, reflect that layout.

### ApplyAnimation ( record ) {#sec-applyanimation}

```algorithm
ApplyAnimation(record)
1. If record has a running animation run, perform AbortRun of it ([[ref:sec-abortrun]]).
2. Let to be the result of calling getBoundingClientRect() on record's element.
3. If from.left, from.right, from.top and from.bottom are respectively equal to to.left, to.right, to.top and to.bottom, return.
4. Let fn be ? Evaluate(the function reference of the animate directive).
5. If the directive has a parameters expression, let params be ? Evaluate(it); otherwise let params be undefined.
6. Let config be ? Call(fn, undefined, « element, { from, to }, params »).
7. Set record's animation run to RunTransition(element, config, empty, 1, a closure that does nothing, a closure that performs AbortRun of that run and sets it to empty).
```

- [[req:animate.run]] When the items of an animated each block are reordered, the animation function MUST be called, after the DOM has been updated and before the `flushSync()` that performed the update returns, for each item that existed before the update, is still present, and whose element's bounding client rectangle changed; its second argument has a `from` property with the rectangle measured before the update and a `to` property with the rectangle measured after it.
- [[req:animate.run.unchanged]] The animation function MUST NOT be called for an item whose rectangle did not change, nor for an item that is added by the update or removed by it.
- [[req:animate.run.resumed]] The animation function MUST NOT be called for an item whose removal had started and that is selected again by the update, even when its rectangle changes.
- [[req:animate.params]] The third argument of the animation function MUST be the value of the parameters expression, evaluated when the animation starts, or `undefined` if the directive has no value.
- [[req:animate.play]] The configuration returned by the animation function MUST be played as an intro run that does not replace another run ([[ref:sec-runtransition]]): progress goes from 0 to 1 over `duration` milliseconds after `delay`, `css` and `tick` behave as for transitions, and when the run finishes the styles applied by it are removed.
- [[req:animate.no-events]] An animation MUST NOT dispatch transition events.
- [[req:animate.abort]] When an item is animated again while its previous animation is running, the previous animation MUST be aborted before the new rectangle is measured.

### Fixing removed items {#sec-animate-fix}

While a removed item of an animated each block plays its outro transitions, it is taken out of the layout so that the remaining items can move into their new positions:

- [[req:animate.fix]] When an item of an animated each block is removed, `getAnimations()` called on its element ([Web Animations, `getAnimations()`](https://drafts.csswg.org/web-animations-1/#dom-animatable-getanimations)) returns an empty list, and the computed `position` of its element is neither `absolute` nor `fixed`, the element's inline `position` MUST be set to `absolute` and its inline `width` and `height` to the `width` and `height` of its computed style read before any item removed by the same update was changed; then, if the `left` or the `top` of its bounding client rectangle differs from that of its from rectangle, the transform `translate(dx px, dy px)`, where *dx* is from.left − to.left and *dy* is from.top − to.top for its new rectangle *to*, read when every item removed by the update has been taken out of the layout, MUST be appended (after a space) to its inline `transform`, or become it when it is empty.
- [[req:animate.fix.positioned]] When the computed `position` of the element of a removed item is `absolute` or `fixed`, its inline `position`, `width`, `height` and `transform` MUST be left unchanged.
- [[req:animate.unfix]] When an item whose position was fixed at its last removal ([[ref:animate.fix]]) is selected again while it is being removed, the inline `position`, `width`, `height` and `transform` of its element MUST be restored to the values that they had before that removal. When its position was not fixed at that removal, they MUST be left unchanged, also when it was fixed at an earlier one.

> NOTE: `getAnimations()` returns more than the running animations of the transition directives: a finished animation that still applies its styles (`fill: 'forwards'`), an animation started by user code, and a CSS transition or CSS animation of the element are returned too, so [[ref:animate.fix]] does not apply to the item. Whether an item to which it does not apply for this reason is taken out of the layout is implementation-defined (Annex E); the reference leaves it in the layout.

## Runtime semantics: server {#sec-animate-directive-server}

Server rendering ignores animate directives ([[ref:transition.server]]).
