# Facet checklist: 09-control-flow

One section per requirement of `spec/09-control-flow`. Each line is a facet (positive, boundary, negative, mode, interaction, dynamic update, algorithm step) followed by the tests that cover it, or `n/a` with the reason. Test names are directories of this folder. Tests marked (EF) are expected failures of the reference implementation (see `tests/adapters/reference.expected-failures.json`); (EF server) means only the server mode is.

Mode conventions: runtime tests run in client, server and hydrate unless restricted (the restriction is stated in the test's description); a component without runes syntax and without `runes` is compiled in legacy mode. Compile kinds compile for the client only, so server and hydrate are n/a for every syntax error, early error and warning. Parsing does not depend on the mode except for the white space rules (`*.opening-whitespace`), so a syntax error is tested once, in the default mode, unless noted; `block-syntax-forms-legacy` checks acceptance of every form in legacy mode. Development mode changes the client runtime of this chapter only where a requirement says so (`each.key.volatile`, `each.context-pattern.tdz`); the `*-dev-mode` tests check that the other runtime requirements hold in development mode too.

## Blocks ([[sec-blocks]])

### block.unknown-type
- positive (unknown name): block-unknown-type
- boundary, white space after `#`: block-unknown-type-space-after-hash
- boundary, wrong case (`{#If}`): block-unknown-type-uppercase
- near miss (every valid name accepted): if-syntax-forms, each-syntax-forms, await-syntax-forms, key-syntax-forms

### block.continuation-placement
- top level: block-continuation-top-level
- inside element / component / key / snippet: block-continuation-inside-element, block-continuation-inside-component, block-continuation-inside-key, block-continuation-inside-snippet
- `{:else if}` inside an element in an if block: if-elseif-inside-element
- near miss (continuation directly in if/each/await): if-syntax-forms, each-syntax-forms, await-syntax-forms

### block.close-unexpected
- top level / inside element / inside component: block-close-top-level, block-close-inside-element, block-close-inside-component

### block.close-mismatch
- every pair of mismatched names: block-close-mismatch-if-each, block-close-mismatch-each-if, block-close-mismatch-await, block-close-mismatch-key
- name with suffix, white space after `/`, wrong case: block-close-name-suffix, block-close-space-after-slash, block-close-mismatch-uppercase
- near miss (white space before `}` and after `{`): if-syntax-forms, key-syntax-forms

### block.unclosed
- each block kind: block-unclosed-if, block-unclosed-each, block-unclosed-await, block-unclosed-key
- after a continuation: block-unclosed-if-else
- innermost is an element inside a block (element_unclosed): block-unclosed-inner-element

### block.expression
- missing expression: block-expression-missing
- trailing tokens: block-expression-trailing-tokens
- empty each key: each-key-empty

### block.eof-in-tag
- after `{#`, in opening tag, after `then`, in closing tag: block-eof-after-hash, block-eof-in-opening-tag, block-eof-after-then, block-eof-in-closing-tag
- inside a pattern (each, await) and inside a string of a pattern: block-eof-in-pattern-each, block-eof-in-pattern-await, block-eof-in-pattern-string, block-eof-in-pattern-await-string
- inside a template literal of a pattern: block-eof-in-pattern-template

### block.invalid-placement
- quoted attribute, unquoted attribute, textarea: block-invalid-placement-attribute, block-invalid-placement-unquoted-attribute, block-invalid-placement-textarea

### block.empty
- each clause fragment kind: block-empty-if, block-empty-else, block-empty-elseif, block-empty-each, block-empty-each-else, block-empty-key, block-empty-await-pending, block-empty-await-then, block-empty-await-catch, block-empty-snippet
- several in one component: block-empty-multiple
- boundary: newlines only, U+00A0: block-empty-if-newlines, block-empty-nbsp
- must not trigger: no nodes, character reference: block-empty-no-content, block-empty-char-reference
- suppression: block-empty-svelte-ignore
- legacy mode: block-empty-legacy

### Runtime semantics: branches ([[sec-updatebranchslot]])
Not a requirement; each step is observable through the requirements of the blocks: step 2 (resume an outroing branch) if.update.resume-outro, key.resume-outro; step 3 (create) if.update.switch, key.change; step 4 (pause and destroy others after outro) if-switch-outro, key-transition.

## If block ([[sec-if-block]])

### if.syntax
- every accepted form, runes: if-syntax-forms; legacy: block-syntax-forms-legacy
- rejections with default codes: if-missing-whitespace, if-missing-whitespace-name-suffix, if-elseif-missing-whitespace

### if.elseif-spelling
- `{:elseif}`: if-elseif-misspelled

### if.else-duplicate
- second else, else-if after else, else after else-if chain: if-else-duplicate, if-elseif-after-else, if-else-duplicate-after-elseif

### if.continuation-invalid
- `{:then}` in if: if-continuation-then
- text after else, `{:elsewhere}`: if-else-trailing, if-elsewhere
- `if(` without white space: if-elseif-missing-whitespace

### if.opening-whitespace
- runes, before `#if` and before `:else if`: if-opening-whitespace-runes, if-elseif-opening-whitespace-runes
- runes near miss (before `:else` and `/if`): if-syntax-forms
- legacy accepted: if-opening-whitespace-legacy, block-syntax-forms-legacy

### if.select
- first truthy branch, else, nothing: if-chain-selection
- else-if chain without else: if-elseif-without-else
- constant tests (client, server, hydrate): if-static-tests
- dev mode: if-dev-mode; legacy mode: if-legacy-mode; experimental.async (incl. `await` in the test): if-async-mode
- nested in each in if: if-nested-blocks; in keyed each: if-in-keyed-each
- inside snippet, component children, svelte:element, svelte:boundary, key block: if-inside-constructs
- test throws (error path): if-test-throws
- dependencies read after short-circuit / through a derived: if-short-circuit-dependency, if-derived-test-dependencies

### if.truthiness
- every falsy primitive and truthy objects (incl. `[]`, functions, `0n`, `'0'`): if-truthiness
- dynamic: switching among falsy values keeps else, among truthy values keeps branch: if-falsy-values-keep-else

### if.test-order
- order and short-circuit, client and server: if-test-evaluation-order
- on update: if-test-reevaluation
- legacy mode (logged evaluation order on mount and on updates, and on the server): if-legacy-mode

### if.test-reevaluation
- changed signal re-evaluates, unchanged may be reused (only the required part asserted): if-test-reevaluation
- signal read inside `untrack`: if-test-untracked-read
- newly reached test: if-short-circuit-dependency, if-derived-test-dependencies

### if.update.same-branch
- same branch kept, content updated: if-same-branch-kept
- truthy value to another truthy value, falsy to falsy: if-falsy-values-keep-else
- dev / legacy / async: if-dev-mode, if-legacy-mode, if-async-mode
- nested blocks keep the outer branch: if-nested-blocks
- branch state removed together with the branch: if-dependency-removed-with-branch

### if.update.switch
- removal and fresh content on return: if-switch-recreates
- else-if chain to nothing: if-elseif-without-else
- with outro transitions (old stays until outro ends): if-switch-outro
- nested content removed with the branch and recreated from current state: if-nested-blocks
- inside keyed each / snippet / component / svelte:element / boundary / key: if-in-keyed-each, if-inside-constructs
- inside a component of an each item whose value becomes null: each-item-component-if
- dev / legacy / async: if-dev-mode, if-legacy-mode, if-async-mode

### if.update.resume-outro
- single branch: if-outro-aborted
- else-if chain, back to the outroing branch; the branch selected in between is created and stays during its own outro: if-resume-outro-chain

### if.elseif.local-transitions
- else-if branch outro plays when an earlier test becomes truthy, and its intro plays when it is selected again; nested if in else plays neither outro nor intro: if-elseif-local-transition

### if.server
- chain: if-chain-selection; constants: if-static-tests; dev / legacy / async: if-dev-mode, if-legacy-mode, if-async-mode
- test order on the server: if-test-evaluation-order

### if.hydrate.mismatch
- branch vs else: if-hydration-mismatch
- other else-if branch; branch vs nothing; nothing vs branch: if-hydration-mismatch-elseif

## Each block ([[sec-each-block]])

### each.syntax
- every accepted form, runes / TypeScript / legacy: each-syntax-forms, each-syntax-typescript, block-syntax-forms-legacy
- default-code rejections: each-as-glued, each-as-without-pattern, each-missing-whitespace, each-index-pattern, each-key-trailing, each-key-unclosed
- call after collection is not a key: each-call-expression-not-key

### each.pattern
- reserved word, not a pattern, unclosed bracket: each-context-reserved-word, each-invalid-pattern, block-eof-in-pattern-each
- invalid destructuring (js_parse_error): each-context-reserved-word-in-array, each-context-reserved-word-in-object, each-context-rest-not-last
- brackets that do not match (expected_token), `{ ]` and `[ }`: each-pattern-mismatched-brace, each-pattern-mismatched-bracket

### each.index-identifier
- missing, not an identifier, reserved word: each-index-missing, each-index-not-identifier, each-index-reserved-word

### each.else-duplicate
- adjacent and with content: each-else-duplicate, each-else-duplicate-separated

### each.continuation-invalid
- `{:else if}`, `{:then}`: each-continuation-elseif, each-continuation-then

### each.keyed-determination
- key is index (plain, parenthesized, no as): each-key-is-index-unkeyed, each-key-is-index-parenthesized, each-key-is-index-without-as
- near miss (expression of the index is keyed): each-key-without-as-index-expression
- runtime: index key behaves unkeyed (no duplicate error for equal elements): each-key-is-index-unkeyed, each-key-duplicate-unkeyed-ok

### each.scope
- shadowing, collection and else in outer scope, key sees context and index, nested: each-scope
- else fragment assigns the outer binding: each-fallback-outer-scope

### each.context-bindings
- assignment, update, bind:value, bind:this, destructured, rest: each-item-assignment, each-item-update, each-item-bind, each-item-bind-this, each-item-destructured-assignment, each-item-bind-rest
- destructuring assignment (EF): each-item-destructuring-assignment
- members allowed: each-item-member-assignment
- legacy allowed: each-item-assignment-legacy

### each.index-binding
- runes: each-index-assignment, each-index-bind; legacy: each-index-assignment-legacy, each-index-bind-legacy

### each.key-without-as
- runes and legacy: each-key-without-as, each-key-without-as-legacy, each-key-without-as-index-expression
- near miss (index key without as): each-key-is-index-without-as

### each.opening-whitespace
- runes and legacy: each-opening-whitespace-runes, each-opening-whitespace-legacy
- near miss (before `:else` and `/each`): each-else-opening-whitespace, each-syntax-forms

### each.context-rune-name
- `$state`, `$derived` (runes) and `$state` (legacy): each-context-state-rune-name, each-context-derived-rune-name, each-context-rune-name-legacy
- near miss: each-context-rune-name-near-miss

### each.bind-rest
- member of object rest / array rest: each-bind-rest-object, each-bind-rest-array
- identifier form and nested pattern in rest (legacy): each-bind-rest-identifier-legacy; member form (legacy): each-bind-rest-member-legacy
- member of identifier nested in a rest (runes): each-bind-rest-nested-member
- must not trigger: each-bind-destructured-non-rest, each-bind-rest-other-block-ok

### each.collection.array
- array and proxy array: each-collection-array-like
- proxy mutations (push, pop, splice, length): each-collection-proxy-mutations
- changing kinds of collection: each-collection-dynamic-kinds

### each.collection.nullish
- null, undefined: each-collection-empty-values
- dynamic toggling between undefined, null, `[]`: each-fallback-nullish-toggle

### each.collection.iterable
- Set, Map, generator, custom iterable, string: each-collection-array-like
- string code points (EF server): each-collection-string-code-points
- iterable with length (EF server): each-collection-length-and-iterator
- dynamic change among kinds and regenerated generator: each-collection-dynamic-kinds

### each.collection.array-like
- holes are undefined: each-collection-array-like
- unusual lengths (EF server): each-collection-array-like-length
- dynamic: each-collection-dynamic-kinds

### each.collection.other
- number, boolean, `{}`, `''`, `0`, `false`, `{ length: 0 }`: each-collection-empty-values

### each.render
- order, context, index: each-collection-array-like
- 1000 elements: each-large-list
- dev / legacy / async (incl. `await` in the collection): each-dev-mode, each-legacy-mode, each-async-mode
- inside snippet, component children, svelte:element, svelte:boundary, key: each-inside-constructs

### each.no-context
- with and without index, update: each-without-context
- legacy: block-syntax-forms-legacy (acceptance only); runtime n/a: no mode-specific behavior

### each.fallback
- empty and toggle: each-fallback-toggle, each-collection-empty-values
- outro of else fragment: each-fallback-outro
- nullish toggles keep the else nodes: each-fallback-nullish-toggle
- emptied by mutation: each-collection-proxy-mutations
- dev / legacy: each-dev-mode, each-legacy-mode
- scope of the else fragment: each-fallback-outer-scope

### each.fallback.resume-outro
- list empty again while the else fragment outros, block followed by a sibling: each-fallback-resume-outro
- same, block is the only child of its parent, then non-empty again (EF candidate): each-fallback-resume-outro-only-child
- server, hydrate: n/a for the outro itself (no transitions on the server); the tests run in all modes for the initial render

### each.context-pattern
- object, array, defaults, rest: each-destructuring
- default refers to earlier identifier: each-destructuring-default-earlier
- computed keys, used in the key expression: each-keyed-computed-destructuring-key
- functions in default values that refer to later identifiers or to their own: `each-destructuring-default-closure`, `each-destructuring-default-recursive` (expected failures, Annex F)

### each.context-pattern.default-once
- prod and dev, initial render: each-default-evaluated-once, each-default-evaluated-once-dev
- updates (unrelated state: not again; replaced element and unkeyed reverse: once per new value), prod and dev: each-default-evaluated-once-updates, each-default-evaluated-once-updates-dev
- server: each-default-evaluated-once (server mode)
- default value that reads state: `each-default-state-change`; nested pattern: `each-context-nested-default-once` (expected failure, Annex F)

### each.context-pattern.tdz
- not evaluated: each-destructuring-default-forward-unevaluated
- dev client throws, runes and legacy: each-destructuring-default-tdz-dev, each-destructuring-default-tdz-dev-legacy
- prod client: n/a, implementation-defined (Annex E)
- server throws, runes and legacy (render() called from a module test): each-destructuring-default-tdz-server
- development mode, not evaluated: `each-destructuring-default-forward-unevaluated-dev`; own identifier: `each-destructuring-default-self-dev`; on an update: `each-destructuring-default-tdz-update-dev` (expected failures, Annex F)

### each.item.reactive
- deep mutation, replacement, keyed: each-item-reactivity
- mutation through collection[index], context, accessor: each-item-mutation-forms
- index-based updates after unshift: each-index-after-unshift
- nested each in unkeyed items after removal: each-nested-unkeyed-delete
- component with if block in item: each-item-component-if
- html tag and snippet content of items: each-keyed-html-and-render-move
- legacy: each-legacy-mode
- legacy mode, element taken apart with an array pattern: `each-array-pattern-mutation-legacy` (expected failure, Annex F)

### each.bind-member
- bind:value to item member and to collection[index] member: each-bind-item-member
- bind:this to collection[index] member: each-bind-this-member

### each.key.equality
- NaN, +0/-0 reuse: each-key-samevaluezero
- object identity: each-key-object-identity
- unusual key values (symbol, function, null, undefined, bigint, boolean, empty / non-ASCII strings): each-key-unusual-values
- equality used for duplicates (NaN, -0): each-key-duplicate-nan-zero, each-key-duplicate-signed-zero

### each.key.duplicate
- mount prod (client, hydrate), mount dev (client), hydrate dev: each-key-duplicate-mount, each-key-duplicate-mount-dev, each-key-duplicate-hydrate-dev
- update prod and dev: each-key-duplicate-update, each-key-duplicate-update-dev
- NaN and signed zero duplicates: each-key-duplicate-nan-zero, each-key-duplicate-signed-zero
- volatile checked first in dev: each-key-volatile-before-duplicate
- must not trigger (unkeyed, index key, distinct computed key): each-key-duplicate-unkeyed-ok
- server: n/a, keys are not evaluated on the server (each.server.key)

### each.key.volatile
- array key, NaN key: each-key-volatile, each-key-nan-volatile
- becomes volatile on update: each-key-volatile-update
- before duplicate: each-key-volatile-before-duplicate
- must not trigger (stable object, string, number keys; after reorder): each-key-stable-dev-ok
- prod: n/a, implementation-defined (Annex E)

### each.keyed.reuse
- reorder, insert/remove, value replace: each-keyed-reorder, each-keyed-insert-remove, each-keyed-value-update
- items containing await blocks keep their nodes and pending/then content when an item is inserted before them: await-in-each
- unshift, shift, push, swap, rotate, clear, refill: each-keyed-edits
- permutation sequence: each-keyed-permutations
- nested keyed blocks: each-keyed-nested
- 1000 items: each-large-list
- object identity keys, unusual keys: each-key-object-identity, each-key-unusual-values
- after hydration: each-hydrate-then-update
- dev / legacy / async: each-dev-mode, each-legacy-mode, each-async-mode
- await blocks inside items: await-in-each

### each.keyed.value-update
- new object with same key: each-keyed-value-update
- computed destructuring key, element replaced by a new object with the same key: each-keyed-computed-destructuring-key
- computed destructuring: each-keyed-computed-destructuring-key

### each.keyed.index
- after reverse / shuffle: each-keyed-reorder
- after unshift: each-index-after-unshift, each-keyed-edits
- in event handlers: each-keyed-index-in-handler
- dev / legacy: each-dev-mode, each-legacy-mode

### each.keyed.insert
- middle, start, end, from empty: each-keyed-insert-remove, each-keyed-edits
- element whose key changed (old item removed, new created): each-keyed-key-change, each-keyed-dynamic-key-expression
- nested, inside constructs, after hydration, legacy, async: each-keyed-nested, each-inside-constructs, each-hydrate-then-update, each-legacy-mode, each-async-mode

### each.keyed.remove
- first, middle, all: each-keyed-insert-remove, each-keyed-edits
- with outro: each-remove-transition
- every key changes: each-keyed-dynamic-key-expression
- 1000 → 500: each-large-list

### each.keyed.resume-outro
- one item: each-keyed-resume-outro
- all items, back in another order: each-keyed-resume-all-reordered

### each.keyed.order
- reverse, shuffle, permutations, rotate: each-keyed-reorder, each-keyed-permutations, each-keyed-edits
- items with several nodes, nested blocks, html tags and snippets: each-keyed-item-blocks-move, each-keyed-html-and-render-move, if-in-keyed-each
- nested keyed: each-keyed-nested
- resumed items: each-keyed-resume-all-reordered
- dev / legacy / async: each-dev-mode, each-legacy-mode, each-async-mode

### each.unkeyed.positional
- reverse, shift: each-unkeyed-positional
- handlers see current index: each-index-in-handler
- removal of first element with nested blocks: each-nested-unkeyed-delete
- after hydration: each-hydrate-then-update
- dev / legacy: each-dev-mode, each-legacy-mode

### each.unkeyed.grow
- push: each-unkeyed-positional, each-collection-proxy-mutations
- from empty: each-index-in-handler
- dev / legacy: each-legacy-mode

### each.unkeyed.shrink
- shift, pop, splice, length = 0: each-unkeyed-positional, each-collection-proxy-mutations
- dev: each-dev-mode

### each.unkeyed.resume-outro
- grow while items outro: each-unkeyed-resume-outro
- resumed item gets a different element value: each-unkeyed-resume-outro-new-value

### each.remove-transition
- keyed item and else fragment: each-remove-transition, each-fallback-outro
- unkeyed items: each-unkeyed-resume-outro
- only child, earlier outro (EF): each-controlled-outro

### each.server
- arrays, iterables, array-likes (EF server for some): each-collection-array-like, each-collection-array-like-length, each-collection-length-and-iterator, each-collection-string-code-points
- dev / legacy / async: each-dev-mode, each-legacy-mode, each-async-mode
- 1000 items: each-large-list

### each.server.key
- key function not called on the server: each-key-not-evaluated-on-server

### each.hydrate.mismatch
- server empty / client items: each-hydration-mismatch
- server items / client empty, with and without else: each-hydration-mismatch-empty-client

### each.hydrate.count
- more and fewer, keyed and unkeyed: each-hydration-count
- keyed, other order and other items: each-hydration-keyed-mismatch

## Key block ([[sec-key-block]])

### key.syntax
- accepted forms, runes and legacy: key-syntax-forms, block-syntax-forms-legacy
- rejections: key-missing-expression, key-missing-whitespace

### key.no-continuation
- `{:else}` in key: block-continuation-inside-key

### key.opening-whitespace
- runes, legacy: key-opening-whitespace-runes, key-opening-whitespace-legacy, block-syntax-forms-legacy

### key.initial
- with component: key-recreate
- dev / async, after hydration: key-dev-mode, key-async-mode, key-hydrate-then-change
- inside snippet, component, svelte:element, boundary, if: key-inside-constructs

### key.change
- recreate elements and components, teardown before new effects: key-recreate, key-dev-mode
- distinct falsy keys: key-distinct-falsy-values
- object key replaced (runes): key-runes-object
- member expression key: key-member-expression
- inside keyed each: key-in-each
- legacy primitive: key-legacy-primitive; async with `await` in the key: key-async-mode
- key expression throws (error path): key-key-throws
- local transitions play on change: key-local-transition

### key.equality
- NaN, signed zero: key-same-value, key-signed-zero
- distinct falsy values: key-distinct-falsy-values
- object identity: key-runes-object

### key.same
- unchanged key, other state changes: key-recreate, key-same-value, key-member-expression
- same object mutated / new object with same symbol: key-runes-object
- reordered each items keep their key block content: key-in-each
- legacy primitive reassigned: key-legacy-primitive

### key.legacy-object
- object mutated / reassigned, function, primitive: key-legacy-object
- primitive string reassigned: key-legacy-primitive

### key.resume-outro
- back to earlier key while outroing: key-resume-outro

### key.transition
- new content inserted after old, intro plays: key-transition
- local transitions inside an if block (no intro when the if block adds the key block, clock advanced): key-local-transition

### key.server
- content rendered, dev, legacy, async: key-recreate, key-dev-mode, key-legacy-primitive, key-async-mode

### key.server.no-evaluation
- key function not called: key-server-no-evaluation

## Await block ([[sec-await-block]])

### await.syntax
- every form, runes and legacy: await-syntax-forms, block-syntax-forms-legacy
- rejections: await-missing-whitespace, await-then-glued, await-inline-then-glued, await-inline-then-trailing

### await.pattern
- reserved words, empty patterns, invalid patterns, unclosed bracket: await-then-reserved-word, await-catch-reserved-word, await-then-empty-pattern, await-catch-empty-pattern, await-then-invalid-pattern, await-inline-then-invalid-pattern, block-eof-in-pattern-await
- brackets that do not match (expected_token), opening tag, then and catch continuation: await-then-pattern-mismatched-brace, await-then-pattern-mismatched-bracket, await-catch-pattern-mismatched-brace
- invalid destructuring (js_parse_error): await-then-pattern-reserved-in-object, await-then-pattern-literal-element, await-catch-pattern-rest-not-last

### await.clause-duplicate
- then / catch, inline and continuation: await-then-duplicate, await-then-duplicate-continuation, await-catch-duplicate, await-catch-duplicate-inline

### await.continuation-invalid
- `{:else}`, `{:else if}`, unknown: await-continuation-else, await-continuation-elseif, await-continuation-unknown
- else meant for an enclosing if: if-else-inside-await

### await.opening-whitespace
- runes errors: await-opening-whitespace-runes, await-then-whitespace-runes, await-catch-whitespace-runes
- near miss without pattern: await-then-no-value-whitespace-runes
- long white space (EF): await-then-whitespace-long
- legacy: await-opening-whitespace-legacy, block-syntax-forms-legacy

### await.value-binding
- assignment to value / error, bind to value / error, destructured identifier: await-value-assignment, await-error-assignment, await-value-bind, await-error-bind, await-value-destructured-assignment
- legacy: await-value-assignment-legacy
- members allowed: await-value-member-binding

### await.thenable
- custom thenable: await-thenable
- non-callable then: await-non-thenable, await-non-thenable-changes
- then called once per evaluation, same thenable: await-then-called-per-evaluation
- then getter throws (error path): await-then-getter-throws

### await.non-thenable
- number, object with non-callable then, null, without then clause: await-non-thenable
- dynamic changes among undefined, number, null, object: await-non-thenable-changes
- legacy / async: await-legacy-mode, await-async-mode

### await.pending
- initial and on change: await-fulfil, await-pending-on-change
- at latest after the next flush: await-pending-after-flush
- switching to a pending promise: await-switch-settled-promises
- dev / legacy / async: await-dev-mode, await-legacy-mode, await-async-mode
- async with an `await` expression in the block expression (the run's promise is the thenable, async.expr.await-block): await-expression-with-await-async
- inside each, nested await, other constructs: await-in-each, await-nested, await-inside-constructs

### await.fulfilled
- without explicit flush: await-fulfil
- immediate and delayed, switched: await-immediate-settled-switch, await-switch-settled-promises
- state written before fulfilment visible: await-state-set-before-settle
- component in then branch: await-then-component-destroyed
- dev / legacy / async; inside each / nested / constructs: await-dev-mode, await-legacy-mode, await-async-mode, await-in-each, await-nested, await-inside-constructs

### await.rejected
- basic: await-reject
- immediate and delayed: await-immediate-settled-switch
- already rejected: await-switch-settled-promises
- dev / legacy: await-dev-mode, await-legacy-mode
- synchronous rejection: await-sync-reject-thenable

### await.rejected-without-catch
- boundary handles it: await-reject-without-catch
- block created for an already rejected promise: await-mount-later-rejected
- must not trigger for a stale promise: await-latest-only-rejection

### await.sync-settle
- synchronous fulfilment (EF hydrate): await-sync-thenable
- synchronous rejection, block created by an update: await-sync-reject-thenable
- synchronous rejection at the initial render, incl. hydration (EF candidate hydrate): await-sync-reject-thenable-initial

### await.destroyed
- removed block, rejection not reported: await-destroyed
- fulfil / reject while present vs after removal: await-destroyed-before-settle

### await.pending-kept
- switching between pending promises: await-pending-kept

### await.latest
- earlier settles after replacement: await-latest-only
- latest settles first: await-latest-only-order
- earlier rejects after replacement: await-latest-only-rejection

### await.then-update
- non-thenable changes: await-then-reused, await-non-thenable-changes
- promise to value: await-then-component-destroyed
- legacy / async: await-legacy-mode, await-async-mode

### await.missing-clauses
- each missing clause: await-missing-clauses
- no pending fragment, new pending promise: await-then-only-new-promise
- no then clause, fulfilment: await-catch-without-then-fulfilled

### await.value-pattern
- object, array, rest, catch pattern: await-value-pattern
- computed, string, numeric keys, nested, defaults, holes (client, server, hydrate): await-value-pattern-forms
- server: await-value-pattern-server
- pattern of an outer await used by an inner one: await-nested
- default values that refer to later identifiers: `await-value-pattern-default-tdz-server`, `await-value-pattern-default-forward-unevaluated`

### await.server.pending
- pending, already settled, rejected: await-fulfil, await-server-rejected, await-thenable, await-missing-clauses, await-reject
- dev / legacy / async: await-dev-mode, await-legacy-mode, await-async-mode
- async with an `await` expression in the block expression: await-expression-with-await-async

### await.server.rejection
- no unhandled rejection: await-server-rejected
- arguments null and function: await-server-then-arguments

### await.server.value
- non-thenables: await-non-thenable, await-non-thenable-changes, await-value-pattern-server
- legacy / async: await-legacy-mode, await-async-mode

### await.hydrate.pending
- adopt pending then fulfil: await-fulfil
- dev / legacy / async: await-dev-mode, await-legacy-mode, await-async-mode

### await.hydrate.mismatch
- server value / client promise, server promise / client value: await-hydration-mismatch, await-hydration-mismatch-pending

## Svelte test samples in scope

Samples of `packages/svelte/tests` (sveltejs/svelte at the reference version) whose subject is a block of this chapter, with the test that ports or covers them. "covered" means an existing test asserts the same observable behavior; "n/a" gives the reason it is not ported here.

### runtime-runes
- await-block-sync-thenable: covered by await-sync-thenable
- await-html-hydration: n/a, html tag with `await` (10-template-tags, 08-async)
- await-hydrate-maybe-promise: covered by await-hydration-mismatch, await-hydration-mismatch-pending
- await-immediate-fulfilled: await-immediate-settled-switch
- await-no-catch-error: await-mount-later-rejected (error observed through a boundary instead of the window error event)
- await-non-promise: await-non-thenable-changes
- await-pending-destroy: await-destroyed-before-settle
- await-pending-persistent: covered by await-pending-kept
- await-pending-wait: await-pending-after-flush (the intermediate states without a flush are implementation-defined, Annex E)
- await-render-error-restore-reaction: n/a, internal reaction bookkeeping (no observable requirement beyond error reporting)
- await-resolve, await-resolve-2: await-switch-settled-promises (only final states; whether pending flashes is implementation-defined)
- block-dependency-sequence: each-item-component-if
- each-bind-store-no-warning: n/a, store subscriptions and ownership warnings (03-scoping, 04-state)
- each-bind-this-member: each-bind-this-member
- each-bind-this-member-2: n/a, bindable prop ownership (06-props)
- each-block-default-arg: each-default-evaluated-once, each-default-evaluated-once-dev
- each-dynamic-html: each-keyed-html-and-render-move
- each-effect-linking: covered by each-keyed-permutations (internal effect list consistency)
- each-fallback: covered by each-fallback-toggle, each-fallback-nullish-toggle
- each-fallback-outer-scope: each-fallback-outer-scope
- each-key-volatile: covered by each-key-volatile
- each-keyed-child-effect: each-keyed-item-blocks-move
- each-keyed-computed-destructuring-key: each-keyed-computed-destructuring-key
- each-mutation: each-item-mutation-forms
- each-mutation-2: each-collection-proxy-mutations
- each-non-branch-effects: n/a, creating effects in a proxy trap is not specified
- each-text-template, each-whitespace: n/a, white space of text (02-markup)
- each-updates: covered by each-keyed-value-update, each-item-reactivity
- each-updates-2: each-index-in-handler
- each-updates-3: each-nested-unkeyed-delete
- each-updates-4, each-updates-5: n/a, store subscriptions (20-stdlib-reactivity); item reactivity covered by each-item-reactivity
- each-updates-6, each-updates-7: each-keyed-html-and-render-move
- each-updates-8: each-keyed-key-change
- each-updates-9: n/a, createSubscriber (20-stdlib-reactivity)
- each-updates-10: each-index-after-unshift
- each-updates-11: covered by each-keyed-edits, each-keyed-insert-remove
- each-updates-12: each-unkeyed-resume-outro
- each-updates-13: each-keyed-resume-all-reordered
- each-updates-raw: n/a, the number of times item content re-renders is not specified
- each-was-empty: each-fallback-nullish-toggle
- each-without-as: covered by each-without-context
- if-block-dependencies: if-derived-test-dependencies
- if-dependency-order: if-dependency-removed-with-branch
- if-dependency-order-2: n/a, svelte:head (16-special-elements)
- if-nested-template, if-transition-inert, if-transition-undefined: n/a, transition behavior (13-transitions); branch switching covered by if-switch-outro
- key-nan: covered by key-same-value
- key-unchanged-value: key-runes-object

### runtime-legacy
Legacy samples exercise the same block semantics through legacy reactivity. The legacy mode of every runtime requirement is covered by if-legacy-mode, each-legacy-mode, key-legacy-primitive, key-legacy-object and await-legacy-mode; the samples below assert additional behavior.
- await-then-destruct-array, -array-nested-rest, -computed-props, -default, -number-props, -object, -object-if, -rest, -string-props: await-value-pattern-forms, await-value-pattern-server
- await-in-each: await-in-each
- await-with-components: await-then-component-destroyed
- await-set-simultaneous, await-set-simultaneous-reactive: await-state-set-before-settle
- await-in-removed-if, await-mount-and-unmount-immediately: covered by await-destroyed, await-destroyed-before-settle
- await-then-catch, -anchor, -multiple, -no-values, -non-promise, -order, -static, -if, -event, await-then-if, await-without-catch, await-conservative-update, await-with-update, await-with-update-2: covered by await-fulfil, await-reject, await-non-thenable, await-missing-clauses, await-then-reused, await-legacy-mode
- await-then-shadowed, await-with-update-catch-scope, await-catch-shorthand, await-then-shorthand, await-then-no-context, await-catch-no-expression, await-then-no-expression: covered by await-syntax-forms and await-value-pattern (scope of patterns per await.value-binding)
- await-then-catch-in-slot, await-component-oncreate, await-in-dynamic-component, await-containing-if, await-block-func-function, await-function-promise, await-mutate-array, await-then-blowback-reactive: n/a, legacy slots, component API or reactive statements (Annex B); block behavior covered above
- each-block-keyed-random-permute, each-block-random-permute, each-block-keyed-shift, each-block-keyed-unshift, each-block-keyed, each-block-keyed-siblings, each-block-keyed-static, each-block-keyed-empty, each-block-keyed-else: each-keyed-permutations, each-keyed-edits, each-legacy-mode
- each-block-keyed-dynamic-key: each-keyed-dynamic-key-expression
- each-block-keyed-index-in-event-handler: each-keyed-index-in-handler
- each-block-keyed-nested, each-blocks-nested, each-blocks-nested-b: each-keyed-nested
- each-block-keyed-object-identity: covered by each-key-object-identity
- each-block-keyed-dynamic, each-block-keyed-dynamic-2, each-block-keyed-changed, each-block-keyed-non-prop, each-block-keyed-index, each-block-keyed-iife, each-block-keyed-recursive, each-block-keyed-html, each-block-keyed-html-b: covered by each-keyed-value-update, each-keyed-reorder, each-keyed-html-and-render-move
- each-block-keyed-bind-group, each-block-keyed-component-action, keyed-each-bind-read-index: n/a, bind:group and actions (11-bindings, 14-element-directives)
- keyed-each-dev-unique, keyed-each-dev-unique-update: covered by each-key-duplicate-mount-dev, each-key-duplicate-update-dev
- keyed-each-index-same, keyed-each-index-same-2: covered by each-key-is-index-unkeyed
- each-block-destructured-* (array, sparse, nested rest, computed props, default, default-binding, object, object-binding, literal props, literal rest, reserved key, rest): covered by each-destructuring, each-destructuring-default-earlier, each-destructuring-default-forward-unevaluated, each-keyed-computed-destructuring-key; bindings in each-bind-rest-* and each-item-assignment-legacy
- each-block-destructured-default-before-initialised (legacy, dev, `b = c` evaluated, ReferenceError): each-destructuring-default-tdz-dev-legacy; runes variant each-destructuring-default-tdz-dev
- each-block-else, -else-starts-empty, -else-in-if, -unkeyed-else-2, -dynamic-else-static, -else-mount-or-intro, -empty-outro: covered by each-fallback-toggle, each-fallback-outro, each-legacy-mode
- each-block-index-only, each-block-indexed, each-block-string, each-block-with-iterable, each-block-array-literal, each-block-static, each-block-text-node, each-block-function, each-block-func-function, each-blocks-expression: covered by each-without-context, each-collection-array-like, each-collection-dynamic-kinds, each-legacy-mode
- each-block-scope-shadow, -shadow-self, -shadow-bind (1–4), each-block-deconflict-name-context, each-block-after-let, each-block-ref-import: covered by each-scope, each-fallback-outer-scope; binding forms by each-bind-item-member
- each-block-containing-if, each-block-in-if-block, each-block-containing-component-in-if, each-block-component-no-props, each-block-recursive-with-function-condition, if-in-keyed-each, if-block-else-in-each: covered by if-nested-blocks, if-in-keyed-each, each-item-component-if
- each-blocks-assignment, each-blocks-assignment-2, each-blocks-update, block-expression-assign, block-expression-fn-call, block-expression-member-access: covered by each-item-assignment-legacy (compile) and each-item-mutation-forms (runtime); the legacy invalidation rules are Annex B
- if-block, if-block-else, if-block-elseif, if-block-elseif-text, if-block-elseif-no-else, if-block-expression, if-block-first, if-block-or, if-block-static-with-else, if-block-static-with-dynamic-contents, if-block-conservative-update, if-block-else-conservative-update, if-block-else-update, if-block-widget, if-block-component-store-function-conditionals: covered by if-chain-selection, if-elseif-without-else, if-static-tests, if-legacy-mode, if-same-branch-kept
- if-block-else-partial-outro, if-block-outro-nested-else, if-block-no-outro-else-with-outro, if-block-static-with-else-and-outros, if-block-static-with-elseif-else-and-outros, if-block-compound-outro-no-dependencies, if-block-component-without-outro, if-block-outro-computed-function, if-block-outro-unique-select-block-type: covered by if-switch-outro, if-outro-aborted, if-resume-outro-chain; the details of outro timing are 13-transitions
- key-block, key-block-2, key-block-3, key-block-expression, key-block-static, key-block-static-if, key-block-component-slot: covered by key-recreate, key-legacy-primitive, key-same-value
- key-block-expression-2: key-member-expression
- key-block-array, key-block-array-immutable: covered by key-legacy-object (the `immutable` option is Annex B)
- key-block-post-hydrate: key-hydrate-then-change
- key-block-transition, key-block-transition-local: key-transition, key-local-transition
- key-block-transition-global: n/a, `|global` modifier (13-transitions)

### server-side-rendering and hydration
- server-side-rendering each-block, if-block-false, if-block-true: covered by each-collection-array-like, if-static-tests; each-body-async: n/a (08-async)
- hydration each-block, each-else, each-text-only, if-block, if-block-false, if-block-update, if-block-anchor, if-block-empty, each-preserve-whitespace: covered by the hydrate mode of the runtime tests above (if-static-tests, each-hydrate-then-update, key-hydrate-then-change)
- hydration each-block-0-on-server-more-on-client, each-block-fallback-mismatch: covered by each-hydration-mismatch, each-hydration-mismatch-empty-client
- hydration each-block-less-nodes-on-client, each-block-more-nodes-on-client: covered by each-hydration-count
- hydration if-block-mismatch, if-block-mismatch-2: covered by if-hydration-mismatch, if-hydration-mismatch-elseif
- hydration each-block-arg-clash: covered by each-scope

### validator and compiler-errors
- validator each-block-invalid-context: covered by each-context-reserved-word
- validator each-block-invalid-context-destructured, each-block-invalid-context-destructured-object, each-block-destructured-object-rest-comma-after: each-context-reserved-word-in-array, each-context-reserved-word-in-object, each-context-rest-not-last
- validator each-block-multiple-children, await-no-catch, await-shorthand-no-catch, await-shorthand-no-then, await-component-is-used: covered by each-syntax-forms, await-syntax-forms (no warnings)
- validator if-block-whitespace-legacy, if-block-whitespace-runes: covered by if-opening-whitespace-legacy, if-opening-whitespace-runes, if-syntax-forms
- compiler-errors each-block-duplicate-else: each-else-duplicate-separated
- compiler-errors each-key-without-as: covered by each-key-without-as
- compiler-errors else-before-closing, else-before-closing-3, else-if-before-closing-2: covered by block-continuation-inside-element, if-elseif-inside-element
- compiler-errors else-before-closing-2: if-else-inside-await
- compiler-errors else-if-before-closing, else-if-without-if: await-continuation-elseif
- compiler-errors if-block-else-before-else-if: covered by if-elseif-after-else
