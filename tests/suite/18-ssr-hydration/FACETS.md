# Facet checklist: 18-ssr-hydration

This file lists, for every requirement of `spec/18-ssr-hydration`, the facets that apply to it (CONTRIBUTING.md section 6.3, completeness in the test262 sense) and the tests that cover each one, or the reason a facet does not apply. Keep it in sync when adding or changing tests.

Legend for modes: C = client, S = server, H = hydrate; dev/prod = `compileOptions.dev`; L = legacy mode; A = `experimental.async`.

Facets that do not apply to whole groups of requirements:

- **API tests restricted to one mode.** The requirements of this chapter are about the imperative functions themselves (`mount`, `hydrate`, `unmount`, `render`, `hydratable`), so each test runs in the modes where the function exists: `render` only on the server, `mount` only on the client, `hydrate` only in hydrate mode. Tests of `hydrate` usually hydrate a copy of the server output (`Self` pattern) so that they can inspect the DOM before hydration, use other props than the server, or craft a target.
- **Server props differing from hydrate props.** The harness renders and hydrates with the same props; tests that need a difference between the server and the client hydrate a copy with other props, or read a global set only by the test on the client side (`__ssr18_side`).
- **`idPrefix` during hydration.** The harness cannot render the hydrate-mode server output with `idPrefix`, and `hydrate` has no such option; the hydration of prefixed ids (the hydrate part of runtime-runes/props-id-prefix, `hydrate.props-id`) is covered only by the server tests of `api.render.id-prefix`. Not a permanent n/a: harness support (server render options for the hydrate mode) has been requested from the harness owner; add the H test once it exists.
- **The script of `hydratable` values.** The harness inserts the head without running its scripts, so the client tests run the script themselves (`new Function(script.textContent)()`) and delete `window.__svelte` afterwards (the global is implementation-defined; deleting it only cleans up).
- **Exceptions are compared by identity.** Tests of requirements that say an exception propagates (`api.mount.throw`, `api.render.throw`, `api.hydrate.user-exception`, `ssr.render.ondestroy-throw`) keep the thrown object in a global and compare the caught value with it, never its message (messages are implementation-defined, and the reference adds a component stack to them in development mode).
- **Adoption is checked by node identity.** Tests that check that hydration adopted nodes save them before `hydrate` and compare each node afterwards with `===` (`sameNodes`), never with `assert.deepEqual`, which in jsdom compares only the prototypes of DOM nodes.
- **Self pattern and hydration markers.** Most hydrate tests copy `target.innerHTML` after the harness has hydrated and flushed, and use the copy as the server output. This relies on the markers still being in the DOM after the first flush, which sec-hydration-markers leaves implementation-defined ("whether they are removed later"). Not a permanent n/a: harness support that gives `test()` the server output of the hydrate mode (for example `ctx.ssr = { body, head }`, or a helper that renders the server build with given props and options) has been requested from the harness owner; it would also remove the limitations on differing server props and on `idPrefix` below, and the DOM read in hydratable-server-unresolved-nested.
- **Exceptions in development mode.** In development mode, the implementation may change the `message` and `stack` of a user exception that propagates out of component code (index.md, Conventions; Annex E), so tests never read them, also in production mode.
- **Server output is parsed, not matched as text.** Tests that inspect the `head` or `body` strings parse them with the DOM (`template.innerHTML`) and check elements and attributes, so that the serialization of the markup is not compared.
- **Warnings checked inside `test()`.** No test of this chapter inspects `warnings` itself: the expected runtime warnings are declared with `runtimeWarnings` (or the default "no runtime warnings" of the hydrate mode), which the harness relaxes by conformance level, and which covers every call of `hydrate` made by `test()` in the same mode.
- **experimental.async.** Only the `hydratable` requirements, `api.render.html-deprecated` and the asynchronous variants of `render` depend on it; the other requirements behave the same with it on and off (n/a beyond the async variants listed).
- **Legacy mode** applies where the instance is created (mount, hydrate, render, misuse, effects, component bindings); the `hydratable`, CSP and render-result requirements do not depend on the mode of the component (n/a).

## 01-imperative-api.md

### api.mount.throw

- tests: `mount-throw` (C prod), `mount-throw-anchor` (C dev; exception compared by identity, anchor element kept by identity), `mount-throw-global-events` (C prod), `mount-throw-global-events-child` (C dev), `mount-throw-global-events-legacy` (C prod, L)
- positive: mount-throw (exception of a child instance script after sibling content); the same exception object (compared by identity in every test), also in development mode (mount-throw-global-events-child)
- branches: exception from an instance script (mount-throw, mount-throw-global-events), exception from a template expression (mount-throw-anchor)
- boundary: target with content and an `anchor` (mount-throw-anchor), empty target (mount-throw-global-events)
- modes: C dev, C prod; S/H n/a (`mount` only)
- legacy: mount-throw-global-events-legacy

### api.mount.throw-cleanup

- tests: `mount-throw-global-events` (C prod; port of runtime-runes/event-global-mount-error-cleanup), `mount-throw-global-events-child` (C dev)
- positive: listeners of `svelte:window`, `svelte:document` and `svelte:body` added by the root instance are not called after mount throws (mount-throw-global-events)
- interactions: listeners added by a descendant instance inside an `if` block, before a later sibling throws (mount-throw-global-events-child)
- branches: `onclick` attributes (runes), `on:` directives and the `bind:innerWidth` binding of `svelte:window` (legacy: mount-throw-global-events-legacy)
- modes: C dev and prod; S/H n/a (`mount` only); L: mount-throw-global-events-legacy

### api.mount.other-document

- tests: `mount-other-document` (C prod; port of runtime-browser/mount-in-iframe without its CSS part, css.injected.other-document of 17-styling)
- positive: nodes in the target's document, nothing in the global document; dynamic: click handler, state update of text, an `if` block and a child component (nodes kept by identity), unmount
- boundary: document created by `createHTMLDocument`; an `iframe` document: n/a in the harness (jsdom fails to create the window of a frame under the fake clock of `dom.js`)
- S/H n/a (`mount` only)

### api.mount.context-copy

- tests: `mount-context-copy` (C prod), `hydrate-context-copy` (H prod)
- positive: mount-context-copy; hydrate variant: hydrate-context-copy (also `getAllContexts` in a descendant)

### api.mount.multiple

- tests: `mount-multiple` (C prod), `mount-multiple-anchor` (C prod), `mount-unmount-repeated` (CSH prod; port of runtime-runes/mount-unmount-anchor, also cites component.unmount; in hydrate mode the target of the mounts is an adopted element; only elements and non-empty text are counted, auxiliary nodes being implementation-defined)
- positive: mount-multiple
- interactions: anchor inside the content of another root instance and other target content (mount-multiple-anchor)
- dynamic: updates of each instance after the other is unmounted (mount-multiple-anchor); 600 mount/unmount cycles leave the target empty (mount-unmount-repeated)

### api.unmount.hydrated

- tests: `unmount-hydrated` (H prod), `unmount-hydrated-surrounding` (H prod)
- positive: unmount-hydrated
- boundary: target with nodes before and after the server output (unmount-hydrated-surrounding)

### api.misuse.new

- tests: `misuse-new` (C dev), `misuse-new-legacy` (C dev, L)
- positive: misuse-new; legacy: misuse-new-legacy
- prod: n/a (implementation-defined, Annex E)
- `compatibility.componentApi: 4` near miss: Annex B (91-legacy)

### api.misuse.legacy-methods

- tests: `misuse-legacy-methods` (C dev), `misuse-legacy-methods-on` (C dev), `misuse-legacy-methods-set` (C dev), `misuse-legacy-methods-hydrate` (CH dev), `misuse-legacy-methods-legacy`, `misuse-legacy-methods-legacy-set`, `misuse-legacy-methods-legacy-on` (C dev, L)
- branches: `$set`, `$on`, `$destroy`, each with its code in an uncaught call (misuse-legacy-methods, -on, -set; legacy: -legacy, -legacy-set, -legacy-on); exports of `mount`, `hydrate` and `bind:this` (misuse-legacy-methods-hydrate)
- legacy: misuse-legacy-methods-legacy (methods next to the component's own exports; the calls have no effect on the DOM, also after a flush)
- prod: n/a (implementation-defined, Annex E)

## 02-render.md

### api.render.props / api.render.props-default

- tests: `render-props` (S prod), `render-props-legacy` (S prod, L)
- positive and default: render-props; legacy (`export let`, `$$props`, `$:`): render-props-legacy
- boundary: explicit `undefined` prop takes the initial value (render-props-legacy)

### api.render.context / api.render.context-copy

- tests: `render-context` (S prod), `render-context-async` (S prod A), `render-context-await` (S prod A; port of server-side-rendering/context), `render-nested-context` (S prod), `render-nested-context-async` (S prod A; ports of server-side-rendering/constructor-prefer-passed-context)
- sync and awaited render; descendant rendered after an `await` (render-context-async); contexts set before an `await` and read after it, in the script, in an awaiting template expression and in a child that sets the same key (render-context-await)
- negative: a render performed during another render sees neither the context option of the outer render nor contexts set by the outer instance, with and without its own context option (render-nested-context, -async)

### api.render.id-prefix

- tests: `render-id-prefix` (S prod), `render-id-prefix-boundaries` (S prod)
- positive: render-id-prefix
- boundary: empty prefix accepted with distinct values (equality with the values of a render without prefix is not asserted: the format of `$props.id()` values is implementation-defined, Annex E), non-ASCII prefix, awaited render (render-id-prefix-boundaries)
- H: n/a (see the group notes); hydration of ids: hydrate.props-id

### api.render.id-prefix-invalid

- tests: `render-id-prefix-invalid` (S prod), `render-id-prefix-invalid-async` (S prod), `render-id-prefix-invalid-positions` (S prod), `render-id-prefix-boundaries` (near misses)
- branches: synchronous read, awaited result; `--` at the start, end, middle, inside `---`
- near miss: single hyphens anywhere

### api.render.csp-invalid

- tests: `render-csp-invalid` (S prod), `render-csp-invalid-truthy` (S prod), `hydratable-csp-empty-nonce` (S prod A)
- branches: boolean values; truthy non-boolean `hash`; falsy `hash` (0, empty string, null) and falsy `nonce` (empty string, undefined) as near misses

### api.render.result

- tests: `render-result` (S prod); awaited form in api.render.thenable

### api.render.html-alias

- tests: `render-result` (S prod), `render-thenable` (S prod), `render-thenable-async` (S prod A)
- the awaited object outside async mode: render-thenable asserts `html` equal to `body` whenever reading it does not throw. Harness limitation: the async mode of the runtime is global to a worker process and is set by any earlier test compiled with `experimental.async`, so a test cannot make sure that the runtime is outside async mode; an implementation that wrongly throws on that read outside async mode is not detected. Not a permanent n/a: a per-test worker isolation flag has been requested from the harness owner; make render-thenable require the read to succeed once it exists.

### api.render.thenable / api.render.sync-mode-await / api.render.hashes / api.render.html-deprecated

- tests: `render-thenable` (S prod), `render-thenable-async` (S prod A), `render-hashes-sync` (S prod; expected failure, Annex F), `render-html-deprecated` (S prod A)
- hashes: synchronous read (render-hashes-sync), awaited without csp, with `csp.hash` but no inline script (render-thenable-async), with a script (hydratable-csp)

### api.render.throw

- tests: `render-throw` (S prod), `render-throw-async` (S prod A), `render-throw-template` (S prod)
- branches: instance script, template expression of a child inside `if` and `each` (render-throw-template), after `await` and rejected `await` expression (render-throw-async); read of `body`, `html`, `head`, and awaited result
- boundary: the same exception object propagates, compared by identity (render-throw, render-throw-async, render-throw-template); a thrown string (render-throw-template)
- boundary-handled exceptions: 16-special-elements (`svelte:boundary` on the server)

### api.render.independent

- tests: `render-independent` (S prod), `render-nested-context` (S prod; a render during another render is independent of it), `render-nested-context-async` (S prod A)

## 03-server-rendering.md

### ssr.render.ondestroy-before-abort / ssr.render.ondestroy-throw / ssr.render.ondestroy-throw-failed

- tests: `ssr-ondestroy-abort-order` (S prod A), `ssr-ondestroy-throw` (S prod), `ssr-ondestroy-throw-async` (S prod A)
- sync read and awaited result for each; the propagated exception is identified by identity (the exception of the first throwing callback, or of the render)

### ssr.output.body

- tests: `render-result`, `ssr-head-empty`, `ssr-head-empty-unrendered`, `ssr-output-body-nested-head` (all S prod)
- interactions: `svelte:head` of children inside `if` and `each` (ssr-output-body-nested-head); unrendered children (ssr-head-empty-unrendered)

### ssr.output.head-empty

- tests: `ssr-head-empty` (S prod), `ssr-head-empty-unrendered` (S prod)
- boundary: component with `svelte:head` and injected CSS that is never rendered (ssr-head-empty-unrendered)

### ssr.output.order

- tests: `ssr-output-order` (S prod A), `ssr-output-body-nested-head` (S prod; order of the head content of nested instances)

### ssr.output.markers

- tests: `ssr-markers-are-comments` (S prod)

### ssr.single-pass

- tests: `ssr-single-pass` (S prod), `ssr-single-pass-state` (S prod), `ssr-single-pass-blocks` (S prod), `ssr-single-pass-tags` (S prod), `ssr-single-pass-directives` (S prod), `ssr-single-pass-directives-legacy` (S prod, L)
- branches: attribute values, expression tags, `if` condition and the unrendered branch, `each` expression and items, `key` content (the key expression itself is not evaluated, key.server.no-evaluation) (ssr-single-pass-blocks); value of a component attribute read twice by the child, spread attribute, `class:` and `style:` directives, `{@html}` expression, `{#await}` expression (ssr-single-pass-directives)
- branches (ssr-single-pass-tags): an `{:else if}` condition is not evaluated when the first condition is true, and the conditions up to the first true one are evaluated in order; the argument of `{@render}` read twice by the snippet; the `this` expression of `svelte:element`; a `{@const}` read twice; a spread attribute of a component element whose prop the child reads twice
- "MUST NOT change when state is changed afterwards": a plain object (ssr-single-pass), a `$state` variable, a deeply reactive `$state` object (text and attribute) and the source of a `$derived` changed by a later template expression (ssr-single-pass-state; the value of the `$derived` read after the change is derived.server.memo, not asserted here)
- legacy: child with `export let` reading the prop twice (ssr-single-pass-directives-legacy)

### ssr.bind.rerender

- tests: `ssr-bind-rerender` (CSH prod), `ssr-bind-rerender-legacy` (CSH prod, L; port of server-side-rendering/component-binding), `ssr-bind-rerender-renamed` (CSH prod, L; port of server-side-rendering/component-binding-renamed), `ssr-bind-rerender-nested` (CSH prod)
- legacy: `export let` with initial value (ssr-bind-rerender-legacy)
- boundary: binding to a prop of another name, with a parent variable of the prop's name that is not affected (ssr-bind-rerender-renamed)
- interactions: chain of two bindings inside an `if` block (ssr-bind-rerender-nested)

## 04-hydrate.md

### api.hydrate.adopt / api.hydrate.interactive / api.hydrate.returns

- tests (adoption compared by identity, see the group notes): `hydrate-adopt` (H prod), `hydrate-adopt-blocks` (H dev), `hydrate-adopt-static-sibling` (CSH prod; ports of hydration/input-checked-attribute-sibling, element-dir-attribute-sibling), `hydrate-adopt-debug-snippet` (CSH prod; ports of hydration/no-reset-debug, no-reset-snippet; the hydrate mode hydrates a copy and compares every element with the ones present before), `hydrate-adopt-legacy` (H prod, L), `hydrate-adopt-nested` (H prod; ports of hydration/claim-text, element-nested, element-nested-sibling, expression-sibling, component-in-element, standalone-snippet), `hydrate-adopt-legacy-slots` (H prod, L; ports of hydration/element-ref, text-fallback), `hydrate-mismatch-recover`, `hydrate-user-exception` (returned exports)
- interactions: `if`, keyed `each`, `key`, snippets, child component with children, `svelte:element`, `{@html}`, top-level text (hydrate-adopt-blocks)
- dynamic: updates after hydration reuse adopted nodes (hydrate-adopt-blocks)
- legacy: `export let`, `$:`, `on:`, exported function (hydrate-adopt-legacy); `bind:this` holds the element present before hydrate (hydrate-adopt-legacy-slots)

### api.hydrate.options

- tests: `hydrate-options` (H prod), `hydrate-transform-error` (H prod), `hydrate-context-copy` (H prod)

### api.hydrate.recover-intro

- tests: `hydrate-recover-intro` (H prod; mismatch path), `hydrate-recover-intro-paths` (H prod; no server output: empty target and foreign HTML, step 3; user exception)
- boundary: `intro` omitted, false and true (hydrate-recover-intro-paths)

### api.hydrate.surrounding

- tests: `hydrate-surrounding` (H prod), `unmount-hydrated-surrounding` (H prod)
- boundary: element and text before, comment and element after the server output (hydrate-surrounding). A comment before the server output: n/a, which comments an implementation recognizes as the start marker of the root is implementation-defined (NOTE of sec-hydration-markers)

### api.hydrate.no-output / api.hydrate.no-output-no-recover

- tests: `hydrate-no-output` (H dev; empty target, foreign HTML, server output nested in an element, text), `hydrate-no-output-no-recover` (H prod; foreign HTML), `hydrate-no-output-no-recover-empty` (H prod; empty target), `hydrate-no-output-no-recover-nested` (H prod; server output nested in an element), `hydrate-recover-intro-paths` (H prod), `hydrate-recover-values` (H prod)
- foreign HTML is the server output without its comments: a NOTE of sec-hydration-markers states why such HTML is never a server output (the root start marker that `hydrate` step 2 needs is a comment)
- boundary of `recover`: true, undefined, null, 0, the empty string and NaN all recover (hydrate-recover-values); only false throws

### api.hydrate.mismatch-recover / api.hydrate.mismatch-no-recover

- tests: `hydrate-mismatch-recover` (H prod), `hydrate-mismatch-global-events` (H prod), `hydrate-mismatch-no-recover` (H prod), `hydrate-recover-values` (H prod)
- boundary of `recover`: true and falsy values other than false recover (hydrate-recover-values)
- positive: crafted trailing node, with nodes before and after the server output (hydrate-mismatch-recover)
- returned exports: those of the mounted instance, told apart from the failed attempt by a `bind:this` element (hydrate-mismatch-recover)
- invalid HTML repaired by the parser (the original form of runtime-runes/event-global-hydration-error-cleanup): n/a, whether and how such a difference fails is implementation-defined (Annex E); hydrate-mismatch-global-events uses a crafted trailing node instead

### api.hydrate.recover-cleanup

- tests: `hydrate-mismatch-global-events` (H prod; adapted port of runtime-runes/event-global-hydration-error-cleanup, with a crafted trailing node), `hydrate-recover-cleanup-exception` (H prod), `hydrate-recover-cleanup-legacy` (H prod, L)
- legacy: `on:` directives of `svelte:window`, `svelte:document` and `svelte:body` and the `bind:innerWidth` binding of `svelte:window` (hydrate-recover-cleanup-legacy)
- dynamic: after unmounting the mounted instance, no handler runs (hydrate-mismatch-global-events, hydrate-recover-cleanup-exception)
- branches: mismatch, user exception
- effects of the attempt: hydrate-recover-effects-destroyed, hydrate-no-recover-effects-destroyed (mismatch and user exception)

### api.hydrate.user-exception / api.hydrate.user-exception-no-recover / api.hydrate.svelte-error

- tests: `hydrate-user-exception` (H prod), `hydrate-user-exception-template` (H prod), `hydrate-recover-cleanup-exception` (H prod), `hydrate-recover-cleanup-legacy` (H prod, L), `hydrate-user-exception-no-recover` (H prod), `hydrate-user-exception-template-no-recover` (H prod), `hydrate-svelte-error` (H prod; `recover: false`), `hydrate-svelte-error-recover` (H prod; `recover` omitted), `hydrate-svelte-error-dev` (H dev; `recover` omitted), `hydratable-client-missing-dev` and `hydratable-client-missing-key-dev` (H dev A; `hydratable_missing_but_required` rethrown with `recover` at its default), `hydrate-recover-intro-paths` (H prod)
- branches: exception from an instance script (hydrate-user-exception) and from a template expression of a child inside an `if` block (hydrate-user-exception-template, -no-recover); mount after recovery succeeds (returning the exports of the mounted instance) or throws, with the same exception object (hydrate-user-exception, hydrate-user-exception-template); `recover` omitted and true (hydrate-user-exception-template); `recover` false and default, each with the error uncaught so that its code is checked, which tells it apart from `hydration_failed`, and with no second instantiation (hydrate-svelte-error, -recover)

## 05-hydration.md

### hydrate.text.repair

- tests: `hydrate-repair-text` (H dev), `hydrate-repair-text-prod` (H prod), `hydrate-repair-text-empty` (H dev), `hydrate-repair-text-blocks` (H dev), `hydratable-server-falsy-values` (H prod A; the harness hydration repairs `undefined` to `second`)
- modes: H dev and H prod (hydrate-repair-text, -prod)
- boundary: empty server value, null client value (hydrate-repair-text-empty); non-ASCII strings and numbers (hydrate-repair-text-blocks)
- interactions: inside `if`, `each`, `key`, child component, rendered snippet (hydrate-repair-text-blocks)
- dynamic: update after repair (hydrate-repair-text)

### hydrate.text.split

- tests: `hydrate-text-split` (H prod; port of runtime-browser/hydrate-large-text-node), `hydrate-text-split-mixed` (H prod; fails against the reference, defect candidate, see the NOTE of the requirement)
- branches: expression tag as the only child of an element, as the first child before an element, as a child after an element, as the content of an `if` block (hydrate-text-split); static text combined with an expression tag (hydrate-text-split-mixed)
- boundary: three nodes (65536 + 2000 + rest) and two nodes; first node shorter than 65536 code units: n/a, implementation-defined (Annex E)
- dynamic: a later update replaces the whole text, and the element keeps one Text node
- the split is made with `splitText`, as jsdom's parser does not split long text

### hydrate.attribute.repair

- tests: `hydrate-repair-attribute` (H dev), `hydrate-repair-attribute-prod` (H prod), `hydrate-repair-attribute-added` (H dev), `hydrate-repair-attribute-primitives` (H dev; port of hydration/element-attribute-primitives, removes-undefined-attributes, element-attribute-removed, element-attribute-changed, input-value-changed), `hydrate-repair-attribute-style` (H dev), `hydrate-repair-attribute-src-ignored` (H dev; port of runtime-runes/hydration-attribute-changed-ignored)
- branches: changed value, added attribute, null and undefined (removal), spread key with undefined, `value`/`checked` properties, boolean spread attributes, numbers, NaN, -0, objects with `toString`, aria attributes; `src` exception (hydrate-repair-attribute, hydrate-repair-attribute-prod), with `svelte-ignore hydration_attribute_changed` (hydrate-repair-attribute-src-ignored)
- equal values: dynamic `checked` equal on the server and the client (true and false), with a later change (hydrate-attribute-checked-equal; port of runtime-browser/fine-grained-hydration-clean-attr, CH prod)
- `style`: whole dynamic value, interpolated parts, removal with null, `style:` directives (also a custom property), a `style` attribute combined with a `style:` directive, update after hydration; compared declaration by declaration with a mount (hydrate-repair-attribute-style)
- modes: H dev (with `hydration_attribute_changed` for `src`) and H prod (changed and removed attributes repaired, `src` kept, no warning: hydrate-repair-attribute-prod)
- no warning: checked through the default "no runtime warnings" of the hydrate mode

### hydrate.html.kept / hydrate.html.update / hydrate.html.no-warning

- tests: `hydrate-html-kept` (H dev), `hydrate-html-kept-prod` (H prod); `hydrate-html-ignore` (H dev) for `html-tag.hydrate.warning`

### hydrate.effects

- tests: `hydrate-effects` (H prod), `hydrate-effects-legacy` (H dev, L)
- adopted elements: the action, the attachment and `bind:this` receive the element present before `hydrate`, compared by identity (hydrate-effects; action in legacy mode: hydrate-effects-legacy)
- legacy: reactive statements, `afterUpdate`, compared with `mount` (hydrate-effects-legacy)

### hydrate.props-id

- tests: `hydrate-props-id` (H prod)
- ids rendered with `idPrefix` and then hydrated: pending harness support (see the group notes)

### hydrate.mismatch.warning / hydrate.mismatch.trailing

- tests: `hydrate-mismatch-recover` (H prod), `hydrate-mismatch-no-recover` (H prod), `hydrate-mismatch-warning-dev` (H dev), `hydrate-mismatch-global-events` (H prod)

## 06-hydratable.md

### api.hydratable.server.value / api.hydratable.server.same-key / api.hydratable.server.script

- tests: `hydratable-server-value` (SH prod A), `hydratable-server-value-dev` (S dev A), `hydratable-server-falsy-values` (SH prod A), `ssr-output-order` (S prod A)
- boundary: undefined, null, 0, empty string under the empty key, false, NaN (hydratable-server-falsy-values)
- first call throws, the next one adds the entry: `hydratable-server-first-call-throws` (S prod A)
- a later fn throws or returns a value that is not serializable: `hydratable-server-same-key-prod` (S prod A, returns the entry)

### api.hydratable.server.same-key-throws

- tests: `hydratable-server-same-key-throws` (S dev A: fn throws, fn returns a function, the entry is kept); production near miss: `hydratable-server-same-key-prod`

### api.hydratable.server.clobbering / api.hydratable.server.clobbering-equal

- tests: `hydratable-server-clobbering`, `hydratable-server-clobbering-promise`, `hydratable-server-clobbering-nested` (port of server-side-rendering/hydratable-clobbering-complicated), `hydratable-server-clobbering-promise-equal`, `hydratable-server-value-dev` (equal object and equal awaited primitive; port of server-side-rendering/hydratable-clobbering-but-ok), `hydratable-server-unserializable-retry-dev` (no entry to compare with after a failing call) (all S dev A)
- prod: n/a (no comparison in production mode; whether fn is called again is implementation-defined)

### api.hydratable.server.context / api.hydratable.server.async-context / api.hydratable.server.isolation

- tests: `hydratable-server-context` (outside any render), `hydratable-server-context-sync` (synchronous render), `hydratable-server-isolation` (S dev A; concurrent renders get their own values without clobbering, function called after the render), `hydratable-server-isolation-transfer` (SH prod A; a render started during another render: what the outer head transfers is observed through hydration, the shared key gives the outer value and the inner-only key is missing), `hydratable-server-async-context` (SH prod A; both entries, of the root after an `await` and of a child rendered after asynchronous work, reach the client, which receives them without calling fn)

### api.hydratable.server.promise / api.hydratable.server.rejected / api.hydratable.server.unresolved

- tests: `hydratable-server-promise` (SH prod A), `hydratable-client-nested-promises` (H prod A), `hydratable-server-rejected` (S prod A), `hydratable-server-unresolved` (SH prod A), `hydratable-server-unresolved-nested` (SH prod A; ports of runtime-runes/hydratable-unused-keys and hydratable-unused-keys-nesting-partial)
- interactions: promise awaited only inside a boundary with a `pending` snippet (hydratable-server-unresolved-nested; the unawaited promise settles 50 ms after the awaited one, so that the warning does not depend on how many macrotasks rendering takes)

### api.hydratable.server.unserializable / api.hydratable.server.unserializable-promise

- tests: `hydratable-server-unserializable` (S prod A), `hydratable-server-unserializable-call` (S prod A), `hydratable-server-unserializable-retry` (SH prod A), `hydratable-server-unserializable-retry-dev` (S dev A), `hydratable-server-unserializable-promise` (S prod A)
- branches: function, symbol, class instance, each caught by the caller so that the render succeeds, which shows that the call itself throws (hydratable-server-unserializable); symbol and class instance nested in an array caught by the caller, function caught by a boundary (hydratable-server-unserializable-call)
- "not added to the table": after a caught failing call, a call with the same key calls its fn and returns its value, the transferred value is that value (hydratable-server-unserializable-retry), and in development mode no `hydratable_clobbering` follows (-retry-dev)
- unserializable-promise negative: the call does not throw, checked with a try/catch around the call and a boundary around a child making such a call, while the render still fails (hydratable-server-unserializable-promise)

### api.hydratable.server.escape

- tests: `hydratable-server-escape` (SH prod A; covers runtime-runes/hydratable-script-escape: key, string and promise value; `</SCRIPT` in upper case, the requirement compares ASCII case-insensitively)

### api.hydratable.csp.nonce / api.hydratable.csp.nonce-empty / api.hydratable.csp.hash / api.hydratable.csp.none

- tests: `hydratable-csp` (S prod A; ports of server-side-rendering/csp-nonce, csp-hash), `hydratable-csp-empty-nonce` (S prod A), `hydratable-server-value` (SH prod A)
- the head is parsed with the DOM: presence and value of the `nonce` attribute, never the quoting or other attributes
- csp-config-error port: render-csp-invalid

### api.hydratable.client.transferred / api.hydratable.client.not-hydrating

- tests: `hydratable-client-dev` (H dev A; transferred value without calling fn in development mode), `hydratable-client-missing-key-dev` (H dev A; transferred key read before the missing one throws), `hydratable-client`, `hydratable-client-promise`, `hydratable-client-nested-promises` (ports of runtime-runes/hydratable, hydratable-complex-nesting, hydratable-promise-placeholder-collision), `hydratable-server-value`, `hydratable-server-falsy-values`, `hydratable-server-escape`, `hydratable-server-promise`, `hydratable-server-unresolved`, `hydratable-server-unresolved-nested`, `hydratable-client-mount` (all H, prod A unless noted)

### api.hydratable.client.missing-dev / api.hydratable.client.missing-prod

- tests: `hydratable-client-missing-dev` (H dev A; no script), `hydratable-client-missing-key-dev` (H dev A; script ran, key absent; port of runtime-runes/hydratable-error-on-missing), `hydratable-client` (H prod A)

## Samples of the reference test suite

Samples of `packages/svelte/tests` in the scope of this chapter and their disposition:

- Ported (cited above): runtime-runes/event-global-mount-error-cleanup, event-global-hydration-error-cleanup, mount-unmount-anchor, hydratable, hydratable-complex-nesting, hydratable-promise-placeholder-collision, hydratable-error-on-missing, hydratable-unused-keys, hydratable-unused-keys-nesting-partial, hydratable-script-escape; server-side-rendering/hydratable-clobbering, hydratable-clobbering-complicated, hydratable-unserializable, csp-hash, csp-nonce, csp-config-error; hydration/basic, top-level-text, standalone-component, claim-static, if-block, each-block, component, event-handler, dynamic-text, dynamic-text-changed, dynamic-text-nil, element-attribute-changed, element-attribute-added, element-attribute-removed, element-attribute-primitives, removes-undefined-attributes, input-value-changed, surrounding-whitespace (hydrate-surrounding), claim-text, element-nested, element-nested-sibling, expression-sibling, component-in-element, standalone-snippet (hydrate-adopt-nested), element-ref, text-fallback (hydrate-adopt-legacy-slots), element-attribute-unchanged (adoption of an element with a static attribute: hydrate-adopt, hydrate-adopt-nested), input-checked-attribute-sibling, element-dir-attribute-sibling (hydrate-adopt-static-sibling; only the properties are compared, see the cross-chapter note on `checked` below), no-reset-debug, no-reset-snippet (hydrate-adopt-debug-snippet); runtime-browser/hydrate-large-text-node (hydrate-text-split), mount-in-iframe (mount-other-document, without the CSS part), fine-grained-hydration-clean-attr (hydrate-attribute-checked-equal); server-side-rendering/constructor-prefer-passed-context (render-nested-context, -async), context (render-context-await), component-binding (ssr-bind-rerender-legacy), component-binding-renamed (ssr-bind-rerender-renamed), default-data-override (render-props-legacy), hydratable-clobbering-but-ok (hydratable-server-value-dev); runtime-runes/hydration-html-changed-ignored (hydrate-html-ignore), hydration-attribute-changed-ignored (hydrate-repair-attribute-src-ignored).
- Cross-chapter note: after hydration of `<input checked>` (a `checked` attribute without a value), the reference removes the `checked` content attribute (`defaultChecked` becomes false), while a mount keeps it. 02-markup (`attr.runtime.static`, `attr.runtime.hydration-remove-defaults`) decides whether that is specified; hydrate-adopt-static-sibling does not depend on it.
- Not ported, behavior not specified: hydration/element-attribute-unchanged-2 checks that hydration does not call `setAttribute` for an attribute whose client value equals the server value. The only observable trace is a mutation record, and whether hydration re-applies an equal value is not specified (`hydrate.attribute.repair` only requires the final value; Annex E).
- Specified by other chapters (not ported here): hydration/each-*, if-block-*, raw-*, html-tag-hydration, head-*, svelte-head-*, select and option samples, img-src-mismatch, ignore-mismatched-href, repair-mismatched-a-href, binding-input, boundary-*, dynamic-element-*, noscript, script, pre-first-node-newline, css-props-hmr, custom-element-*; runtime-runes/props-id-prefix (props chapter; its server part is render-id-prefix), error-boundary-hydrate-*, hydration-mismatch-error-boundary, hydrate-modified-input*, manual-mount and mount-props-updates (15-components, Annex B for `events`), dynamic-component-falsy-hydrate (15-components, `component.dynamic.nullish` and `component.dynamic.reactive`), mount-intro-transition (13-transitions, intro-nested-mount-option), async-* hydration samples (08-async); runtime-runes/invalid-html-ssr, invalid-html-ssr-ancestor (02-markup, `html.placement.ssr-dev`, cited by sec-ssr); runtime-browser/dynamic-element-hydration-preserves-connection (16-special-elements, `svelte:element` hydration), hydration-attribute-custom-elements (19-custom-elements); the CSS part of runtime-browser/mount-in-iframe (17-styling, `css.injected.other-document`).
- Not portable: samples that hydrate an `_override.html` with hand-written hydration markers (claim-comment, cloudflare-mirage-borking*, safari-borking*, text-empty*, whitespace-at-block-start, repairs-apparent-static-content): the markers are implementation-defined (Annex E).
