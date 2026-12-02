# Facet checklist: 18-ssr-hydration

This file lists, for every requirement of `spec/18-ssr-hydration`, the facets that apply to it (CONTRIBUTING.md section 6.3, completeness in the test262 sense) and the tests that cover each one, or the reason a facet does not apply. Keep it in sync when adding or changing tests.

Legend for modes: C = client, S = server, H = hydrate; dev/prod = `compileOptions.dev`; L = legacy mode; A = `experimental.async`.

Facets that do not apply to whole groups of requirements:

- **API tests restricted to one mode.** The requirements of this chapter are about the imperative functions themselves (`mount`, `hydrate`, `unmount`, `render`, `hydratable`), so each test runs in the modes where the function exists: `render` only on the server, `mount` only on the client, `hydrate` only in hydrate mode. Tests of `hydrate` usually hydrate a copy of the server output (`Self` pattern) so that they can inspect the DOM before hydration, use other props than the server, or craft a target.
- **Server props differing from hydrate props.** The harness renders and hydrates with the same props; tests that need a difference between the server and the client hydrate a copy with other props, or read a global set only by the test on the client side (`__ssr18_side`).
- **`idPrefix` during hydration.** The harness cannot render the hydrate-mode server output with `idPrefix`, and `hydrate` has no such option; the hydration of prefixed ids is covered only by the server tests of `api.render.id-prefix` (n/a for H).
- **The script of `hydratable` values.** The harness inserts the head without running its scripts, so the client tests run the script themselves (`new Function(script.textContent)()`) and delete `window.__svelte` afterwards (the global is implementation-defined; deleting it only cleans up).
- **experimental.async.** Only the `hydratable` requirements, `api.render.html-deprecated` and the asynchronous variants of `render` depend on it; the other requirements behave the same with it on and off (n/a beyond the async variants listed).
- **Legacy mode** applies where the instance is created (mount, hydrate, render, misuse, effects, component bindings); the `hydratable`, CSP and render-result requirements do not depend on the mode of the component (n/a).

## 01-imperative-api.md

### api.mount.throw

- tests: `mount-throw` (C prod), `mount-throw-anchor` (C dev), `mount-throw-global-events` (C prod)
- positive: mount-throw (exception of a child instance script after sibling content)
- branches: exception from an instance script (mount-throw, mount-throw-global-events), exception from a template expression (mount-throw-anchor)
- boundary: target with content and an `anchor` (mount-throw-anchor), empty target (mount-throw-global-events)
- modes: C dev, C prod; S/H n/a (`mount` only)
- legacy: n/a (instantiation failure is mode-independent)

### api.mount.throw-cleanup

- tests: `mount-throw-global-events` (C prod; port of runtime-runes/event-global-mount-error-cleanup)
- positive: listeners of `svelte:window`, `svelte:document` and `svelte:body` are not called after mount throws

### api.mount.context-copy

- tests: `mount-context-copy` (C prod), `hydrate-context-copy` (H prod)
- positive: mount-context-copy; hydrate variant: hydrate-context-copy (also `getAllContexts` in a descendant)

### api.mount.multiple

- tests: `mount-multiple` (C prod), `mount-multiple-anchor` (C prod), `mount-unmount-repeated` (C prod; port of runtime-runes/mount-unmount-anchor)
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

- tests: `misuse-legacy-methods` (C dev), `misuse-legacy-methods-on` (C dev), `misuse-legacy-methods-set` (C dev), `misuse-legacy-methods-hydrate` (CH dev), `misuse-legacy-methods-legacy` (C dev, L)
- branches: `$set`, `$on`, `$destroy` (misuse-legacy-methods, -on, -set, -legacy); exports of `mount`, `hydrate` and `bind:this` (misuse-legacy-methods-hydrate)
- legacy: misuse-legacy-methods-legacy (methods next to the component's own exports)
- prod: n/a (implementation-defined, Annex E)

## 02-render.md

### api.render.props / api.render.props-default

- tests: `render-props` (S prod), `render-props-legacy` (S prod, L)
- positive and default: render-props; legacy (`export let`, `$$props`, `$:`): render-props-legacy
- boundary: explicit `undefined` prop takes the initial value (render-props-legacy)

### api.render.context / api.render.context-copy

- tests: `render-context` (S prod), `render-context-async` (S prod A)
- sync and awaited render; descendant rendered after an `await` (render-context-async)

### api.render.id-prefix

- tests: `render-id-prefix` (S prod), `render-id-prefix-boundaries` (S prod)
- positive: render-id-prefix
- boundary: empty prefix behaves as none, non-ASCII prefix, awaited render (render-id-prefix-boundaries)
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
- the awaited object outside async mode: not asserted (process-global async flag, see render-thenable)

### api.render.thenable / api.render.sync-mode-await / api.render.hashes / api.render.html-deprecated

- tests: `render-thenable` (S prod), `render-thenable-async` (S prod A), `render-hashes-sync` (S prod; expected failure, Annex F), `render-html-deprecated` (S prod A)
- hashes: synchronous read (render-hashes-sync), awaited without csp, with `csp.hash` but no inline script (render-thenable-async), with a script (hydratable-csp)

### api.render.throw

- tests: `render-throw` (S prod), `render-throw-async` (S prod A), `render-throw-template` (S prod)
- branches: instance script, template expression of a child inside `if` and `each` (render-throw-template), after `await` and rejected `await` expression (render-throw-async); read of `body`, `html`, `head`, and awaited result
- boundary: the same exception object propagates; a thrown string (render-throw-template)
- boundary-handled exceptions: 16-special-elements (`svelte:boundary` on the server)

### api.render.independent

- tests: `render-independent` (S prod)

## 03-server-rendering.md

### ssr.render.ondestroy-before-abort / ssr.render.ondestroy-throw / ssr.render.ondestroy-throw-failed

- tests: `ssr-ondestroy-abort-order` (S prod A), `ssr-ondestroy-throw` (S prod), `ssr-ondestroy-throw-async` (S prod A)
- sync read and awaited result for each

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

- tests: `ssr-single-pass` (S prod), `ssr-single-pass-blocks` (S prod)
- branches: attribute values, expression tags, `if` condition and the unrendered branch, `each` expression and items, `key` content (the key expression itself is not evaluated, key.server.no-evaluation)

### ssr.bind.rerender

- tests: `ssr-bind-rerender` (CSH prod), `ssr-bind-rerender-legacy` (CSH prod, L), `ssr-bind-rerender-nested` (CSH prod)
- legacy: `export let` with initial value (ssr-bind-rerender-legacy)
- interactions: chain of two bindings inside an `if` block (ssr-bind-rerender-nested)

## 04-hydrate.md

### api.hydrate.adopt / api.hydrate.interactive / api.hydrate.returns

- tests: `hydrate-adopt` (H prod), `hydrate-adopt-blocks` (H dev), `hydrate-adopt-legacy` (H prod, L)
- interactions: `if`, keyed `each`, `key`, snippets, child component with children, `svelte:element`, `{@html}`, top-level text (hydrate-adopt-blocks)
- dynamic: updates after hydration reuse adopted nodes (hydrate-adopt-blocks)
- legacy: `export let`, `$:`, `on:`, exported function (hydrate-adopt-legacy)

### api.hydrate.options

- tests: `hydrate-options` (H prod), `hydrate-transform-error` (H prod), `hydrate-context-copy` (H prod)

### api.hydrate.recover-intro

- tests: `hydrate-recover-intro` (H prod)

### api.hydrate.surrounding

- tests: `hydrate-surrounding` (H prod), `unmount-hydrated-surrounding` (H prod)

### api.hydrate.no-output / api.hydrate.no-output-no-recover

- tests: `hydrate-no-output` (H dev; empty target, foreign HTML, server output nested in an element, text), `hydrate-no-output-no-recover` (H prod)

### api.hydrate.mismatch-recover / api.hydrate.mismatch-no-recover

- tests: `hydrate-mismatch-recover` (H prod), `hydrate-mismatch-global-events` (H prod), `hydrate-mismatch-no-recover` (H prod)
- branches: crafted trailing node (hydrate-mismatch-recover), invalid HTML repaired by the parser (hydrate-mismatch-global-events)

### api.hydrate.recover-cleanup

- tests: `hydrate-mismatch-global-events` (H prod; port of runtime-runes/event-global-hydration-error-cleanup), `hydrate-recover-cleanup-exception` (H prod)
- branches: mismatch, user exception

### api.hydrate.user-exception / api.hydrate.user-exception-no-recover / api.hydrate.svelte-error

- tests: `hydrate-user-exception` (H prod), `hydrate-recover-cleanup-exception` (H prod), `hydrate-user-exception-no-recover` (H prod), `hydrate-svelte-error` (H prod)
- branches: mount after recovery succeeds or throws (hydrate-user-exception); `recover` true and false (hydrate-svelte-error)

## 05-hydration.md

### hydrate.text.repair

- tests: `hydrate-repair-text` (H dev), `hydrate-repair-text-empty` (H dev), `hydrate-repair-text-blocks` (H dev)
- boundary: empty server value, null client value (hydrate-repair-text-empty); non-ASCII strings and numbers (hydrate-repair-text-blocks)
- interactions: inside `if`, `each`, `key`, child component, rendered snippet (hydrate-repair-text-blocks)
- dynamic: update after repair (hydrate-repair-text)

### hydrate.attribute.repair

- tests: `hydrate-repair-attribute` (H dev), `hydrate-repair-attribute-added` (H dev), `hydrate-repair-attribute-primitives` (H dev; port of hydration/element-attribute-primitives, removes-undefined-attributes, element-attribute-removed, element-attribute-changed, input-value-changed)
- branches: changed value, added attribute, null and undefined (removal), spread key with undefined, `value`/`checked` properties, boolean spread attributes, numbers, NaN, -0, objects with `toString`, aria attributes; `src` exception (hydrate-repair-attribute)
- prod: the repair has no dev-specific part; the dev tests also assert the absence of warnings

### hydrate.html.kept / hydrate.html.update / hydrate.html.no-warning

- tests: `hydrate-html-kept` (H dev), `hydrate-html-kept-prod` (H prod); `hydrate-html-ignore` (H dev) for `html-tag.hydrate.warning`

### hydrate.effects

- tests: `hydrate-effects` (H prod), `hydrate-effects-legacy` (H dev, L)
- legacy: reactive statements, `afterUpdate`, compared with `mount` (hydrate-effects-legacy)

### hydrate.props-id

- tests: `hydrate-props-id` (H prod)

### hydrate.mismatch.warning / hydrate.mismatch.trailing

- tests: `hydrate-mismatch-recover` (H prod), `hydrate-mismatch-no-recover` (H prod), `hydrate-mismatch-warning-dev` (H dev), `hydrate-mismatch-global-events` (H prod)

## 06-hydratable.md

### api.hydratable.server.value / api.hydratable.server.same-key / api.hydratable.server.script

- tests: `hydratable-server-value` (SH prod A), `hydratable-server-value-dev` (S dev A), `hydratable-server-falsy-values` (SH prod A), `ssr-output-order` (S prod A)
- boundary: undefined, null, 0, empty string under the empty key, false, NaN (hydratable-server-falsy-values)

### api.hydratable.server.clobbering / api.hydratable.server.clobbering-equal

- tests: `hydratable-server-clobbering`, `hydratable-server-clobbering-promise`, `hydratable-server-clobbering-nested` (port of server-side-rendering/hydratable-clobbering-complicated), `hydratable-server-clobbering-promise-equal`, `hydratable-server-value-dev` (all S dev A)
- prod: n/a (no comparison in production mode; whether fn is called again is implementation-defined)

### api.hydratable.server.context / api.hydratable.server.async-context / api.hydratable.server.isolation

- tests: `hydratable-server-context` (outside any render), `hydratable-server-context-sync` (synchronous render), `hydratable-server-isolation` (S dev A; concurrent renders, function called after the render), `hydratable-server-async-context` (S prod A)

### api.hydratable.server.promise / api.hydratable.server.rejected / api.hydratable.server.unresolved

- tests: `hydratable-server-promise` (SH prod A), `hydratable-client-nested-promises` (H prod A), `hydratable-server-rejected` (S prod A), `hydratable-server-unresolved` (SH prod A), `hydratable-server-unresolved-nested` (SH prod A; ports of runtime-runes/hydratable-unused-keys and hydratable-unused-keys-nesting-partial)
- interactions: promise awaited only inside a boundary with a `pending` snippet (hydratable-server-unresolved-nested)

### api.hydratable.server.unserializable / api.hydratable.server.unserializable-promise

- tests: `hydratable-server-unserializable` (S prod A), `hydratable-server-unserializable-call` (S prod A), `hydratable-server-unserializable-promise` (S prod A)
- branches: function, symbol, class instance; caught by the caller and by a boundary

### api.hydratable.server.escape

- tests: `hydratable-server-escape` (SH prod A; covers runtime-runes/hydratable-script-escape: key, string and promise value)

### api.hydratable.csp.nonce / api.hydratable.csp.nonce-empty / api.hydratable.csp.hash / api.hydratable.csp.none

- tests: `hydratable-csp` (S prod A; ports of server-side-rendering/csp-nonce, csp-hash), `hydratable-csp-empty-nonce` (S prod A), `hydratable-server-value` (SH prod A)
- csp-config-error port: render-csp-invalid

### api.hydratable.client.transferred / api.hydratable.client.not-hydrating

- tests: `hydratable-client`, `hydratable-client-promise`, `hydratable-client-nested-promises` (ports of runtime-runes/hydratable, hydratable-complex-nesting, hydratable-promise-placeholder-collision), `hydratable-server-value`, `hydratable-server-falsy-values`, `hydratable-server-escape`, `hydratable-server-promise`, `hydratable-server-unresolved`, `hydratable-server-unresolved-nested`, `hydratable-client-mount` (all H, prod A unless noted)

### api.hydratable.client.missing-dev / api.hydratable.client.missing-prod

- tests: `hydratable-client-missing-dev` (H dev A; no script), `hydratable-client-missing-key-dev` (H dev A; script ran, key absent; port of runtime-runes/hydratable-error-on-missing), `hydratable-client` (H prod A)

## Samples of the reference test suite

Samples of `packages/svelte/tests` in the scope of this chapter and their disposition:

- Ported (cited above): runtime-runes/event-global-mount-error-cleanup, event-global-hydration-error-cleanup, mount-unmount-anchor, hydratable, hydratable-complex-nesting, hydratable-promise-placeholder-collision, hydratable-error-on-missing, hydratable-unused-keys, hydratable-unused-keys-nesting-partial, hydratable-script-escape; server-side-rendering/hydratable-clobbering, hydratable-clobbering-complicated, hydratable-unserializable, csp-hash, csp-nonce, csp-config-error; hydration/basic, top-level-text, standalone-component, claim-static, if-block, each-block, component, event-handler, dynamic-text, dynamic-text-changed, dynamic-text-nil, element-attribute-changed, element-attribute-added, element-attribute-removed, element-attribute-primitives, removes-undefined-attributes, input-value-changed, surrounding-whitespace (hydrate-surrounding).
- Specified by other chapters (not ported here): hydration/each-*, if-block-*, raw-*, html-tag-hydration, head-*, svelte-head-*, select and option samples, img-src-mismatch, ignore-mismatched-href, repair-mismatched-a-href, binding-input, boundary-*, dynamic-element-*, noscript, script, pre-first-node-newline, css-props-hmr, custom-element-*; runtime-runes/props-id-prefix (props chapter; its server part is render-id-prefix), error-boundary-hydrate-*, hydration-mismatch-error-boundary, hydrate-modified-input*, manual-mount and mount-props-updates (15-components, Annex B for `events`), async-* hydration samples (08-async).
- Not portable: samples that hydrate an `_override.html` with hand-written hydration markers (claim-comment, cloudflare-mirage-borking*, safari-borking*, text-empty*, whitespace-at-block-start, repairs-apparent-static-content): the markers are implementation-defined (Annex E).
