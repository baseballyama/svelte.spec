---
id: sec-annex-f
title: "Annex F (informative): Known defects of the reference implementation"
---

This annex lists the known deviations of the reference implementation, svelte 5.59.2, from this document. It adds no requirement. "Confirmed" below means confirmed by the review process of this document, not by the Svelte maintainers: these entries are proposals that have not been reported to or accepted by the Svelte project unless an entry says so. Every entry of the expected failures of the reference (`tests/adapters/reference.expected-failures.json`) is described here.

A deviation is listed as a **confirmed defect** if a review of the sources that were found (the commits and pull requests that introduced or changed the code, issues, documentation, tests of the reference implementation, earlier versions) supports it, and a second review, which tried to show that the behavior is intended, agreed. Which of these sources exist, and what they say, differs between the items; that no source speaks of intent is not by itself taken as evidence of a defect. That two tests of an entry show a similar symptom does not mean that one change would correct both; where this was tried, the entry says so. Where the behavior turned out to be intended, this document was corrected instead ([[ref:sec-annex-f-intended]]). Where the sources do not settle the question, the item is listed as unclear ([[ref:sec-annex-f-unclear]]). A consequence that was reproduced but not reviewed is marked as such. The proofs of Annex D.1 ([[ref:sec-annex-d-lean]]) hold for the specified algorithms under the abstractions that clause states; a deviation from a proved property is a defect if the algorithm expresses the intended behavior, which is why the model defects are reviewed like the others.

Each entry names the violated requirements, describes the behavior of the reference implementation, and gives a minimal reproduction, which is the source of one conformance test. The evidence is abridged: the NOTE next to the violated requirement has the details, including commits. The expected failures were also run against the main branch of the reference implementation at commit b3d8f3e68: all of them fail there too, except those of [[ref:sec-annex-f-fixed]]. The entries added in the last review were checked against main at commit 0dfc773fb (svelte 5.60.0) by reading the changed files or by running the tests. "No issue found" means that the searches of the reviews found no issue or pull request that reports the defect; they were not exhaustive.

## Confirmed defects {#sec-annex-f-confirmed}

### Source text {#sec-annex-f-chapter-01-source}

#### Re-exports are checked as local exports {#sec-annex-f-reexport}

Violates [[ref:source.export.reexport-not-local]]. An export specifier of a declaration with a `from` clause is checked against the local binding of the same name, so `export { d } from './x.js'` is rejected when the script has a derived (or reassigned state) named `d`, although the specifier does not refer to it.

Minimal reproduction (test `01-source/module-derived-reexport-same-name`):

```js
let d = $derived(1);
export { d } from './x.js';
```

- Expected failures: `01-source/export-derived-module-reexport-same-name`, `01-source/export-state-module-reexport-same-name`, `01-source/module-derived-reexport-same-name`.
- Evidence: sveltejs/svelte#14620 (issue sveltejs/svelte#14618) corrected the same confusion for another check of the same specifiers; the check was introduced for local exports by sveltejs/svelte#10728.
- Upstream: no issue found.

#### `export * as default` is accepted {#sec-annex-f-star-as-default}

Violates [[ref:source.export.star-as-default]]. `export * as default from '...'` in a component script is accepted. In the module script it is compiled to a module with two default exports, which fails to link; in the instance script the declaration is silently dropped.

Minimal reproduction (test `01-source/export-star-as-default`):

```svelte
<script module>
	export * as default from './a.js';
</script>
```

- Expected failures: `01-source/export-star-as-default`, `01-source/export-star-as-default-instance`.
- Evidence: Default exports of component scripts are rejected in every other form, including `export { x as default }` (sveltejs/svelte#14368, sveltejs/svelte#16447). For the instance script, the analysis skips `ExportAllDeclaration` with the comment "these can't exist inside `<script>` but TypeScript doesn't know that" (`2-analyze/index.js`, commit 1126ef318, sveltejs/svelte#17038), so the form was assumed to be rejected earlier; `export * from` and `export * as ns from` in the instance script are dropped through the same skip ([[ref:source.export.instance-reexport]] leaves their semantics implementation-defined).
- Upstream: no issue found.

#### Top-level `for await` generates an invalid program {#sec-annex-f-for-await}

Violates [[ref:source.tla.instance-experimental]], [[ref:source.tla.instance-legacy]], [[ref:source.tla.for-await]], [[ref:async.enable.required-tla]]. A `for await` statement at the top level of the instance script is accepted without `experimental.async` and emitted in a function that is not async, so the generated module does not parse. The output is invalid with the option too. In legacy mode (with `runes: false`, or with no `runes` option and no rune, which [[ref:mode.for-await]] makes legacy mode) it is accepted with and without `experimental.async`, where `legacy_await_invalid` or `experimental_async` is required, and the client and server output do not parse either.

Minimal reproduction (test `01-source/tla-for-await-instance`):

```svelte
<script>
	let r = $state(0);
	for await (const x of []) {}
</script>

<p>{r}</p>
```

- Expected failures: `01-source/tla-for-await-default-mode`, `01-source/tla-for-await-default-mode-async`, `01-source/tla-for-await-instance`, `01-source/tla-for-await-instance-legacy`, `08-async/ce-for-await-requires-option`, and the generated tests `90-formal-static/for-await-000`, `90-formal-static/for-await-001`, `90-formal-static/for-await-003`, `90-formal-static/for-await-005`, `90-formal-static/for-await-006`, `90-formal-static/for-await-007`, `90-formal-static/for-await-009`, `90-formal-static/for-await-011` ([[ref:sec-annex-d-static-tests]]).
- Evidence: The `experimental_async` error (sveltejs/svelte#15844) is documented for every top-level await; a maintainer wrote in the review of sveltejs/svelte#16521 that a top-level `for await` does not compile. A `for await` with an `await` in its body is rejected without the option. That the code is `experimental_async` is inferred. The only checks that raise `experimental_async` and `legacy_await_invalid` are in the visitor of `AwaitExpression` (`2-analyze/visitors/AwaitExpression.js`); nothing checks the `await` flag of a `for ... of` statement. If top-level `for await` were made to select runes mode and were supported, the source of `01-source/tla-for-await-default-mode-async` would be valid; the code required there follows [[ref:mode.for-await]], which matches the mode the reference determines.
- Upstream: support for top-level `for await` is undecided (review of sveltejs/svelte#16521).

### Markup {#sec-annex-f-chapter-02-markup}

#### Dynamic `''` renders a boolean attribute on the server {#sec-annex-f-attr-boolean-empty}

Violates [[ref:attr.server.boolean]]. For a boolean attribute whose dynamic value is `''`, server rendering emits the attribute, whereas the client sets the property to `''`, which makes the attribute absent. The same happens for `selected` of an `option` and for a `bind:checked` value of `''`. (The review found the client to be as intended and corrected the specification, so only the server mode is an expected failure.)

Minimal reproduction (test `02-markup/attr-boolean-empty-string`):

```svelte
<script>
	let { empty = '' } = $props();
</script>

<input required={empty} /><input required={''} /><input required="" />
```

- Expected failures: `02-markup/attr-boolean-empty-string [server]`.
- Evidence: A regression of 5.57.0 (sveltejs/svelte#18721).
- Upstream: sveltejs/svelte#19071 (open) restores the falsy check.

#### Bidirectional character warning depends on earlier tests {#sec-annex-f-bidi}

Violates [[ref:text.warning.bidi-js]]. String values in expressions are tested with a regular expression that has the `g` flag and keeps `lastIndex`, so a value can be missed after another value matched, also across compilations.

Minimal reproduction: the test `02-markup/bidi-js-two-strings`.

- Expected failures: `02-markup/bidi-js-two-strings`.
- Evidence: The warning (sveltejs/svelte#15893) is documented for every occurrence.
- Upstream: no issue found.

#### Empty class renders an empty attribute on the server {#sec-annex-f-class-empty}

Violates [[ref:attr.class.server]], [[ref:attr.class.static-empty]]. For an empty class String, server rendering outputs `class=""` when the value is a string literal or chunks that are folded to one, and when the element has a spread attribute; the client produces no class attribute, and hydration removes it. This is the `class` counterpart of [[ref:sec-annex-f-attr-boolean-empty]]: in both, only the server mode is an expected failure. Empty `style` values were not part of the decision and stay implementation-defined ([[ref:attr.style.server]]).

Minimal reproduction (test `02-markup/class-empty-literal`):

```svelte
<div class={''}></div><div {...{ class: '' }}></div>
```

- Expected failures: `02-markup/class-empty-literal [server]`, `02-markup/class-empty-server-forms [server]`.
- Evidence: The rule that omitted an empty class next to a spread attribute was removed by sveltejs/svelte#15418 (commit 30562b878); string literals are inlined into the output. Decided by a Svelte maintainer: a defect; the server must match the client.
- Upstream: no issue found.

#### Unknown code in a `svelte-ignore` before the script crashes {#sec-annex-f-ignore-script}

Violates [[ref:markup.ignore.unknown-code]]. In runes mode a `svelte-ignore` comment with an unknown code before the top-level script element makes the compiler throw an internal error without a code instead of emitting `unknown_code`.

Minimal reproduction (test `02-markup/ignore-script-element-unknown-code`):

```svelte
<p>{count}</p>

<!-- svelte-ignore foo_bar -->
<script>
	let count = 0;
</script>
```

- Expected failures: `02-markup/ignore-script-element-unknown-code`.
- Evidence: The comment is attached to the script without a source position (sveltejs/svelte#10714), which the warnings of sveltejs/svelte#11549 need. A crash on valid input is a defect.
- Upstream: sveltejs/svelte#19037 (open) fixes it.

#### `svg` and `math` siblings are created in the wrong namespace {#sec-annex-f-ns-svg-math}

Violates [[ref:ns.svg-root-element]]. When a root fragment contains both `svg` and `math` elements, or an `svg` element inside `math`, the client creates one of them in the namespace inferred for the fragment instead of its own. Server rendering is correct.

Minimal reproduction (test `02-markup/ns-math-after-svg`):

```svelte
<svg></svg><math><mi>x</mi></math>
```

- Expected failures: `02-markup/ns-math-after-svg [client]`, `02-markup/ns-svg-in-math`.
- Evidence: MathML namespaces were added by sveltejs/svelte#11387; the client output with `fragments: "tree"` (sveltejs/svelte#15538) and server rendering use the own namespace of each element.
- Upstream: no issue found.

#### Content that ends foreign content crashes the client {#sec-annex-f-ns-foreign-breakout}

Violates [[ref:ns.foreign-breakout.render]]. For an element whose start tag ends SVG or MathML content in the HTML parser (such as `b` inside an SVG `g` element, [[ref:sec-namespace-foreign-breakout]]), the client template, created by parsing HTML, has the element after the `svg` element, while the generated code walks the template as written. Mounting or hydrating such an element with dynamic content throws a `TypeError`.

Minimal reproduction (test `02-markup/ns-foreign-breakout`):

```svelte
<script>
	let n = $state(0);
</script>

<svg><g><b>{n}</b></g></svg>
```

- Expected failures: `02-markup/ns-foreign-breakout [client]`, `02-markup/ns-foreign-breakout [hydrate]`.
- Evidence: A crash on a source that the compiler accepts without a diagnostic. With the compile option `fragments: 'tree'` (sveltejs/svelte#15538) the same component mounts and updates (reproduced on 5.59.2). Elements that the HTML parser only moves into the HTML namespace (inside `desc`, `title`, `mi` and the other integration points) are rendered and updated in place. Whether such content is to be rendered or rejected with a compile error, as [[ref:sec-content-restrictions]] does for HTML content, is open.
- Upstream: no issue found.

#### Non-array value of a multiple select clears the selection {#sec-annex-f-select-multiple-value}

Violates [[ref:html.select.multiple-invalid]], [[ref:html.select.multiple-nullish]]. For a `select` with `multiple`, a `value` attribute is compiled to an assignment to the `value` property before the selection is updated, and the assignment converts the value to a String. A value that is not an array (a number, `null` or `undefined`, initially or after an update) therefore deselects every option, although the selection that follows keeps it.

Minimal reproduction (test `02-markup/select-multiple-invalid-number`):

```svelte
<select multiple value={123}><option selected>a</option><option>b</option></select>
```

- Expected failures: `02-markup/select-multiple-invalid-nullish [client]`, `02-markup/select-multiple-invalid-nullish [hydrate]`, `02-markup/select-multiple-invalid-number [client]`, `02-markup/select-multiple-invalid-number [hydrate]`, `02-markup/select-multiple-invalid-prod [client]`, `02-markup/select-multiple-invalid-prod [hydrate]`.
- Evidence: The comments of `select_option` ("If value is null or undefined, keep the selection as is", "If not an array, warn and keep the selection as is"), the text and documentation of the warning `select_multiple_invalid_value` ("The selection will be kept as is") and the binding ([[ref:bind.select.multiple-nullish]]) keep the selection. The assignment was introduced by sveltejs/svelte#10848 (commit efe85fcce) and kept by sveltejs/svelte#15326 (commit d8e78f7f5); the checks and the warning were added later by sveltejs/svelte#14816 (commit de8094910) for sveltejs/svelte#14815, an issue about a crash, and its sample checks only the warnings. Calling `select_option` alone keeps the selection (reproduced). The warning is also emitted in production mode, which the expected failures do not concern.
- Upstream: no issue found.

#### Implicitly closed elements are reported as self-closing {#sec-annex-f-self-closing}

Violates [[ref:markup.warning.self-closing]]. An element that is closed implicitly and whose content ends with `/` (followed by one code point) gives the self-closing warning although its tag is not written with `/`.

Minimal reproduction (test `02-markup/self-closing-implicit-close`):

```svelte
<div><p>x/y</div>
```

- Expected failures: `02-markup/self-closing-implicit-close`.
- Evidence: The warning (sveltejs/svelte#11114) is documented for self-closing tags only; the source position check assumes an explicit end.
- Upstream: no issue found.

#### `defaultValue` of a textarea is not rendered on the server {#sec-annex-f-textarea-default-value}

Violates [[ref:html.textarea.server-default-value]]. Server rendering omits `defaultValue` of a `textarea` and renders an empty element, so the content appears only after hydration.

Minimal reproduction (test `02-markup/textarea-server-default-value`):

```svelte
<textarea defaultValue="t"></textarea>
```

- Expected failures: `02-markup/textarea-server-default-value [server]`.
- Evidence: Server rendering of `defaultValue` for inputs is supported, and the omission for `textarea` is reported as a bug.
- Upstream: sveltejs/svelte#18446 (open issue); sveltejs/svelte#18771 and sveltejs/svelte#18911 (open pull requests).

#### Leading line feed of a dynamic textarea value is lost {#sec-annex-f-textarea-newline}

Violates [[ref:html.textarea.server]]. The line feed that protects a leading line feed from the HTML parser is added only if the first chunk of the value is static text, so the server-rendered value of `value={'\n' + x}` loses its first line feed.

Minimal reproduction (test `02-markup/textarea-server-newline-dynamic`):

```svelte
<textarea value={"\nx"}></textarea>
```

- Expected failures: `02-markup/textarea-server-newline-dynamic [server]`.
- Evidence: The protection was added by sveltejs/svelte#7280 (a requirement of the HTML parser). Static and dynamic values otherwise agree.
- Upstream: sveltejs/svelte#19073 (open) covers it.

#### Content after `command` crashes the client {#sec-annex-f-void-command}

Violates [[ref:markup.void.command]]. `command` is in the list of void element names of the reference, but the HTML parser does not treat it as void, so the template HTML of the client makes the nodes after `<command>` its children. The client then walks them as if they were siblings, and mounting or hydrating dynamic content after `<command>` throws a `TypeError` (reading `firstChild` in `only_child`).

Minimal reproduction (test `02-markup/void-command`):

```svelte
<script>
	let n = $state(0);
</script>

<div><command><span>{n}</span><button onclick={() => n++}>b</button></div>
```

- Expected failures: `02-markup/void-command [client]`, `02-markup/void-command [hydrate]`.
- Evidence: The name has been in `VOID_ELEMENT_NAMES` (`src/utils.js`) since the start of Svelte 5 (commit fe8a9ce31; deduplicated by sveltejs/svelte#12690, commit a45ad5df7), a leftover of earlier drafts of HTML; Svelte 4 created elements one at a time and did not meet the parser's restructuring. The reference's own tests contain no `command` element. The server output (no end tag) conforms; where the nodes end up in the DOM is implementation-defined (Annex E). Only the crash is a defect; an upstream fix may as well remove the name from the list.
- Upstream: no issue found.

#### Line feed after a comment at the start of `pre` is lost {#sec-annex-f-pre-newline-comment}

Violates [[ref:markup.whitespace.pre-newline]], [[ref:markup.whitespace.server]]. When the content of a `pre` element starts with a line feed, a comment and a second line feed, the second line feed is part of the content. The reference removes the first line feed and the comment and then writes the second line feed as the first character of the element, in the template of the client and in the server output, so the HTML parser drops it too. On the client the nodes of the template no longer match the compiled code, and mounting or hydrating a dynamic part of the content throws a `TypeError`; the server output parses without the line feed.

Minimal reproduction (test `02-markup/ws-pre-newline-after-comment`):

```svelte
<script>
	let x = $state(1);
</script>

<pre>
<!---->
<i>{x}</i></pre>
```

- Expected failures: `02-markup/ws-pre-newline-after-comment [client]`, `[server]`, `[hydrate]`, and the generated tests `90-formal-render-options/pw-009 [client]` and `[hydrate]` ([[ref:sec-annex-d-render-rows-options-command]]).
- Evidence: sveltejs/svelte#14922 ("fix: remove leading newline from `<pre>` contents", commit 77378688b) drops a first text node that is a single line feed, after the comments are removed, so the text node that follows becomes the first one; without the comment the two line feeds are one text node, which is written with both (test `02-markup/ws-pre-newline`, which passes). That the defect dates from that pull request is a reading of its diff, not a bisection. Found by the Lean model of [[ref:sec-annex-d-render-rows-options-command]].
- Upstream: no issue found.

### Scoping {#sec-annex-f-chapter-03-scoping}

#### Assignment checks ignore patterns and `for` heads {#sec-annex-f-assign-patterns}

Violates [[ref:scope.assign.each-item]], [[ref:scope.assign.props-id]], [[ref:scope.assign.snippet-param]], [[ref:scope.assign.patterns]]. Assigning to an each item (runes mode), a snippet parameter or the result of `$props.id()` through a destructuring pattern or the head of a `for`-`in` or `for`-`of` statement is accepted; the generated code either has no effect or fails to load.

Minimal reproduction (test `03-scoping/assign-snippet-param-pattern`):

```svelte
{#snippet s(p)}
	<button onclick={() => ([p] = [2])}>x</button>
{/snippet}
```

- Expected failures: `03-scoping/assign-each-item-for-of`, `03-scoping/assign-each-item-pattern`, `03-scoping/assign-props-id-destructure`, `03-scoping/assign-snippet-param-for-in`, `03-scoping/assign-snippet-param-pattern`, `09-control-flow/each-item-destructuring-assignment`, `10-template-tags/snippet-parameter-assignment-destructuring`, `10-template-tags/snippet-parameter-assignment-for-of`.
- Evidence: The checks (sveltejs/svelte#10428 and sveltejs/svelte#13592 for each items, sveltejs/svelte#11168 for snippet parameters, sveltejs/svelte#15185 for `$props.id()`) are documented for assignments without restriction to one form, and constants are checked in patterns.
- Upstream: no issue found.

#### `for` heads are not assignments to reactive bindings {#sec-annex-f-for-heads}

Violates [[ref:store.sub.assign-pattern]], [[ref:state.decl.for-head]], [[ref:props.reassign.for-head]]. A store subscription, a state variable or a prop as the head of a `for`-`in` or `for`-`of` statement is not treated as assigned. A state variable that is not assigned elsewhere is compiled to an ordinary variable and not updated; a store subscription or a prop becomes a call in the head (`for (a() of list)`), which throws a ReferenceError when the statement runs.

Minimal reproduction (test `04-state/assign-for-of-head`):

```svelte
<script>
	let a = $state(1);
	function run() {
		for (a of [2, 3]);
	}
</script>

<button onclick={run}>{a}</button>
```

- Expected failures: `03-scoping/store-sub-assign-for-of`, `04-state/assign-for-of-head [client]`, `04-state/assign-for-of-head [hydrate]`, `06-props/assign-for-of-head [client]`, `06-props/assign-for-of-head [hydrate]`, `06-props/assign-for-in-head [client]`, `06-props/assign-for-in-head [hydrate]`.
- Evidence: Plain and destructuring assignments of the same bindings are supported; `for (x of list)` is an ECMAScript assignment. The documentation says that state is updated "like you would update any other variable" and that a child can temporarily override a prop. The gap dates from the initial Svelte 5 compiler (commit fe8a9ce31) and is not a regression: Svelte 4.2.19 does not invalidate for such a head either. No statement that the form is unsupported was found. The causes overlap and are not one: the client transform visits the head as a read, and the analysis does not record it as an update. In experiments, correcting the former alone fixed the store test on the client only (the server needs a change of its own), and the state and prop tests needed both.
- Upstream: no issue found.

#### `{:catch}` name captures outer references {#sec-annex-f-await-catch}

Violates [[ref:scope.await]]. When a `{:catch}` name shadows an outer binding that is not reactive, references to the outer binding outside the catch branch read the wrong value on the client.

Minimal reproduction (test `03-scoping/await-scope-catch`):

```svelte
<script>
	let e = 'outer';
	let failing = Promise.reject(new Error('boom'));
</script>

{#await failing}
	<p>pending {e}</p>
{:catch e}
	<p>{e.message}</p>
{/await}

<p>{e}</p>
```

- Expected failures: `03-scoping/await-scope-catch [client]`, `03-scoping/await-scope-catch [hydrate]`.
- Evidence: sveltejs/svelte#13622 (issue sveltejs/svelte#13619) corrected the same leak for `{:then}`.
- Upstream: no issue found.

#### Class expression names are not bound {#sec-annex-f-class-expression}

Violates [[ref:scope.class-expression]], [[ref:scope.dollar.class-expression]]. The name of a class expression is not declared and is resolved as a reference in the enclosing scope. `class $foo {}` as an expression generates an invalid program, and a name equal to a state variable is rewritten on the client.

Minimal reproduction (test `03-scoping/class-expression-dollar-name`):

```svelte
<script>
	const c = class $C {
		static who() {
			return 'c';
		}
	};
</script>

<p>{c.who()}</p>
```

- Expected failures: `03-scoping/class-expression-dollar-name`, `03-scoping/class-expression-name-scope [client]`, `03-scoping/class-expression-name-scope [hydrate]`, and the generated tests `90-formal-static/class-name-000`, `90-formal-static/class-name-001`, `90-formal-static/class-name-002`, `90-formal-static/class-name-004`, `90-formal-static/class-name-013`, `90-formal-static/class-name-030`, `90-formal-static/class-name-031`, `90-formal-static/class-name-032`, `90-formal-static/class-name-034`, `90-formal-static/class-name-043`, `90-formal-static/class-name-060`, `90-formal-static/class-name-061`, `90-formal-static/class-name-062`, `90-formal-static/class-name-064`, `90-formal-static/class-name-073` ([[ref:sec-annex-d-static-tests]]).
- Evidence: Function expression names are declared, and the check of sveltejs/svelte#13261 was not extended to class expressions. Svelte 4 emitted a valid class. The remedy for names that start with `$` is open.
- Upstream: no issue found.

#### `$` name of a nested function with an equal parameter is accepted {#sec-annex-f-dollar-nested}

Violates [[ref:scope.dollar.runes-declarations]]. In runes mode a nested `function $f($f) {}` is accepted, because the declared name is looked up in the scope of the function itself and finds the parameter.

Minimal reproduction (test `03-scoping/dollar-prefix-runes-nested-function-param-same-name`):

```svelte
<script>
	function outer() {
		function $f($f) {}
	}
</script>
```

- Expected failures: `03-scoping/dollar-prefix-runes-nested-function-param-same-name`.
- Evidence: The check (sveltejs/svelte#13261) rejects the same declaration without the parameter.
- Upstream: no issue found.

#### Store name of a global reference is not checked to be an identifier {#sec-annex-f-store-global}

Violates [[ref:store.sub.global]]. `$1foo` is accepted and compiled to a subscription to `1foo`, which is not valid ECMAScript.

Minimal reproduction (test `03-scoping/store-global-not-identifier`):

```svelte
<script>
	let a = $state(0);
</script>

<p>{a}{$1foo}</p>
```

- Expected failures: `03-scoping/store-global-not-identifier`.
- Evidence: The generated code fails to load; only the first character is tested.
- Upstream: no issue found.

#### Store subscription as a rune argument in the module script is accepted {#sec-annex-f-store-module-rune}

Violates [[ref:store.sub.module-script]]. `$state($count)` in the module script does not give `store_invalid_subscription`; the generated module throws a ReferenceError.

Minimal reproduction (test `03-scoping/store-module-script-rune-argument`):

```svelte
<script module>
	import { writable } from 'svelte/store';
	const count = writable(0);
	const x = $state($count);
</script>

<p>{x}</p>
```

- Expected failures: `03-scoping/store-module-script-rune-argument`.
- Evidence: The check (sveltejs/svelte#10291) rejects every other position in the module script.
- Upstream: no issue found.

#### Each collection reference is checked in the wrong scope {#sec-annex-f-store-each}

Violates [[ref:scope.each]]. `{#each $items as items}` is rejected with `store_invalid_scoped_subscription`, although the collection is evaluated outside the scope of the item.

Minimal reproduction (test `03-scoping/store-scoped-each-collection`):

```svelte
<script>
	import { writable } from 'svelte/store';
	const items = writable([1, 2]);
</script>

{#each $items as items}
	<p>{items}</p>
{/each}
```

- Expected failures: `03-scoping/store-scoped-each-collection`.
- Evidence: Each collections are resolved in the outer scope everywhere else (sveltejs/svelte#11170, sveltejs/svelte#18803).
- Upstream: no issue found.

#### Store update expressions do not convert to a number {#sec-annex-f-store-update}

Violates [[ref:store.sub.update-expression]]. `$s++` on the string `'1'` sets `'11'`, and `--$s` on `'5'` sets `'5-1'`.

Minimal reproduction (test `03-scoping/store-sub-update-expression-non-number`):

```svelte
<script>
	import { quiet } from './store.js';
	const s = quiet('1', 's');
	const t = quiet('5', 't');
	const b = quiet(1n, 'b');
	const post = $s++;
	const pre = --$t;
	const big = $b++;
	console.log(typeof post, post, typeof pre, pre, typeof big, big);
</script>

<p>{$s} {$t} {$b}</p>
```

- Expected failures: `03-scoping/store-sub-update-expression-non-number`.
- Evidence: sveltejs/svelte#14485 (issue sveltejs/svelte#14484) and sveltejs/svelte#17767 treat wrong results of update expressions as bugs; ECMAScript applies ToNumeric.
- Upstream: no issue found.

#### Hoisted snippet collides with a module binding {#sec-annex-f-snippet-module-name}

Violates [[ref:scope.top-level-snippet-shadows-module]]. A top-level snippet that does not use instance state is emitted at module level even if the module script declares its name, so the generated module declares the name twice and does not load.

Minimal reproduction (test `03-scoping/top-level-snippet-shadows-module`):

```svelte
<script module>
	let greet = 'module';
</script>

{#snippet greet()}
	<p>snippet</p>
{/snippet}

{@render greet()}
```

- Expected failures: `03-scoping/top-level-snippet-shadows-module`, `03-scoping/top-level-snippet-vs-instance-import`.
- Evidence: Introduced with snippet hoisting (sveltejs/svelte#14315); sveltejs/svelte#18351 reports `declaration_duplicate` only for names that the instance script declares. The analysis then replaces the module binding with the snippet without a check, so a name declared by an instance import (which [[ref:scope.import-hoisting]] places in the module scope) collides in the same way; when the same snippet is not hoisted, it shadows the import (test `03-scoping/top-level-snippet-vs-instance-import-not-hoisted`).
- Upstream: no issue found.

#### Template folds a module binding shadowed by a snippet {#sec-annex-f-snippet-fold}

Violates [[ref:scope.top-level-snippet-shadows-module]], [[ref:scope.top-level-snippet]]. When the module script declares the name of a top-level snippet that is not hoisted, a template expression that reads a binding computed from that name in the instance script is replaced by a constant computed from the module declaration, while the instance script itself sees the snippet.

Minimal reproduction (test `03-scoping/top-level-snippet-shadows-module-script-read`):

```svelte
<script module>
	let s = 'module';
</script>

<script>
	let n = $state(1);
	const kind = typeof s;
</script>

{#snippet s()}
	<p>snippet {n}</p>
{/snippet}

{@render s()}
<i>{kind}</i>
```

The template renders `string`; the generated instance code evaluates `typeof s` with the snippet, so `kind` is `'function'`.

- Expected failures: `03-scoping/top-level-snippet-shadows-module-script-read`.
- Evidence: The output disagrees with the value of the binding it reads, whichever name resolution is intended. The static evaluation of an `Identifier` (`phases/scope.js`) looks the name up from the instance scope, which does not contain the snippet, and evaluates the initializer of the module binding because it is never updated. Not related to hoisting ([[ref:sec-annex-f-snippet-module-name]]).
- Upstream: no issue found.

#### TypeScript-only class elements are emitted {#sec-annex-f-ts-erasure}

Violates [[ref:ts.erase.declarations]]. Index signatures, abstract fields, and overload signatures of methods and constructors remain in the output, which is then not valid ECMAScript.

Minimal reproduction (test `03-scoping/ts-class-index-signature`):

```svelte
<script lang="ts">
	class A {
		[key: string]: unknown;
	}
	const a = new A();
</script>

<p>{typeof a}</p>
```

- Expected failures: `03-scoping/ts-class-index-signature`, `03-scoping/ts-erase-abstract-field`, `03-scoping/ts-erase-method-overload`.
- Evidence: sveltejs/svelte#15267 (issue sveltejs/svelte#15260), sveltejs/svelte#16154 (issue sveltejs/svelte#16152), sveltejs/svelte#14458 (issue sveltejs/svelte#14455) and sveltejs/svelte#16502 corrected sibling omissions.
- Upstream: no issue found.

#### Ambient namespaces are rejected {#sec-annex-f-ts-ambient}

Violates [[ref:ts.invalid.namespace]], [[ref:ts.erase.declarations]]. `declare global { var x: number }`, `declare namespace` with values, and dotted namespaces that contain only types are rejected, although they have no run-time effect.

Minimal reproduction (test `03-scoping/ts-declare-global-var`):

```svelte
<script lang="ts">
	declare global {
		var foo: number;
	}
</script>

<p>x</p>
```

- Expected failures: `03-scoping/ts-declare-global-var`, `03-scoping/ts-declare-namespace-ambient-values`, `03-scoping/ts-namespace-dotted-types-only`.
- Evidence: The test of the check (sveltejs/svelte#12982) is a namespace without `declare`, and its discussion says that `declare module` should be stripped.
- Upstream: no issue found.

#### Parameter properties with `override` are accepted {#sec-annex-f-ts-override}

Violates [[ref:ts.invalid.parameter-property]]. A parameter property declared with `override` only is accepted and silently loses its assignment.

Minimal reproduction (test `03-scoping/ts-parameter-property-override`):

```svelte
<script lang="ts">
	class B {}
	class A extends B {
		constructor(override x: number) {
			super();
		}
	}
</script>
```

- Expected failures: `03-scoping/ts-parameter-property-override`.
- Evidence: sveltejs/svelte#14153 (issue sveltejs/svelte#14152) fixed the same omission for `readonly`.
- Upstream: no issue found.

### State {#sec-annex-f-chapter-04-state}

#### Array length is not converted {#sec-annex-f-array-length}

Violates [[ref:state.array.length-coercion]]. `a.length = '0'` on a state proxy makes `a.length` the string `'0'` and leaves stale indices; `a.length = -1` and `a.length = NaN` do not throw a RangeError, but store the value as the length and remove every element.

Minimal reproduction (test `04-state/array-length-string`):

```js
export function run() {
	const a = $state([1, 2, 3]);
	a.length = '0';
	let threw = null;
	const b = $state([1, 2, 3]);
	try {
		b.length = 1.5;
	} catch (e) {
		threw = e instanceof RangeError;
	}
	return [a.length, 1 in a, JSON.stringify(a), threw, b.length, b[2]];
}
```

- Expected failures: `04-state/array-length-string`, `04-state/array-length-negative-throws [client]`, the generated tests `90-formal-reactivity-state-ext/length-000` to `length-005`, in which an object is assigned to the length and the reference stores it instead of calling its `valueOf` ([[ref:sec-annex-d-lean-state-ext]]), and the generated tests `90-formal-reactivity-state-int/length-fraction`, `length-nan`, `length-negative`, `length-string-bad`, `length-string-ok`, `length-too-large`, `length-valueof-bad` and `length-valueof-ok` (each `[client]`; [[ref:sec-annex-d-lean-state-int]]). In the last two an object is stored as a proxy length and its `valueOf` is called five times; a length of `2**32` later throws a RangeError of a `Map`, not of the array.
- Evidence: A state proxy is documented to behave like the array it wraps; sveltejs/svelte#12916 (commit 0812b1010) corrected another effect of assigning `length`. Only explicit assignments of values that are not valid lengths are affected; the results are array states that no ordinary array can be in, and the server, where the array is not a proxy, throws.
- Upstream: no issue found.

#### Truncating an array does not notify readers of its keys {#sec-annex-f-array-truncate-keys}

Violates [[ref:state.proxy.ownkeys]] (step 5.h of [[ref:sec-stateproxyset]]). Assigning a smaller `length` to an array state proxy removes elements, but an effect that read the keys with `Reflect.ownKeys` or `Object.getOwnPropertyNames`, which read only the version of the proxy, keeps the removed keys. `Object.keys` and `for`-`in` are not affected, since they also read the descriptor of each key.

Minimal reproduction (test `04-state/array-truncate-own-keys`):

```svelte
<script>
	let a = $state([10, 20, 30]);
	let keys = $state('');
	$effect(() => {
		keys = Reflect.ownKeys(a).join(',');
	});
</script>

<button onclick={() => (a.length = 1)}>truncate</button>
<output>{keys}</output>
```

After the click, the output is still `0,1,2,length`.

- Expected failures: `04-state/array-truncate-own-keys [client]`, `04-state/array-truncate-own-keys [hydrate]`. The generated tests `90-formal-reactivity-state-ext/length-000` and `length-002` to `length-005` also show this defect; they are listed under [[ref:sec-annex-f-array-length]].
- Evidence: The removal of the indices in the `set` trap (`proxy.js`) came with sveltejs/svelte#13026 (commit eebe42789, "properly handle proxied array length mutations"); it sets their sources to the missing value without incrementing the version, while the `deleteProperty` trap increments it, so removing an element with `delete` or `pop()` notifies the same reader. Found by the Lean model of Annex D.1 ([[ref:sec-annex-d-lean-values-ext]]). Unchanged on main (b3d8f3e68, from reading the `set` trap).
- Upstream: no issue found.

#### String keys that are not array indices change the length {#sec-annex-f-array-index-key}

Violates [[ref:state.array.length]] (step 10.a of [[ref:sec-stateproxyset]]). Assigning a String key that is not an array index but whose Number is an integer, such as `'01'`, `' 1 '`, `'1e1'` or `''`, to an array state proxy extends its length as if the key were that index; an ordinary array, and the array on the server, keep their length.

Minimal reproduction (test `04-state/array-non-index-key-length`):

```svelte
<script>
	let a = $state([]);
	a['01'] = 1;
	a['1e1'] = 1;
</script>

<output>{a.length}</output>
```

On the client the output is `11`; on the server it is `0`.

- Expected failures: `04-state/array-non-index-key-length [client]`, `04-state/array-non-index-key-length [hydrate]`.
- Evidence: The `set` trap of `proxy.js` converts the key with `Number(prop)` (since sveltejs/svelte#12916, commit 0812b1010); its comment says that it signals the change of `length` when "we have mutated an array directly", that is, when an index was assigned. ECMAScript extends the length of an array only for array indices. Found by the Lean model of Annex D.1 ([[ref:sec-annex-d-lean-values-ext]]). Unchanged on main (b3d8f3e68, from reading the `set` trap).
- Upstream: no issue found.

#### State in a `for` initializer is not transformed on the client {#sec-annex-f-state-for-init}

Violates [[ref:state.placement.valid]], [[ref:state.decl.read]], [[ref:state.decl.write]]. `for (let i = $state(0); ...)` is accepted, but the client output keeps `i` as the source object, so its reads and writes do not see the value; the server output is correct.

Minimal reproduction (test `04-state/placement-for-init-ok`):

```svelte
<script>
	let out = '';
	for (let i = $state(0); i < 2; i++) out += i;
</script>

<p>{out}</p>
```

- Expected failures: `04-state/placement-for-init-ok [client]`, `04-state/placement-for-init-ok [hydrate]`, `04-state/placement-for-init-dev [client]`, `04-state/placement-for-init-dev [hydrate]`.
- Evidence: The analysis accepts the declaration as a variable declaration; the client transform installs the state read and write transformers only for programs, blocks, static blocks and declaration tags, not for the scope of a `for` statement.
- Upstream: no issue found.

#### Defining `length` does not remove elements {#sec-annex-f-define-length}

Violates [[ref:state.proxy.define-value]], [[ref:state.array.truncate]]. `Object.defineProperty` with a new `length` on an array state proxy changes the length but keeps the elements at and above it.

Minimal reproduction (test `04-state/proxy-define-property-array-length-removes`):

```js
export function run() {
	const a = $state([1, 2, 3]);
	Object.defineProperty(a, 'length', { value: 1 });
	return [a.length, 1 in a, a[2], Object.keys(a)];
}
```

- Expected failures: `04-state/proxy-define-property-array-length-removes`.
- Evidence: The `defineProperty` trap only sets the length source, without the truncation of the `set` trap; ECMAScript defines `[[DefineOwnProperty]]` of `length` through [ArraySetLength](https://tc39.es/ecma262/#sec-arraysetlength). A cause different from [[ref:sec-annex-f-define-property]].
- Upstream: no issue found; sveltejs/svelte#19065 (open) changes the same trap without handling `length`.

#### Development equality methods do not find the source array {#sec-annex-f-equality-array}

Violates [[ref:state.dev.equality-operator]], [[ref:state.dev.equality-array-methods]]. In development mode the array behind a state proxy is wrapped in a further proxy, so comparing the state proxy with its source array, or searching for it, gives neither the result nor the warning.

Minimal reproduction (test `04-state/dev-equality-array-target`):

```svelte
<script>
	const arr = [1];
	const pa = $state(arr);
	const obj = {};
	const po = $state(obj);
</script>

<button onclick={() => console.log(pa === arr, [pa].includes(arr))}>compare</button>
```

- Expected failures: `04-state/dev-equality-array-target`.
- Evidence: A regression of 5.36.3 (sveltejs/svelte#16389).
- Upstream: no issue found.

#### Ownership warning uses the local name of a prop {#sec-annex-f-ownership-renamed}

Violates [[ref:state.dev.ownership-mutation]]. For a renamed prop the ownership check looks up the local name, so the warning is missing, or false when another prop has that name.

Minimal reproduction (test `04-state/dev-ownership-mutation-renamed`):

`main.svelte`:

```svelte
<script>
	import Counter from './Counter.svelte';

	let object = $state({ count: 0 });
</script>

<Counter {object} />
```

`Counter.svelte`:

```svelte
<script>
	let { object: renamed } = $props();
</script>

<button onclick={() => (renamed.count += 1)}>{renamed.count}</button>
```

- Expected failures: `04-state/dev-ownership-mutation-renamed`, `06-props/props-mutate-warning-renamed` (also violates [[ref:props.mutate.warning]]), and the generated tests `90-formal-reactivity-rows-04-06/ownership-renamed-unbound` (no warning) and `ownership-renamed-bound-shadowed` (a false warning: the prop is bound, but an unbound prop has the local name; also violates [[ref:state.dev.ownership-mutation-bound]]), each `[client]` and `[hydrate]` ([[ref:sec-annex-d-lean-rows-04-06]]).
- Cause: the compiler passes the prop name (`binding.prop_alias`) to `create_ownership_validator`, which uses the first element of the path, the local name, both for `is_bound_or_unset` and for the walk.
- Evidence: The validator (sveltejs/svelte#15678) receives the prop name separately and uses it in the message only.
- Upstream: no issue found.

#### State field checks confuse field names {#sec-annex-f-state-fields}

Violates [[ref:state.field.invalid-assignment-field-identifier-key]], [[ref:state.field.invalid-assignment-field-after]], [[ref:state.field.static-same-name]]. `[x] = 1` and `static x = 1` are treated as the field `x`: before `x = $state(0)` they are rejected, and after it the client drops them, as it drops `['x'] = 1`.

Minimal reproduction (test `04-state/field-static-same-name`):

```js
export class A {
	static x = 1;
	x = $state(0);
}
```

- Expected failures: `04-state/field-computed-identifier-key-ok`, `04-state/field-computed-literal-after-kept [client]`, `04-state/field-computed-literal-after-kept [hydrate]`, `04-state/field-static-after-kept [client]`, `04-state/field-static-after-kept [hydrate]`, `04-state/field-static-same-name`.
- Evidence: Static and instance members are separate properties, which sveltejs/svelte#16526 (issue sveltejs/svelte#16524) established for `duplicate_class_field`. Both lookups ignore `static` and `computed` since sveltejs/svelte#15820 (commit d103adff9), but they are two: the analysis (`PropertyDefinition.js`) rejects, the client transform (`ClassBody.js`) drops. In experiments, a correction of one fixed no test of the other, and within the latter the static and the literal-key tests needed a condition each. The drop is a regression of 5.31.0: 5.30.2 keeps both fields, and the server still keeps the fields of the two tests. (The server drops `static x = 1` after `x = $derived(0)`; no test.) sveltejs/svelte#16502 rejects a later `x = 1` with `duplicate_class_field` and leaves computed keys out without a stated reason, so that `['x'] = 1` must be kept rests on ECMAScript, the server and 5.30.2.
- Upstream: no issue found.

#### Rune in `return` of a constructor is accepted {#sec-annex-f-constructor-return}

Violates [[ref:state.placement.constructor-return]], [[ref:derived.placement.invalid]]. `return this.x = $state(0)` (and `$derived`) is accepted, but the field is not registered, so the internal source object becomes the value.

Minimal reproduction (test `04-state/placement-constructor-return`):

```js
export class A {
	constructor() {
		return (this.x = $state(0));
	}
}
```

- Expected failures: `04-state/placement-constructor-return`, `05-derived-effects/derived-placement-constructor-return`, and the generated tests `90-formal-static-int/state--ctor-return`, `state-raw--ctor-return`, `derived--ctor-return` and `derived-by--ctor-return` ([[ref:sec-annex-d-static-modrunes]]).
- Evidence: Constructor assignments (sveltejs/svelte#15820) are documented as statements of the constructor; nested positions are rejected.
- Upstream: no issue found.

#### State declared in a static block is not referenced locally {#sec-annex-f-static-block-local}

Violates [[ref:state.warn.referenced-locally]], [[ref:derived.referenced-locally]]. A state or derived variable declared and read in the same class static block of a Svelte module does not cause `state_referenced_locally`, although a static block is not a function for this purpose and a read of a top-level state variable in a static block does warn.

Minimal reproduction (test `90-formal-static-int/state--static-block`, `main.svelte.js`):

```js
export class C {
	static {
		let x = $state(0);
		console.log(x);
	}
}
```

- Expected failures: the generated tests `90-formal-static-int/state--static-block`, `state-raw--static-block`, `derived--static-block` and `derived-by--static-block` ([[ref:sec-annex-d-static-modrunes]]).
- Evidence: sveltejs/svelte#19335 (commit ed33e3f7e, first released in 5.59.2) gave a static block a scope of its own, created with `scope.child()`, which adds one to the function depth of the bindings declared in it; the check (`2-analyze/visitors/Identifier.js`) compares that depth with the function depth of the visitor, which a static block does not increase. Before that change such bindings were declared in the enclosing scope, and the pull request is about run-time scoping only.
- Upstream: no issue found.

#### `Object.defineProperty` does not behave like an assignment {#sec-annex-f-define-property}

Violates [[ref:state.proxy.define-value]]. Defining a new property on a state proxy stores the value without a proxy and does not notify readers of the keys, unlike redefining it. Defining a key again after it was deleted does not notify readers of the keys either: the existing source of the key is written without incrementing the version ([[ref:state.proxy.ownkeys]], steps 6 and 8 of [[ref:sec-stateproxydefineownproperty]]). Defining an index beyond the length of a state array does not change its `length` either ([[ref:state.array.length]]; step 8 of [[ref:sec-stateproxydefineownproperty]] performs step 10.a of [[ref:sec-stateproxyset]]), so an effect that read the length does not run again.

Minimal reproduction (test `04-state/proxy-define-property-as-set`):

```js
import { flushSync } from 'svelte';

export function run() {
	const log = [];
	const raw = { n: 1 };
	const s = $state({ a: 1 });
	const stop = $effect.root(() => {
		$effect(() => {
			log.push(Object.keys(s).join(','));
		});
	});
	flushSync();
	Object.defineProperty(s, 'b', { value: raw, writable: true, enumerable: true, configurable: true });
	flushSync();
	stop();
	return [log, s.b !== raw];
}
```

- Expected failures: `04-state/proxy-define-property-as-set`, the generated tests `90-formal-reactivity-state-ext/define-000` to `define-005`, `frozen-001` and `frozen-002` ([[ref:sec-annex-d-lean-state-ext]]), `90-formal-reactivity-rows-04-06/define-new-key-own-keys [client]` and `[hydrate]` (an effect that read `Reflect.ownKeys` does not run again, [[ref:sec-annex-d-lean-rows-04-06]]), `90-formal-reactivity-rows-04-06-gaps/define-index-beyond-length [client]` and `[hydrate]` (`Object.defineProperty(a, 3, { value: 9 })` on `$state([1])` does not re-run an effect that read `a.length`, [[ref:sec-annex-d-lean-rows-04-06-gaps]]), and `90-formal-reactivity-rows-04-06-fin/define-deleted-key-own-keys [client]` and `[hydrate]` (after `delete o.b`, defining `b` again does not re-run an effect that read `Reflect.ownKeys(o)`, [[ref:sec-annex-d-lean-rows-04-06-fin]]).
- Evidence: sveltejs/svelte#12916 introduced the write path for existing keys. For a deleted key, the `else` branch of the `defineProperty` trap (`proxy.js`, line 147 at commit b3d8f3e68) only calls `unchecked_set` on the existing source, which holds the deleted marker, and does not call `unchecked_increment(version)`, which the `deleteProperty` trap calls.
- Upstream: sveltejs/svelte#19065 (open), whose diff also increments the version when the source held the deleted marker, with a test of this case.

#### Assigning an inherited key is ignored {#sec-annex-f-inherited-key}

Violates [[ref:state.proxy.set-inherited-key]]. `obj.toString = f` on a state proxy has no effect.

Minimal reproduction (test `04-state/proxy-set-inherited-key`):

```js
export function run() {
	const s = $state({});
	s.toString = () => 'custom';
	s.constructor = 5;
	const list = $state([1]);
	const map = () => 'mapped';
	list.map = map;
	return [String(s), s.constructor, Object.keys(s).join(','), list.map === map];
}
```

- Expected failures: `04-state/proxy-set-inherited-key`, and the generated tests `90-formal-reactivity-state-ext/inherited-000` to `inherited-005` ([[ref:sec-annex-d-lean-state-ext]]).
- Evidence: A state proxy is documented to behave like the object it wraps; until sveltejs/svelte#12916 such writes reached the target.
- Upstream: sveltejs/svelte#18942 (open issue) and sveltejs/svelte#18953 (open pull request).

#### Rune reference as a call argument is accepted {#sec-annex-f-rune-argument}

Violates [[ref:state.rune.missing-parentheses-argument]]. `f($state)` is accepted and reads a global variable at run time, because only the kind of the parent node is checked.

Minimal reproduction (test `04-state/rune-as-call-argument`):

```svelte
<script>
	let count = $state(0);
	console.log($state);
</script>
```

- Expected failures: `04-state/rune-as-call-argument`, and the generated test `90-formal-static-int/other--bare-argument` (`console.log($effect)` in a Svelte module, [[ref:sec-annex-d-static-modrunes]]).
- Evidence: The documentation (sveltejs/svelte#18589) says that runes are not values and cannot be passed as arguments.
- Upstream: no issue found.

#### `$state.snapshot` in a declaration does not copy on the server {#sec-annex-f-snapshot-server}

Violates [[ref:state.snapshot.server-declaration]]. `let s = $state.snapshot(e)` is compiled for the server as `let s = e`, so later mutations are visible through the snapshot.

Minimal reproduction (test `04-state/snapshot-server-declaration`):

```svelte
<script>
	const data = $state({ count: 1 });
	const copy = $state.snapshot(data);
	data.count = 2;
</script>

<p>{copy.count} {data.count}</p>
```

- Expected failures: `04-state/snapshot-server-declaration`.
- Evidence: sveltejs/svelte#12413 made snapshots copy on the server in other positions; sveltejs/svelte#18809 (issue sveltejs/svelte#18808) corrected the same transformation for another rune.
- Upstream: sveltejs/svelte#18996 (open) covers it.

#### `state_unsafe_mutation` is skipped after a legacy component was loaded {#sec-annex-f-unsafe-mutation}

Violates [[ref:state.unsafe-mutation.mode]], [[ref:state.unsafe-mutation.derived]]. In production, code of a runes component that has no component context runs as legacy-mode code once any legacy component was loaded, and the check is skipped.

Minimal reproduction (test `04-state/unsafe-mutation-legacy-loaded`):

`main.svelte`:

```svelte
<script>
	// importing a legacy-mode component loads the legacy runtime; this component has no
	// component context of its own (no effect, no props), and is still in runes mode
	import Legacy from './Legacy.svelte';

	let count = $state(0);
	let other = $state(0);
	let doubled = $derived.by(() => {
		other = count;
		return count * 2;
	});
	const initial = doubled;
</script>

<p>{initial}</p>
```

`Legacy.svelte`:

```svelte
<svelte:options runes={false} />

<p>legacy</p>
```

- Expected failures: `04-state/unsafe-mutation-legacy-loaded`.
- Consequence: the same flag also turns off the re-run of an effect that invalidated itself with its own write in module code (reproduced, not reviewed). The generated tests of the reactivity machine (`90-formal-reactivity-machine`, [[ref:sec-annex-d-lean-machine-ext]]) run each in a worker of its own (`isolate: true`) so that a legacy component loaded by another test of the same worker does not change them.
- Evidence: The omission of the context is an optimization without intended semantics (sveltejs/svelte#11319, sveltejs/svelte#14180); sveltejs/svelte#16211 states which mode applies to module code.
- Upstream: no issue found.

### Derived state and effects {#sec-annex-f-chapter-05-derived-effects}

#### Literal-key derived in a constructor throws on the server {#sec-annex-f-derived-literal-key}

Violates [[ref:derived.server]], [[ref:derived.class-field]]. `this['x'] = $derived(...)` in a constructor throws a TypeError during server rendering.

Minimal reproduction (test `05-derived-effects/derived-field-literal-key-server`):

```js
let n = $state(1);

export class A {
	constructor() {
		this['x'] = $derived(n * 2);
	}
}

export function run() {
	const a = new A();
	console.log(a.x);
	n = 2;
	console.log(a.x);
}
```

- Expected failures: `05-derived-effects/derived-field-literal-key-server`.
- Evidence: Literal keys are supported by sveltejs/svelte#15820; the server handled them until sveltejs/svelte#16051 excluded computed members. The client is correct.
- Upstream: no issue found.

#### Override equal to the stale value is discarded {#sec-annex-f-override-stale}

Violates [[ref:derived.override]], [[ref:derived.override.stale]]. Assigning to a derived whose dependencies have changed compares with the stale value: if they are equal the assignment is lost.

Minimal reproduction (test `05-derived-effects/derived-override-stale-equal`):

```svelte
<script>
	let n = $state(5);
	let d = $derived(n);
	function go() {
		console.log(d);
		n = 6;
		d = 5;
		console.log(d);
	}
</script>

<button onclick={go}>go</button>
<p>{d}</p>
```

The defect also reaches the properties of a custom element, whose accessors assign the derived of the prop ([[ref:sec-annex-d-elements-findings]]): with `let { flag = true } = $props()` reflected as a `"Boolean"`, `el.removeAttribute('flag'); el.flag = true;` with no read in between leaves `el.flag` false and the attribute absent, contradicting [[ref:ce.prop.set-sync]] (test `19-custom-elements/prop-set-after-attribute-removed`).

- Expected failures: `05-derived-effects/derived-override-stale-equal`, `19-custom-elements/prop-set-after-attribute-removed [client]`, and the generated tests `90-formal-reactivity-machine/override-stale-00` to `override-stale-02` ([[ref:sec-annex-d-lean-machine-ext]]).
- Evidence: Overrides were added by sveltejs/svelte#15592; the reference signals tests and a sample of sveltejs/svelte#19030 assert that an assignment to a dirty derived is kept.
- Upstream: sveltejs/svelte#19057 (open issue) and sveltejs/svelte#19059 (open pull request).

#### Override with `null` or `undefined` is discarded on the server {#sec-annex-f-override-undefined}

Violates [[ref:derived.server.override]], [[ref:derived.override]]. During server rendering, a derived that was assigned `undefined` or `null` is evaluated again and yields the computed value, because the read is `updated_value ?? get_value()`.

Minimal reproduction (test `05-derived-effects/derived-override-undefined`):

```svelte
<script>
	let n = $state(1);
	let d = $derived(n * 2);
	d = undefined;
</script>

<p>{String(d)}</p>
```

- Expected failures: `05-derived-effects/derived-override-undefined [server]`, `05-derived-effects/derived-override-null [server]`.
- Evidence: Introduced for variables by sveltejs/svelte#17674, which states that it preserves the previous behavior, and for class fields by sveltejs/svelte#15964.
- Upstream: no issue found.

#### `$derived` of a call without arguments reads the callee eagerly {#sec-annex-f-derived-unthunk}

Violates [[ref:derived.lazy.expression]], [[ref:derived.lazy]], [[ref:derived.class-field]]. `$derived(f())` is compiled to a derived whose function is `f` itself, so `f` is read when the declaration (or the class field) is evaluated: a later reassignment of `f` is ignored, and a `const f` declared after the derived throws a ReferenceError.

Minimal reproduction (test `05-derived-effects/derived-expression-callee-lazy`):

```svelte
<script>
	let count = $state(0);
	let get = () => 'first ' + count;
	let d = $derived(get());
	get = () => 'second ' + count;
</script>

<button onclick={() => count++}>{d}</button>
```

- Expected failures: `05-derived-effects/derived-expression-callee-lazy`, `05-derived-effects/derived-expression-callee-lazy-class-field`, `05-derived-effects/derived-expression-callee-tdz`.
- Evidence: The documentation says that `$derived(expression)` is equivalent to `$derived.by(() => expression)`. The rewrite (`unthunk` in the builders, since the initial Svelte 5 compiler) was removed from template expressions as a bug by sveltejs/svelte#17938 (commit 32a48ed17, issue sveltejs/svelte#17404); derived declarations still use it on client and server.
- Upstream: no issue found.

#### Declarations initialized with `$effect.pending()` are dropped {#sec-annex-f-pending-declaration}

Violates [[ref:effect.pending]]. `const p = $effect.pending()` is omitted from the output; later references throw on the client and render empty on the server.

Minimal reproduction (test `05-derived-effects/effect-pending-declaration`):

```svelte
<script>
	$effect(() => {
		const p = $effect.pending();
		console.log('effect', p);
	});
	function get() {
		const q = $effect.pending();
		return q;
	}
</script>

<p>{get()}</p>
```

- Expected failures: `05-derived-effects/effect-pending-declaration`.
- Evidence: An omission of sveltejs/svelte#15844; sveltejs/svelte#18809 corrected the same list for another rune.
- Upstream: sveltejs/svelte#18996 (open).

#### Untracked `$effect.pending()` throws a TypeError {#sec-annex-f-pending-untracked}

Violates [[ref:effect.pending]]. `$effect.pending()` at the top level of the instance script throws a TypeError on the client, because the reactive count is created only for a tracked call.

Minimal reproduction (test `05-derived-effects/effect-pending-untracked`):

```svelte
<script>
	console.log('script', $effect.pending());
</script>
```

- Expected failures: `05-derived-effects/effect-pending-untracked [client]`, `05-derived-effects/effect-pending-untracked [hydrate]`.
- Evidence: The call is accepted by the compiler and the count has a defined value (sveltejs/svelte#15844). Only the crash is certain.
- Upstream: no issue found.

### Props and other runes {#sec-annex-f-chapter-06-props}

#### `$host()` alone throws {#sec-annex-f-host}

Violates [[ref:host.value]]. In production, `$host()` in a component without another use of the props object throws a ReferenceError.

Minimal reproduction (test `06-props/host-only-rune`):

`main.svelte`:

```svelte
<script>
	import './Element.svelte';
</script>

<x-props-host-only></x-props-host-only>
```

`Element.svelte`:

```svelte
<svelte:options customElement="x-props-host-only" />

<script>
	const host = $host();
	console.log(host.localName);
</script>

<p>content</p>
```

- Expected failures: `06-props/host-only-rune`.
- Evidence: sveltejs/svelte#12775 (issue sveltejs/svelte#12771) corrected the same ReferenceError with another cause.
- Upstream: no issue found.

#### `$inspect` in a value position {#sec-annex-f-inspect-value}

Violates [[ref:inspect.value]], [[ref:inspect.with.init]]. In production `const x = $inspect(a)`, a template expression with `$inspect(a)` and a member call such as `$inspect(a).foo()` compile to an invalid program; in server development mode `$inspect(a).with(cb)` in a declarator evaluates to `cb` without calling it.

Minimal reproduction (test `06-props/inspect-expression-value`):

```svelte
<script>
	let count = $state(0);
	const result = $inspect(count);
</script>

<p>{typeof result}</p>
```

- Expected failures: `06-props/inspect-expression-value [client]`, `06-props/inspect-expression-value [hydrate]`, `06-props/inspect-expression-value [server]`, `06-props/inspect-with-declarator-dev`, `06-props/inspect-member-call-production`.
- Evidence: `$inspect` is accepted in expression positions (sveltejs/svelte#9838, sveltejs/svelte#12780); sveltejs/svelte#13127 (issue sveltejs/svelte#13121), sveltejs/svelte#17407 (issue sveltejs/svelte#17406) and sveltejs/svelte#17943 (issue sveltejs/svelte#17514) corrected neighbouring cases.
- Upstream: no issue found.

#### Writes in an `$inspect` callback call it again {#sec-annex-f-inspect-reentrant}

Violates [[ref:inspect.with.update]]. In development mode, a write in the callback of `$inspect(...).with` to state that the callback created itself (allowed by [[ref:state.unsafe-mutation.eager]]) calls the callback again from inside the write, so one change of the inspected value calls the callback with `"update"` again and again (hundreds of times in the test, until the call stack overflows) instead of once.

Minimal reproduction (test `90-formal-reactivity-state-int/inspect-mutation-local`, development mode):

```svelte
<script>
	let n = $state(0);
	$inspect(n).with((kind) => {
		console.log(kind);
		const q = $state({ a: 0 });
		q.a = 1;
	});
</script>

<button onclick={() => n++}>{n}</button>
```

- Expected failures: `90-formal-reactivity-state-int/inspect-mutation-local [client]` ([[ref:sec-annex-d-lean-state-int]], where `inspect_update_sync` proves that the specified eager run calls the callback exactly once).
- Evidence: `run_eager_effects` (`reactivity/sources.js`) clears the set of eager effects only after its loop, and the write in the callback flushes the eager effects again (`Batch.capture` in `reactivity/batch.js`), so the effect that is running is found dirty and run again. The set and its `clear()` after the loop come from sveltejs/svelte#12065 (commit 69ee547c2) and sveltejs/svelte#17004 (commit c08ecba1b); main at commit b3d8f3e68 is unchanged. A write to state that the callback did not create throws `state_unsafe_mutation` instead, so the loop needs state created in the callback.
- Upstream: no issue found (sveltejs/svelte#10177 is a loop through bound props).

#### String-keyed `$$` props are accepted {#sec-annex-f-props-illegal}

Violates [[ref:props.early.illegal-name]]. `let { '$$slots': s } = $props()` is accepted, which exposes implementation-reserved props.

Minimal reproduction (test `06-props/props-illegal-name-string-key`):

```svelte
<script>
	let { '$$foo': foo } = $props();
</script>
```

- Expected failures: `06-props/props-illegal-name-string-key`.
- Evidence: sveltejs/svelte#12207 (issue sveltejs/svelte#12184) added the check to prevent exactly this access.
- Upstream: no issue found.

#### Numeric keys stay on the rest props {#sec-annex-f-rest-numeric}

Violates [[ref:props.rest.contents]]. `let { 1: one, ...rest } = $props()` leaves `1` on `rest` on the client; the server excludes it.

Minimal reproduction (test `06-props/props-rest-numeric-key`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';

	const p = { 1: 'one', y: 'y' };
</script>

<Child {...p} />
```

`Child.svelte`:

```svelte
<script>
	let { 1: one, ...rest } = $props();
</script>

<p>{one}|{JSON.stringify(Object.keys(rest))}|{String(rest[1])}|{1 in rest}</p>
```

- Expected failures: `06-props/props-rest-numeric-key [client]`, `06-props/props-rest-numeric-key [hydrate]`.
- Evidence: Numeric keys are supported (sveltejs/svelte#10854, sveltejs/svelte#11539, sveltejs/svelte#12683); other uses of the key convert it (sveltejs/svelte#16898).
- Upstream: no issue found.

#### Member reads of reassigned rest props read the props {#sec-annex-f-props-member-read}

Violates [[ref:props.rest.reassign]]. After a rest props binding (or `let props = $props()`) is reassigned, a member read such as `rest.x` on the client still reads the props of the component; the server reads the new object.

Minimal reproduction (test `06-props/props-rest-reassign-member-read`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child x="p" />
```

`Child.svelte`:

```svelte
<script>
	let { ...rest } = $props();

	function read() {
		return rest.x;
	}

	rest = { x: 'new' };
	console.log(read());
</script>
```

- Expected failures: `06-props/props-rest-reassign-member-read [client]`, `06-props/props-rest-reassign-member-read [hydrate]`, `06-props/props-identifier-reassign-member-read [client]`, `06-props/props-identifier-reassign-member-read [hydrate]`.
- Evidence: The rewrite of member reads to the props object (sveltejs/svelte#12201, a performance change) does not check whether the binding is reassigned; sveltejs/svelte#16898 corrected another case in which it changed the meaning of a program. Reassigning props is documented.
- Upstream: the issue search was incomplete; no issue found.

#### Prop with the empty key is read under the local name {#sec-annex-f-props-empty-key}

Violates [[ref:props.read.value]], [[ref:props.decl.rename]]. On the client `let { '': empty } = $props()` reads the prop `empty` instead of the prop whose key is the empty string.

Minimal reproduction (test `06-props/props-read-empty-string-key`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child {...{ '': 'e', empty: 'wrong' }} />
```

`Child.svelte`:

```svelte
<script>
	let { '': empty } = $props();
</script>

<p>[{empty}]</p>
```

- Expected failures: `06-props/props-read-empty-string-key [client]`, `06-props/props-read-empty-string-key [hydrate]`.
- Evidence: One place of the client transform tests the key for truthiness, every other use of the key and the server test it for nullishness (since sveltejs/svelte#9900, carried over by sveltejs/svelte#12780).
- Upstream: no issue found.

### Reactivity {#sec-annex-f-chapter-07-reactivity}

#### A throwing `flushSync` callback blocks all later flushes {#sec-annex-f-flushsync-throws}

Violates [[ref:batch.flushsync.callback-throws]]. When the callback of `flushSync` throws after a write, the batch stays current without a scheduled flush, and later writes join it, so nothing is flushed until the next `flushSync()` or `tick()`.

Minimal reproduction (test `07-reactivity/flushsync-callback-throws-pending-flushed`):

```svelte
<script>
	import { flushSync } from 'svelte';
	let a = $state(0);
	function go() {
		try {
			flushSync(() => {
				a++;
				throw new Error('fn failed');
			});
		} catch (e) {
			console.log('caught ' + e.message + ' ' + document.querySelector('p').textContent);
		}
	}
</script>

<button onclick={go}>go</button>
<p>{a}</p>
```

- Expected failures: `07-reactivity/flushsync-callback-throws-pending-flushed`.
- Evidence: A regression of 5.36.4 (sveltejs/svelte#16394); sveltejs/svelte#16482, sveltejs/svelte#18761 and sveltejs/svelte#19120 corrected other ways in which a throw blocked flushing.
- Upstream: no issue found.

#### Retained edges rerun deriveds {#sec-annex-f-model-retained}

Violates [[ref:reactivity.derived.memo]], [[ref:reactivity.get.dynamic]]. A reaction keeps edges to signals it no longer reads (while another batch is pending) and a write to one of them evaluates it again, although the versions of its recorded dependencies match. Found by the executable model (Annex D.2).

Minimal reproduction (test `07-reactivity/derived-stale-edge-no-rerun`):

```svelte
<script>
	import { untrack } from 'svelte';
	let useA = $state(true);
	let a = $state(1);
	let b = $state(1);
	let n = $state(0);
	const d = $derived(useA ? { v: a } : { v: b });
	$effect(() => {
		useA;
		untrack(() => n++);
	});
	$effect(() => {
		console.log('effect ' + d.v);
	});
</script>

<button onclick={() => (useA = false)}>useA</button>
<button onclick={() => (a = 2)}>a</button>
```

- Expected failures: `07-reactivity/derived-stale-edge-no-rerun [client]`.
- Evidence: A regression of 5.58.1 (sveltejs/svelte#19030), whose design documents allow extra checks but not extra runs; theorem E'' of [[ref:sec-annex-d-lean-violated]] is violated. After an exception leaves a flush (an effect that throws is enough), a batch stays linked and the edges of every derived are retained for good, without another pending batch ([[ref:sec-annex-d-model-history]]); this consequence was reproduced on 5.58.1, 5.59.2 and main, and not reviewed separately.
- Upstream: sveltejs/svelte#19461 (issue sveltejs/svelte#19460) is a partial correction on main.

#### Self-invalidation after a nested `flushSync` {#sec-annex-f-model-self}

Violates [[ref:reactivity.set.self-invalidation]], [[ref:batch.flushsync.nested]]. An effect that writes a source that it read for the first time in the same run, and then calls `flushSync()`, throws a TypeError, because the current batch is null when the self-invalidation is scheduled. Found by the executable model.

Minimal reproduction (test `07-reactivity/flushsync-after-self-invalidation`):

```svelte
<script>
	import { flushSync } from 'svelte';
	let show = $state(false);
	let x = $state(0);
	$effect(() => {
		if (!show) return;
		console.log('run ' + x);
		if (x === 0) {
			x = 1;
			flushSync();
		}
	});
</script>

<button onclick={() => (show = true)}>go</button>
<p>{x}</p>
```

- Expected failures: `07-reactivity/flushsync-after-self-invalidation [client]`.
- Evidence: A regression of 5.53.8 (sveltejs/svelte#17805): 5.53.0 runs the effect again; violates theorem D'' of [[ref:sec-annex-d-lean-violated]] (the flush neither completes nor throws `effect_update_depth_exceeded`).
- Upstream: related: sveltejs/svelte#18850, sveltejs/svelte#18956 (reports), sveltejs/svelte#18863 and sveltejs/svelte#18957 (open).

#### Effects are lost after a nested `flushSync` {#sec-annex-f-model-lost-effects}

Violates [[ref:batch.flushsync.applies]], [[ref:batch.cascade]]. Pre effects invalidated in a batch that is merged by a nested `flushSync()` are never run. Found by the executable model.

Minimal reproduction (test `07-reactivity/flushsync-nested-pre-effect-not-lost`):

```svelte
<script>
	import { flushSync } from 'svelte';
	let n = $state(5);
	let open = $state(false);
	$effect.pre(() => {
		if (n < 3) n++;
	});
	$effect(() => {
		open;
		flushSync();
	});
</script>

<button
	onclick={() => {
		n = 0;
		open = !open;
	}}>zero</button
>
<p>{n}</p>
```

- Expected failures: `07-reactivity/flushsync-nested-pre-effect-not-lost [client]`.
- Evidence: A regression of 5.55.6 (sveltejs/svelte#18205); sveltejs/svelte#18761 reported another loss through the same merge and was fixed by sveltejs/svelte#19030. Violates theorems A'' and G of [[ref:sec-annex-d-lean-violated]] (the flush completes with effects that are not clean and not scheduled).
- Upstream: sveltejs/svelte#19457 (open) is related.

#### Dependencies of an effect re-entered by its own flush are lost {#sec-annex-f-model-lost-deps}

Violates [[ref:reactivity.get.tracks]]. When a nested `flushSync()` runs the effect that called it again, the reads that the outer run makes after the call are not recorded, so later writes do not run the effect. Found by the executable model.

Minimal reproduction (test `07-reactivity/flushsync-reentered-effect-dependencies`):

```svelte
<script>
	import { flushSync } from 'svelte';
	let s = $state(0);
	let t = $state(0);
	$effect(() => {
		if (t === 1) {
			t = 2;
			flushSync();
		}
		console.log('read ' + s);
	});
</script>

<button onclick={() => (t = 1)}>t</button>
<button onclick={() => (s = 5)}>s</button>
```

- Expected failures: `07-reactivity/flushsync-reentered-effect-dependencies [client]`.
- Evidence: Present in 5.53.0 and later versions up to main: the updating flag is toggled off by the inner run (sveltejs/svelte#15844) and the read versions are not refreshed (sveltejs/svelte#15777). Violates theorem E' of [[ref:sec-annex-d-lean-violated]]; [[ref:sec-annex-d-model]] has the analysis.
- Upstream: related open issues and pull requests: sveltejs/svelte#19484, sveltejs/svelte#19486, sveltejs/svelte#19506, sveltejs/svelte#19507, sveltejs/svelte#19509.

The following defects were found by the invariant check of [[ref:sec-annex-d-model-invariant]], not by differential testing: the algorithms of [[ref:sec-reactivity]] had been transcribed from the reference and had the same defects, so the model and the reference agreed. They were found by checking both against the requirements of [[ref:sec-reactivity-invariants]], which were stated from the documentation, tests and maintainer decisions independently of the algorithms. A Svelte maintainer has not reviewed them; that lost updates are defects is a decision of the authors of this document ([[ref:reactivity.inv.no-lost-updates]]). Each was reproduced with svelte 5.20.0, 5.45.0, 5.58.0, 5.58.1, 5.59.2 and main at b3d8f3e68 (compiled module, `browser` condition, production mode), and the algorithms were corrected. The upstream status comes from searches of the issues and pull requests of sveltejs/svelte, which were not exhaustive.

#### A derived that an enclosing run read is disconnected {#sec-annex-f-inv-disconnected}

Violates [[ref:reactivity.inv.no-lost-updates]], [[ref:reactivity.get.tracks]]. When a derived stops depending on a derived `d` that the running effect has already read, and no other reaction has recorded `d`, `d` is disconnected (`remove_reaction` only looks at the reads of the innermost run). The effect then depends on a derived that no write reaches. Found by the invariant check.

Minimal reproduction (test `07-reactivity/derived-disconnect-keeps-read-of-enclosing-run`):

```svelte
<script>
	let c = $state(true);
	let x = $state(0);
	const d = $derived(x);
	const e = $derived(c ? d : 0);
	$effect(() => {
		if (!c) console.log('d ' + d);
		console.log('e ' + e);
	});
</script>

<button onclick={() => (c = false)}>c</button>
<button onclick={() => x++}>x</button>
```

After `c`, then `x`, the effect does not run again, although it read `d`, which is now 1.

- Expected failures: `07-reactivity/derived-disconnect-keeps-read-of-enclosing-run [client]`.
- Evidence: Present in every version tried (5.20.0 to main), also in async mode. The check of the innermost run was added by sveltejs/svelte#13292 ("avoid disconnecting deriveds that are still active") for sveltejs/svelte#13284 ("Reactivity breaks on derived if condition"), a loss of the same kind; the `$effect` documentation describes this shape of conditional code as re-running when either signal changes. Step 2 of [[ref:sec-removereaction]] had the same check.
- Upstream: no issue found.

#### A change made during an effect's run after the read is not seen {#sec-annex-f-inv-read-version}

Violates [[ref:reactivity.inv.no-lost-updates]], [[ref:reactivity.set.self-invalidation]]. An effect records, for each dependency, the version the dependency has when the run ends (`update_dependencies` in `runtime.js`), not the version the run read. A change made during the run after the read is then lost in three cases. When the write reaches the running effect through a derived that its previous run read, the effect is marked `maybe-dirty`; the self-invalidation is skipped because the effect is not clean (`(reaction.f & (DERIVED | MAYBE_DIRTY | DIRTY)) === 0`, sveltejs/svelte#14989), and the check finds the end-of-run versions unchanged. When effects run by a `flushSync()` in the first run of the effect write a signal that the run read before the call, nothing marks the effect, since its edges do not exist yet. When the run reads a derived, writes a source of it, and reads the derived again, the self-invalidation marks the effect `maybe-dirty` through the derived, and the check finds the derived at the version that the second read saw. The first two cases were found by the invariant check, the third by a review of [[ref:reactivity.set.self-invalidation]].

Minimal reproduction (test `07-reactivity/effect-write-after-read-through-derived`):

```svelte
<script>
	let mode = $state(false);
	let s = $state(0);
	const d = $derived(s);
	$effect(() => {
		if (mode) {
			console.log('s ' + s);
			if (s === 0) s = 1;
		} else {
			console.log('d ' + d);
		}
	});
</script>

<button onclick={() => (mode = true)}>mode</button>
```

After the click the effect logs `s 0` and does not run again, although `s` is 1; if the other branch reads `s` instead of `d`, it runs again. The second case is the test `07-reactivity/effect-write-by-nested-flush-after-read`, in which an effect created with a `pre` effect that increments `s` up to 3 reads `s` as 2, calls `flushSync()`, and is not run again although `s` is 3. The third case is the test `07-reactivity/self-invalidation-read-write-read-through-derived`, the EXAMPLE under [[ref:reactivity.set.self-invalidation]]: the effect logs `0 2` and does not run again, although its first read saw `d` as 0 and `d` is 2.

- Expected failures: `07-reactivity/effect-write-after-read-through-derived [client]`, `07-reactivity/effect-write-by-nested-flush-after-read [client]`, `07-reactivity/self-invalidation-read-write-read-through-derived [client]`.
- Evidence: Present in every version tried (the third case was only tried on 5.59.2). The `effect_update_depth_exceeded` documentation says that an effect that "updates some state that it also depends on ... will re-run", and the reference's tests `schedules rerun when writing to signal before reading it from derived` and `schedules rerun when writing to signal after reading it from derived` (sveltejs/svelte#14989) require it when no previous edge exists. The first and third cases violate theorem H' of [[ref:sec-annex-d-lean-violated]]: the Lean model with the end-of-run versions (the variant `atCommit`) reaches, for each of them, a completed flush whose state does not satisfy the conclusion of H' (`Examples.lean`). The comment of the fast path of `update_dependencies` ("a write during the run after it read the value marks it dirty") does not hold for a write through a derived. CommitDependencies ([[ref:sec-commitdependencies]]) recorded the end-of-run version too.
- Upstream: no issue found.

#### A batch created after a nested flush in the traversal is dropped {#sec-annex-f-inv-dropped-batch}

Violates [[ref:reactivity.inv.no-lost-updates]], [[ref:batch.flushsync.applies]]. When an effect of the traversal (for example a `pre` effect) calls `flushSync()` and then writes, the write creates a batch, which the end of the traversal drops by setting the current batch to null; the effects that it invalidated stay pending. Found by the invariant check.

Minimal reproduction (test `07-reactivity/flushsync-in-traversal-write-not-dropped`):

```svelte
<script>
	import { flushSync, untrack } from 'svelte';
	let s = $state(0);
	let t = $state(0);
	$effect.pre(() => {
		console.log('A ' + s);
	});
	$effect.pre(() => {
		if (t === 1) {
			flushSync();
			s = untrack(() => s) + 1;
		}
	});
</script>

<button onclick={() => (t = 1)}>t</button>
```

- Expected failures: `07-reactivity/flushsync-in-traversal-write-not-dropped [client]`, `19-custom-elements/parent-flush-each-after-host-accessor` (also violates [[ref:ce.compile.accessor-sync]]).
- Evidence: The custom element test reaches the same state without a `flushSync()` in user code: a template effect of the parent sets a prop of a hosted custom element, the generated accessor flushes inside the traversal (setting the current batch to null), an each block of the parent then writes its item source, which creates a batch that gets no microtask under the outer `flushSync()`, and the end of the traversal drops it (traced by instrumenting the traversal of main at commit 0dfc773fb). The each block keeps its old value until a later microtask flush. The dropped batch stays in the list of batches after the component is unmounted (seen with an instrumented copy of the runtime that lists the batches after each test: after `19-custom-elements/parent-flush-each-after-host-accessor` and `19-custom-elements/prop-set-sync-during-parent-flush`, which passes, a batch that was never started is left with a scheduled root), so it can be merged into a batch of a later, unrelated component. The tests use only `click()` and `flushSync()` from the public API and unmount the component, so the leftover batch is not caused by the tests. The flush that sets the current batch to null after the traversal dates from sveltejs/svelte#17805 (commit 6fb7b4d26, 5.53.8); sveltejs/svelte#19030 (commit dd3f1c2ad) kept the condition that a batch created while a flush is processing, or under `flushSync()`, gets no microtask. The reference sample `runtime-legacy/flush-sync-each-block` of sveltejs/svelte#18040 expects the update in the same template, flushed by `tick()`; the commit says that the underlying cause is still to be fixed. 5.20.0 and 5.45.0 run `A` again; 5.58.0 to main do not. Annex D.2 dates the change to 5.53.8; in the reference the batch stays linked, and a later batch that writes the same source is merged into it, which makes up for part of the loss. Step 6 of [[ref:sec-processbatch]] dropped the batch too.
- Upstream: sveltejs/svelte#18546 (closed) describes the mechanism; sveltejs/svelte#18209 (open) may be related.

#### A batch created during a nested flush that merges is never processed {#sec-annex-f-nested-flush-leak}

Violates [[ref:reactivity.derived.memo]], [[ref:reactivity.get.dynamic]]. When a user effect calls `flushSync()` while a `pre` effect invalidates itself, the nested flush creates a batch for the effects it collected (step 7 of [[ref:sec-processbatch]], `Batch.ensure()` in `#process_step`), which becomes the current batch; the nested batch then merges into the batch of the enclosing flush, which is still in progress (`#find_earlier_batch`), and processing continues with that batch. The batch of step 7 has no writes, is never processed and stays in the list of batches. From then on every flush takes the paths that the reference uses when several batches coexist, and a write to a source that a derived no longer reads re-evaluates the derived.

Minimal reproduction (test `07-reactivity/nested-flush-later-derived-memo`):

```svelte
<script>
	import { flushSync } from 'svelte';
	let count = $state(0);
	$effect.pre(() => {
		if (count < 3) count++;
	});
	$effect(() => {
		flushSync();
	});

	let useA = $state(true);
	let a = $state(0);
	let b = $state(0);
	const d = $derived.by(() => {
		console.log('evaluate');
		return useA ? a : b;
	});
	$effect(() => {
		console.log('effect ' + d);
	});
</script>

<p>{count}</p>
<button onclick={() => (useA = false)}>use b</button>
<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
```

- Expected failures: `07-reactivity/nested-flush-later-derived-memo [client]`, `07-reactivity/nested-flush-later-derived-memo [hydrate]`.
- Evidence: Without the nested `flushSync()` the list of batches is empty after mount and the write to `a` evaluates nothing; with it, one batch that was never started stays linked and the write evaluates the derived (reproduced on 5.59.2 and on main at commit b3d8f3e68 with a script that lists the batches). The edges kept for coexisting batches (`keep_global_run` in `update_dependencies`, on main) serve batches that are still to be processed, not one that no public API can complete. `flushSync()` inside an effect is allowed (sveltejs/svelte#17139, commit 84b261886). sveltejs/svelte#18761, closed as completed by sveltejs/svelte#19030, reported the same family of defect: a batch created during a flush that leaves through the `#find_earlier_batch` merge "stays unstarted forever". The reference's own suite removes all batches after each test (`clear()` in `batch.js`, called by `tests/runtime-legacy/shared.ts` since sveltejs/svelte#15844), so it does not observe this. The leftover batch also changes later, unrelated tests that run in the same process: `20-stdlib-reactivity/fromstore-derived-read-untracked-first` never terminates after it, which is why the tests that leave such a batch run in a process of their own (`isolate`, `tests/harness/README.md`). sveltejs/svelte#19457 (open) would stop merging batches in applications that do not use async mode and may change this path.
- Upstream: no issue found for this trigger.

#### Effects below a pre effect that flushes in its first run never run {#sec-annex-f-inv-detached}

Violates [[ref:reactivity.inv.no-lost-updates]], [[ref:batch.flushsync.nested]]. An effect created by a `pre` effect during its first run, which then calls `flushSync()`, never runs: the flush cannot reach it, because the `pre` effect is added to the tree only when its first run ends, and the effect is not scheduled again afterwards. Found by the invariant check.

Minimal reproduction (test `07-reactivity/flushsync-in-first-run-of-pre-effect`):

```svelte
<script>
	import { flushSync } from 'svelte';
	$effect(() => {
		$effect.pre(() => {
			$effect(() => {
				console.log('inner');
			});
			flushSync();
		});
	});
</script>
```

- Expected failures: `07-reactivity/flushsync-in-first-run-of-pre-effect [client]`.
- Evidence: 5.20.0 runs the inner effect; 5.45.0 to main do not. [[ref:sec-createeffect]] lost the effect too, before step 6.b.
- Upstream: sveltejs/svelte#18522 (open) reports this and the crash of a `flushSync()` at the top level of a script; sveltejs/svelte#19481 ("don't lose effects when `flushSync()` is called during component initialization") was closed without being merged on 2026-11-29.

#### The teardown of a run destroyed by its own flush is never called {#sec-annex-f-inv-destroyed-run-teardown}

Violates [[ref:reactivity.inv.teardown-once]], [[ref:reactivity.effect.teardown-on-destroy]]. When an effect calls `flushSync()` and that flush re-runs its parent, the effect is destroyed while its run is in progress; the teardown that the run then returns is stored on the destroyed effect and never called. Found by the invariant check.

Minimal reproduction (test `07-reactivity/teardown-of-run-destroyed-by-own-flush`):

```svelte
<script>
	import { flushSync } from 'svelte';
	let s = $state(0);
	$effect.pre(() => {
		console.log('parent ' + s);
		$effect(() => {
			console.log('child run');
			if (s === 0) {
				s = 1;
				flushSync();
			}
			return () => console.log('child teardown');
		});
	});
</script>
```

- Expected failures: `07-reactivity/teardown-of-run-destroyed-by-own-flush [client]`.
- Evidence: Present in every version tried. The `$effect` documentation: teardowns "run when the effect is destroyed". Step 8 of [[ref:sec-runeffect]] stored the teardown too.
- Upstream: no issue found.

#### A teardown is called again after the next run throws {#sec-annex-f-teardown-repeated}

Violates [[ref:reactivity.effect.teardown-cleared]], [[ref:reactivity.inv.teardown-once]]. The reference does not clear the teardown of an effect when it calls it, and replaces it only when a run returns. When the run that follows a teardown throws, the effect still holds that teardown, which is called a second time: before the next run if no boundary handled the exception, or at once when the error boundary that handles it destroys the effect. Found by the Lean model of the reactivity layer ([[ref:sec-annex-d-lean]]).

Minimal reproduction (tests `07-reactivity/teardown-not-repeated-after-throw` and `07-reactivity/teardown-not-repeated-after-handled-throw`):

```svelte
<script>
	let c = $state(0);
	$effect(() => {
		const n = c;
		console.log('run ' + n);
		if (n === 1) throw new Error('boom');
		return () => console.log('teardown of run ' + n);
	});
</script>

<button onclick={() => c++}>inc</button>
```

After two clicks the log is `run 0`, `teardown of run 0`, `run 1` (the flush throws `boom`), `teardown of run 0`, `run 2`.

- Expected failures: `07-reactivity/teardown-not-repeated-after-throw [client]`, `07-reactivity/teardown-not-repeated-after-throw [hydrate]`, `07-reactivity/teardown-not-repeated-after-handled-throw [client]`, `07-reactivity/teardown-not-repeated-after-handled-throw [hydrate]`.
- Evidence: Reproduced on 5.35.5 and 5.59.2. `update_effect` (`runtime.js`) and `execute_effect_teardown` (`reactivity/effects.js`) have had this shape since 5.0.0 (the teardown is set from the result of `update_reaction` after it returns, and is not cleared when called) and are unchanged on main (b3d8f3e68). The `$effect` documentation describes a teardown as running "immediately before the effect re-runs" or when the effect is destroyed, as the counterpart of the run that returned it; calling it twice for one run undoes its cleanup twice (for example a counter decremented twice). No test of the reference covers an effect that throws after a teardown. Step 3 of [[ref:sec-runteardown]] clears the teardown, as the Lean model ([[ref:sec-annex-d-lean]]) does.
- Upstream: no issue found.

#### A pre effect whose teardown writes its dependency runs twice {#sec-annex-f-inv-teardown-write}

Violates [[ref:reactivity.inv.no-spurious-reruns]]. An effect is marked clean before its teardown runs, so a write of the teardown to a dependency of the effect schedules it again, although the run that follows already sees the write; for a `pre` effect the second run sees nothing new. Found by the invariant check.

Minimal reproduction (a module, compiled with `compileModule`; there is no conformance test, see below):

```js
let s = $state(3);
let t = $state(0);
$effect.root(() => {
	$effect.pre(() => {
		log('run ' + s + ' ' + t);
		return () => {
			if (t === 0) s = 4;
		};
	});
});
flushSync(); // run 3 0
t = 1;
flushSync(); // run 4 1, twice
```

- Expected failures: none. A conformance test of this defect (a component with the same `pre` effect, in development mode) fails when it runs alone and passes when a legacy-mode component was loaded earlier in the same instance of the runtime: the teardown then runs while the runes flag is false ([[ref:sec-annex-f-unsafe-mutation]]), and the reference skips marking the running effect, as legacy mode does. The suite runs many components in one instance of the runtime, so such a test would pass or fail depending on the order of the tests.
- Evidence: 5.45.0 to main run twice; 5.20.0 runs once (its teardown sees the current `t`, before the change of teardown values in sveltejs/svelte#15469, so the program differs there). RunEffect ([[ref:sec-runeffect]]) set the status before the teardown too. The generated programs of [[ref:sec-annex-d-model]] that it explains are attributed to `clean-before-teardown`.
- Upstream: no issue found.

#### Nested flushes restart the update depth count {#sec-annex-f-inv-nested-rounds}

Violates [[ref:reactivity.inv.termination]], [[ref:batch.depth-exceeded]]. Every flush, also one performed by a `flushSync()` inside an effect, sets the round counter to 0 when it ends (`flush` in `batch.js`). An effect that invalidates itself in every run, and flushes in every run, therefore never reaches the limit, and the flush does not end. Found by the invariant check: the model did not end five generated programs either (seed 188 of Annex D.2 and four others), and the oracle reported them as cut off.

Minimal reproduction (test `07-reactivity/update-depth-counts-nested-flushes`):

```svelte
<script>
	import { flushSync, untrack } from 'svelte';
	let s = $state(0);
	let t = $state(0);
	let go = $state(false);
	let runs = 0;
	$effect(() => {
		if (!go) return;
		if (++runs > 20000) throw new Error('runaway');
		t = untrack(() => t) + 1;
		flushSync();
		s = s + 1;
	});
</script>

<button onclick={() => (go = true)}>go</button>
```

- Expected failures: `07-reactivity/update-depth-counts-nested-flushes [client]`.
- Evidence: 5.45.0 throws `effect_update_depth_exceeded` after 1001 runs; 5.20.0, 5.58.0, 5.58.1, 5.59.2 and main run until the guard stops them. The `effect_update_depth_exceeded` documentation: "Svelte intervenes before this can crash your browser tab". Step 4 of [[ref:sec-flushbatch]] reset the counter too.
- Upstream: no issue found.

#### An owned effect resumed on reconnection stops tracking {#sec-annex-f-owned-effect-reconnect}

Violates [[ref:reactivity.derived.disconnect-owned-effects]], [[ref:effect.owned-derived.reconnect]], [[ref:reactivity.inv.no-lost-updates]]. When a derived disconnects, the reference suspends its owned effects that have a teardown (`freeze_derived_effects` in `deriveds.js`): it removes each from the [[Reactions]] of its dependencies but keeps its list of dependencies. When the derived reconnects, `unfreeze_derived_effects` runs the effect again with `update_effect`; if the run reads the same signals in the same order, `update_dependencies` takes its fast path, which adds the effect only to the [[Reactions]] of new dependencies. The effect then never runs again when the values it read change. Found by the conformance suite, and then in step 1.e of [[ref:sec-suspendownedeffects]], which had the same defect.

Minimal reproduction (test `05-derived-effects/effect-owned-derived-reconnect-tracks`):

```svelte
<script>
	let show = $state(true);
	let m = $state(0);
	const a = $derived.by(() => {
		$effect(() => {
			console.log('with teardown m=' + m);
			return () => console.log('teardown');
		});
		return 'a';
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
<button onclick={() => m++}>m</button>
{#if show}<p>{a}</p>{/if}
```

Hide, increment, show (the effect logs `with teardown m=1`), then increment again: the effect does not run again, although it read `m`.

- Expected failures: `05-derived-effects/effect-owned-derived-reconnect-tracks [client]`, `05-derived-effects/effect-owned-derived-reconnect-tracks [hydrate]`.
- Evidence: Introduced with the suspension of owned effects by sveltejs/svelte#17682 (commit 4eee2f7c9, released in 5.50.3); reproduced on 5.59.2, and `freeze_derived_effects` and the fast path of `update_dependencies` are unchanged on main (b3d8f3e68). Before 5.50.3 the owned effects were destroyed on disconnection and never recreated, the behavior that sveltejs/svelte#17682 calls "asymmetric" and replaces by "unfreezing them when they reconnect". Its test `effect-inside-derived-frozen` covers an effect that reads nothing after unfreezing. The `$effect` documentation says that an effect re-runs when the state it read changes, and nothing in the pull request or the code suggests that an unfrozen effect is meant to stop tracking.
- Upstream: no issue found.

### Async {#sec-annex-f-chapter-08-async}

#### `await_waterfall` is not emitted {#sec-annex-f-waterfall}

Violates [[ref:async.warn.waterfall]]. In the ordinary case the warning is suppressed, because the changed-value check runs after the new value has been stored.

Minimal reproduction (test `08-async/warn-await-waterfall`):

```svelte
<script>
	async function one() {
		return 1;
	}

	function two() {
		return new Promise((f) => setTimeout(() => f(2), 50));
	}

	let a = $derived(await one());
	let b = $derived(await two());
</script>

<p>{a} {b}</p>
```

- Expected failures: `08-async/warn-await-waterfall [client]`.
- Evidence: The warning (sveltejs/svelte#18297) lost this case with sveltejs/svelte#19030 (5.58.1).
- Upstream: the ordering was corrected in sveltejs/svelte#19240 (commit 6c8e86517), closed unmerged.

### Control flow {#sec-annex-f-chapter-09-control-flow}

#### Synchronously settled thenable breaks hydration {#sec-annex-f-await-sync}

Violates [[ref:await.sync-settle]]. A thenable that fulfils or rejects inside `then` during hydration leaves the then or catch content inside the server-rendered pending element.

Minimal reproduction (test `09-control-flow/await-sync-thenable`):

```svelte
<script>
	const thenable = {
		then(resolve) {
			resolve?.('ok');
		}
	};
</script>

<output>{#await thenable}<i>pending</i>{:then value}<b>{value}</b>{/await}</output>
```

- Expected failures: `09-control-flow/await-sync-thenable [hydrate]`, `09-control-flow/await-sync-reject-thenable-initial [hydrate]`.
- Evidence: A test of sveltejs/svelte#19030 covers this case on the client; the hydration path omits the check, which it also did before the block was rewritten in sveltejs/svelte#16977.
- Upstream: no issue found.

#### White space check before `:then` looks at ten code units {#sec-annex-f-await-whitespace}

Violates [[ref:await.opening-whitespace]]. `{          :then v}` with ten or more spaces is accepted.

Minimal reproduction (test `09-control-flow/await-then-whitespace-long`):

```svelte
{#await p}
	x
{          :then v}
	{v}
{/await}
```

- Expected failures: `09-control-flow/await-then-whitespace-long`.
- Evidence: sveltejs/svelte#12342 (issue sveltejs/svelte#11975) rejects any white space there.
- Upstream: no issue found.

#### Server each block converts collections differently {#sec-annex-f-each-server-collection}

Violates [[ref:each.collection.array-like]], [[ref:each.collection.iterable]], [[ref:each.server]]. On the server a value with a `length` is indexed instead of converted with `Array.from`, so strings with surrogate pairs, iterables with a `length` and unusual array-likes render other items than on the client.

Minimal reproduction (test `09-control-flow/each-collection-string-code-points`):

```svelte
<p>{#each 'a\u{1F600}b' as c}<i>{c}</i>{/each}</p>
```

- Expected failures: `09-control-flow/each-collection-array-like-length [server]`, `09-control-flow/each-collection-length-and-iterator [server]`, `09-control-flow/each-collection-string-code-points [server]`.
- Evidence: The documentation says that collections are converted with `Array.from` (sveltejs/svelte#17691; array-likes since sveltejs/svelte#8626).
- Upstream: no issue found.

#### Controlled each block removes outroing items {#sec-annex-f-each-controlled}

Violates [[ref:each.remove-transition]], [[ref:each.fallback.resume-outro]], [[ref:each.render]]. An each block that is the only child of an element empties the element when all remaining items are removed without transitions, also removing items whose outro from an earlier update is still running, and the nodes of an else content that is outroing; that else content is then resumed without nodes, and the next non-empty list renders nothing.

Minimal reproduction (test `09-control-flow/each-controlled-outro`):

```svelte
<script>
	let items = $state(['a', 'b']);
	function maybe(node, slow) {
		if (slow) return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (items = ['b'])}>remove a</button>
<button onclick={() => (items = [])}>clear</button>
<ul>{#each items as item (item)}<li out:maybe={item === 'a'}>{item}</li>{/each}</ul>
```

- Expected failures: `09-control-flow/each-controlled-outro`, `09-control-flow/each-fallback-resume-outro-only-child [client]`, `09-control-flow/each-fallback-resume-outro-only-child [hydrate]`.
- Evidence: The fast path is an optimization; an outroing item otherwise stays until its transition ends. Related history of the fast path: sveltejs/svelte#17150, sveltejs/svelte#18610, sveltejs/svelte#19042.
- Upstream: no issue found.

### Template tags {#sec-annex-f-chapter-10-template-tags}

#### Const tags of `svelte:boundary` are not ordered on the client {#sec-annex-f-const-boundary}

Violates [[ref:const.cycle]], [[ref:const.legacy-order]]. In legacy mode, const tags that are direct children of `svelte:boundary` are neither reordered nor checked for cycles when compiling for the client; the server does both.

Minimal reproduction (test `10-template-tags/const-cycle-legacy-boundary`):

```svelte
<svelte:boundary>
	{@const a = b}
	{@const b = a}
	{a}
</svelte:boundary>
```

- Expected failures: `10-template-tags/const-cycle-legacy-boundary`, `10-template-tags/const-legacy-order-boundary [client]`, `10-template-tags/const-legacy-order-boundary [hydrate]`.
- Evidence: Ordering applies to every fragment (sveltejs/svelte#11908, sveltejs/svelte#11450); boundary const tags were added by sveltejs/svelte#14993.
- Upstream: no issue found.

#### Closures over later const tags and snippet parameters read an internal object {#sec-annex-f-const-closure}

Violates [[ref:const.value]], [[ref:snippet.params.defaults]]. On the client, a closure in a const tag that refers to itself or to a later const tag, or in a snippet parameter default that refers to a later parameter, yields the internal derived object when called, in development mode too. The server is correct.

Minimal reproduction (test `10-template-tags/const-forward-reference-closure`):

```svelte
{#if true}
	{@const a = () => b}
	{@const b = 1}
	<p>{a()}</p>
{/if}
```

- Expected failures: `10-template-tags/const-forward-reference-closure [client]`, `10-template-tags/const-forward-reference-closure [hydrate]`, `10-template-tags/const-forward-reference-closure-dev [client]`, `10-template-tags/const-forward-reference-closure-dev [hydrate]`, `10-template-tags/const-recursive-function [client]`, `10-template-tags/const-recursive-function [hydrate]`, `10-template-tags/snippet-params-default-closure [client]`, `10-template-tags/snippet-params-default-closure [hydrate]`.
- Evidence: The reference is evaluated after initialization, where the value is defined; the code generator registers the read of a binding only after it has visited the initializer. For const tags this is a regression of 5.0.0-next.214 (sveltejs/svelte#12780, "chore: transformers", which does not mention it); next.213 compiled both the forward and the recursive reference correctly, as `{const f = $derived(...)}` is today. In legacy mode the recursive tag is rejected with `const_tag_cycle`; runes mode has no such check and the server renders it, so the failure on the client is a defect either way. Snippet parameters have the same kind of error in other code (`SnippetBlock.js`), already in the earliest version that compiled the test (5.0.0-next.200 of those tried); the documentation describes the parameters as "like function declarations" with default values. In experiments, the forward reference, the recursive reference and the snippet parameter each needed a change of its own.
- Upstream: no issue found.

#### Comment hides an unparenthesized sequence {#sec-annex-f-const-sequence}

Violates [[ref:const.sequence]]. A `(` in a comment after `=` makes the const tag accept an unparenthesized sequence expression.

Minimal reproduction (test `10-template-tags/const-sequence-comment`):

```svelte
{#if true}
	{@const a = /* ( */ 1, 2}
	<p>{a}</p>
{/if}
```

- Expected failures: `10-template-tags/const-sequence-comment`.
- Evidence: The check (sveltejs/svelte#11357, issue sveltejs/svelte#11349) is about parentheses, not comments.
- Upstream: no issue found.

#### Legacy debug tag does not log again after a reassignment {#sec-annex-f-debug-legacy}

Violates [[ref:debug.legacy-rerun]]. In legacy mode the arguments of a debug tag are read untracked, so the tag logs once and not again when an argument is reassigned. Runes mode logs again.

Minimal reproduction (test `10-template-tags/debug-legacy-rerun`):

```svelte
<script>
	let a = 1;
</script>

{@debug a}
<button on:click={() => a++}>a</button>
```

- Expected failures: `10-template-tags/debug-legacy-rerun`.
- Evidence: The untrack was added by sveltejs/svelte#13690 (commit ad578a5da, svelte 5.0.5) so that the tag would not log for every deep change; it also untracks the argument itself. The documentation says the values are logged whenever they change. Decided by a Svelte maintainer: a defect; the untrack was meant only for deep changes.
- Upstream: no issue found.

#### Server moves const tags before declaration tags {#sec-annex-f-decl-order}

Violates [[ref:decl.const-order]]. In legacy mode, server output evaluates const tags before the declaration tags of the same fragment, so reading a declaration throws a ReferenceError.

Minimal reproduction (test `10-template-tags/decl-const-order-unmarked`):

```svelte
{#if true}
	{const a = 1}
	{@const b = a + 1}
	<p>{b}</p>
{/if}
```

- Expected failures: `10-template-tags/decl-const-order-unmarked [hydrate]`, `10-template-tags/decl-const-order-unmarked [server]`.
- Evidence: The reordering (sveltejs/svelte#11908) predates declaration tags (sveltejs/svelte#18282), which are documented to run in source order; the client conforms.
- Upstream: no issue found.

#### Declaration keyword detection is limited to ASCII {#sec-annex-f-decl-keyword}

Violates [[ref:decl.invalid-type]]. The expression tag `{var$}` (and any identifier that begins with a keyword of a declaration, such as `var`, `enum` or `interface`, followed by `$`, a non-ASCII character or a joiner) is rejected as a declaration, because the end of the keyword is found with `\b`. When the tag has a syntax error later, its code is `declaration_tag_invalid_type` instead of the code of that error.

Minimal reproduction (test `10-template-tags/decl-var-non-ascii-identifier`):

```svelte
<script>
	let varé = 1;
</script>

{varé}
```

- Expected failures: `10-template-tags/decl-var-dollar-identifier`, `10-template-tags/decl-var-non-ascii-identifier`, and the generated tests `90-formal-syntax-int/decl-enum-non-ascii`, `decl-enum-non-ascii-mismatch`, `decl-interface-zwj`, `decl-var-dollar`, `decl-var-dollar-eof` and `decl-var-dollar-parse-error` ([[ref:sec-annex-d-syntax-errors-int]]).
- Evidence: A regression of 5.56.0 (sveltejs/svelte#18282); sveltejs/svelte#18330 fixed the same error for expressions that start with `type`.
- Upstream: no issue found.

#### Html tag hydrated over an empty server value never updates {#sec-annex-f-html-hydrate}

Violates [[ref:html-tag.hydrate.mismatch]]. When the server value is empty and the client value is not, the tag claims the anchor that follows it, so later values are not inserted.

Minimal reproduction (test `10-template-tags/html-tag-hydrate-client-only`):

```svelte
<script>
	let n = $state(0);
</script>

<button onclick={() => n++}>inc</button>
<p>a{@html $effect.tracking() ? '<b>client ' + n + '</b>' : null}z</p>
```

- Expected failures: `10-template-tags/html-tag-hydrate-client-only`.
- Evidence: sveltejs/svelte#12979 handles only matching empty values.
- Upstream: sveltejs/svelte#19264 (open issue) and sveltejs/svelte#19266 (open pull request).

#### Effects created by `setup` during the first render belong to the component {#sec-annex-f-raw-snippet-effect}

Violates [[ref:snippet.raw.setup]]. When `setup` of a snippet created with `createRawSnippet` creates an effect while the component is first rendered and the render tag is inside a block, the effect is deferred to the end of the component's initialization and then created as an effect of the component instead of the rendered snippet, so it keeps running after the snippet is destroyed. Rendered after mount, the same snippet's effect is destroyed with it.

Minimal reproduction (test `10-template-tags/raw-snippet-setup-effect-destroyed`):

```svelte
<script>
	import { createRawSnippet } from 'svelte';
	let n = $state(1);
	let show = $state(true);
	const snippet = createRawSnippet((count) => ({
		render: () => '<b>x</b>',
		setup() {
			$effect(() => {
				console.log('effect ' + count());
			});
		}
	}));
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}{@render snippet(n)}{/if}
```

- Expected failures: `10-template-tags/raw-snippet-setup-effect-destroyed [client]`, `10-template-tags/raw-snippet-setup-effect-destroyed [hydrate]`.
- Evidence: A regression of 5.35.6: the test passes in every mode against svelte 5.35.5 and fails against 5.35.6 (both run). Commit 8da222f46 ("chore: simplify component pop", sveltejs/svelte#16331) stopped storing the parent effect and reaction of a deferred effect, which sveltejs/svelte#13274 (commit b624380c4) had introduced; its description states that only a top-level `$effect` is ever deferred, which does not hold for `setup` called inside a block during the first render. The teardown that `setup` returns stays with the snippet (reference sample `snippet-raw-teardown`).
- Upstream: no issue found.

#### Snippets nested in the children content are rejected for referencing a const tag {#sec-annex-f-snippet-const-async}

Violates [[ref:snippet.props.const-reference-async]]. With `experimental.async`, a reference to a const tag of the implicit children content of a component element is rejected with `const_tag_invalid_reference` from every snippet in that content, also from a snippet nested in an element or a block, although such a snippet is part of the children snippet and the requirement rejects only snippet props at the level of the content. A snippet inside a nested component is accepted.

Minimal reproduction (test `10-template-tags/snippet-prop-const-reference-async-nested`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const x = 1}
	<div>
		{#snippet s()}{x}{/snippet}
		{@render s()}
	</div>
</Child>
```

`Child.svelte`:

```svelte
<p>child</p>
```

- Expected failures: `10-template-tags/snippet-prop-const-reference-async-nested`, and the generated tests `90-formal-static-rows/const-ref-component-nested-element-async` and `const-ref-component-nested-block-async` (the same with `{#if true}` in place of the element, [[ref:sec-annex-d-static-rows-constref]]).
- Evidence: sveltejs/svelte#16643 introduced the error. The check in `2-analyze/visitors/Identifier.js` walks up from the reference, remembers the name of any snippet block it passes, and reports the error at the fragment of the first component on the path whose default scope declares the binding; its comment says it is meant for a snippet block "at the same level". (The behavior without the option is intended, and the specification was corrected.)
- A reference from a snippet prop of a component nested inside a snippet prop is a separate question, listed among the unclear items.
- Upstream: no issue found.

#### No-break space next to a `children` snippet is not a conflict {#sec-annex-f-snippet-conflict-nbsp}

Violates [[ref:snippet.props.conflict]]. Content that consists only of `&nbsp;` next to a snippet block named `children` is accepted, and the `&nbsp;` replaces the snippet as the `children` prop. The check ignores every code point that `String.prototype.trim` removes, while the code that builds the `children` prop treats U+00A0 as content.

Minimal reproduction (test `10-template-tags/snippet-children-conflict-nbsp`):

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child>&nbsp;{#snippet children(a)}{a}{/snippet}</Child>
```

- Expected failures: `10-template-tags/snippet-children-conflict-nbsp`, `15-components/snippet-conflict-nbsp`.
- Evidence: The check (`SnippetBlock.js`) tests `node.data.trim()`; the children prop uses the white space of [[ref:sec-whitespace]]. Related: sveltejs/svelte#18658, sveltejs/svelte#18659 (white space kept by `preserveWhitespace`, closed as working as designed), sveltejs/svelte#10700, sveltejs/svelte#8359. Decided by a Svelte maintainer: a defect; the check and the transform must agree on what white space is, and the content is a `snippet_conflict`.
- Upstream: no issue found.

#### Server snippets are visible outside their element {#sec-annex-f-snippet-server-scope}

Violates [[ref:snippet.scope.not-outside]], [[ref:scope.shadowing]]. In server output a snippet declared inside an element is a function declaration in the function body of the enclosing block, so it replaces an outer snippet of the same name in the enclosing fragment, and it collides with an instance variable of the same name, which makes the server module fail to load.

Minimal reproduction (test `10-template-tags/snippet-scope-not-outside-server`):

```svelte
{#snippet s()}outer{/snippet}

<div>
	{#snippet s()}inner{/snippet}
	{#snippet only()}x{/snippet}
	{@render s()}
</div>
<p>{@render s()} {typeof only}</p>
```

- Expected failures: `10-template-tags/snippet-scope-not-outside-server`, `03-scoping/nested-snippet-shadows-instance-runtime [server]`, `03-scoping/nested-snippet-shadows-instance-runtime [hydrate]`.
- Evidence: The documentation limits a snippet to its lexical scope; sveltejs/svelte#18593 fixed the same collision between `failed` snippets. The children of an element get no block of their own unless they contain a declaration tag (`has_child_declarations` of the server transform of regular elements). The client conforms, and the analysis accepts both programs.
- Upstream: no issue found.

### Bindings {#sec-annex-f-chapter-11-bindings}

#### Comment hides parentheses of a function binding {#sec-annex-f-bind-parens}

Violates [[ref:bind.early.parens]]. `bind:value={(/* { */ () => v, (x) => (v = x))}` is accepted: the backward scan for `(` ends at the `{` of the comment.

Minimal reproduction (test `11-bindings/function-binding-parens-comment-brace`):

```svelte
<script>
	let v = $state('');
</script>

<input bind:value={(/* { */ () => v, (x) => (v = x))} />
```

- Expected failures: `11-bindings/function-binding-parens-comment-brace`.
- Evidence: sveltejs/svelte#14307 documents the rule; sveltejs/svelte#15020 (issue sveltejs/svelte#15016) and sveltejs/svelte#19389 corrected the same scan for other comments.
- Upstream: no issue found.

#### Nullish `bind:group` of checkboxes throws on the server {#sec-annex-f-group-nullish}

Violates [[ref:bind.server.group-nullish]]. Server rendering a checkbox with `bind:group` of an `undefined` value throws a TypeError; the client renders it unchecked.

Minimal reproduction (test `11-bindings/group-server-undefined-checkbox`):

```svelte
<script>
	let picked = $state();
</script>

<input type="checkbox" bind:group={picked} value="a" />
```

- Expected failures: `11-bindings/group-server-undefined-checkbox`, and the generated test `90-formal-render-bindings-events-ext/server-008 [server]`.
- Evidence: sveltejs/svelte#8215 (issue sveltejs/svelte#8214) made the client treat a nullish value as an empty array.
- Upstream: sveltejs/svelte#19258, merged on 2026-12-02 (commit a5196a3a7), after the pinned version; it treats nullish values, and only those, as an empty array.

#### `bind:group` of an unresolved object crashes {#sec-annex-f-group-unresolved}

Violates [[ref:bind.early.unresolved]]. `bind:group={window.x}` makes the compiler throw an internal error without a code; other bindings accept the expression.

Minimal reproduction (test `11-bindings/group-unresolved-member`):

```svelte
<input type="radio" bind:group={undeclared.x} value="a" />
<input type="radio" bind:group={window.choice} value="b" />
```

- Expected failures: `11-bindings/group-unresolved-member`.
- Evidence: An internal error is not a diagnostic; whether the expression is to be accepted or rejected is open.
- Upstream: no issue found.

#### Defaults are ignored by bound inputs on the server {#sec-annex-f-default-value-server}

Violates [[ref:bind.server.default-value]], [[ref:bind.server.default-checked]]. With a nullish bound `value` (`checked`), the server does not render `defaultValue` (`defaultChecked`), which the client shows.

Minimal reproduction (test `11-bindings/input-default-value-server`):

```svelte
<script>
	let a = $state();
	let b = $state('given');
</script>

<form>
	<input bind:value={a} defaultValue="fallback" />
	<input bind:value={b} defaultValue="fallback" />
</form>
```

- Expected failures: `11-bindings/checked-default-checked-server [server]`, `11-bindings/input-default-value-server`, and the generated test `90-formal-render-bindings-events-ext/server-001 [server]`.
- Evidence: sveltejs/svelte#14289 introduced the defaults and left the server for later; sveltejs/svelte#16481 (issue sveltejs/svelte#16479), sveltejs/svelte#18733 and sveltejs/svelte#18591 corrected neighbouring cases. The documentation states for both that the binding takes precedence for the initial render "unless it is `null` or `undefined`". The checklist of sveltejs/svelte#14289 says of the server "not for now", which is a deferral, and an early comment on sveltejs/svelte#16481 calls the missing server part a conscious decision; that pull request and sveltejs/svelte#18733 then implemented it, without a case for a nullish binding. The two tests share their cause: in an experiment, one change of the precedence check in `attributes()` fixed both. Not a regression (5.36.0 and 5.51.5 omit `checked` too).
- Upstream: sveltejs/svelte#18446 (open).

#### File inputs render `value` if `type` follows the binding {#sec-annex-f-file-value}

Violates [[ref:bind.server.file-value]]. `<input bind:value type="file">` renders a `value` attribute, which is omitted when `type` comes first.

Minimal reproduction (test `11-bindings/input-file-value-server-order`):

```svelte
<script>
	let value = $state('x');
</script>

<input bind:value type="file" />
```

- Expected failures: `11-bindings/input-file-value-server-order`.
- Evidence: The exclusion in Svelte 4 did not depend on the order, and the check for checkboxes in the same function searches all attributes.
- Upstream: no issue found.

#### Spread values override bindings on the server {#sec-annex-f-spread-server}

Violates [[ref:bind.server.spread]]. On the server whichever of the binding and the spread property comes later is rendered; on the client the binding takes precedence. If the binding is rendered, hydration can mistake the spread value for user input.

Minimal reproduction (test `11-bindings/input-spread-precedence-server`):

```svelte
<script>
	let v = $state('bound');
	let w = $state('bound');
	let c = $state(true);
	let s = $state({ value: 'spread' });
</script>

<input bind:value={v} {...s} />
<input {...s} bind:value={w} />
<input type="checkbox" {...{ checked: false }} bind:checked={c} />
<button onclick={() => (s = { value: 'spread2' })}>change</button>
<output>{v} {w} {c}</output>
```

- Expected failures: `11-bindings/input-spread-precedence-server`.
- Evidence: sveltejs/svelte#14575 (issue sveltejs/svelte#14572) established the precedence of bindings for components, on the client and the server.
- Upstream: no issue found.

#### Initial value of a multiple select is not an array {#sec-annex-f-select-initial}

Violates [[ref:bind.select.multiple-initial-undefined]]. A multiple select with an undefined bound value and a selected option assigns the value of that option instead of an array.

Minimal reproduction (test `11-bindings/select-multiple-initial-undefined`):

```svelte
<script>
	let selected = $state();
</script>

<select multiple bind:value={selected}>
	<option>a</option>
	<option selected>b</option>
	<option selected>c</option>
</select>
<output>{JSON.stringify(selected)}</output>
```

- Expected failures: `11-bindings/select-multiple-initial-undefined`, the generated test `90-formal-render-bindings-events-ext/selmulti-005 [client]`, `[hydrate]`, and the generated tests `90-formal-render-rows-11-12/multi-setup-000`, `multi-setup-001` and `multi-setup-002` `[client]` (an option selected when the binding is set up; [[ref:sec-annex-d-render-rows-1112-all]]).
- Evidence: Every other assignment of this binding is an array; the code dates from sveltejs/svelte#14289 (related: sveltejs/svelte#14816).
- Upstream: no issue found.

#### Binding getters of a server select are emitted as attributes {#sec-annex-f-select-omitted}

Violates [[ref:bind.server.omitted]]. A `select` with `bind:value` (or `value`) and another binding that is not rendered on the server emits the latter as an attribute.

Minimal reproduction (test `11-bindings/select-server-omitted-bindings`):

```svelte
<script>
	let v = $state('a');
	let w = $state(5);
	let f = $state(true);
	let el = $state('x');
</script>

<select bind:value={v} bind:clientWidth={w} bind:focused={f} bind:this={el}>
	<option>a</option>
	<option>b</option>
</select>
```

- Expected failures: `11-bindings/select-server-omitted-bindings`.
- Evidence: A regression of 5.39.3 (sveltejs/svelte#16797, sveltejs/svelte#16821): these bindings are marked as not to be included in server output and were omitted before.
- Upstream: no issue found.

#### Textarea children are lost as initial value on hydration {#sec-annex-f-textarea-hydrate}

Violates [[ref:bind.hydrate.textarea-children]]. A `textarea` with children content and an undefined bound value assigns the content on mount, but not on hydration.

Minimal reproduction (test `11-bindings/textarea-children-initial-hydrate`):

```svelte
<script>
	let v = $state();
	let w = $state('bound');
</script>

<textarea bind:value={v}>child</textarea>
<textarea bind:value={w}>child</textarea>
<output>{String(v)} {w}</output>
```

- Expected failures: `11-bindings/textarea-children-initial-hydrate`.
- Evidence: Hydration loses content that both the server and a client mount show, and differs from the rule for `defaultValue` (sveltejs/svelte#14289).
- Upstream: no issue found.

### Events {#sec-annex-f-chapter-12-events}

#### Non-delegated event attributes run before bindings {#sec-annex-f-attach-order}

Violates [[ref:event.attach.after-bindings]], [[ref:bind.runtime.handler-order-direct]]. For events that are not delegated, the handler of an event attribute runs before the binding of the same element has updated its state.

Minimal reproduction (test `12-events/attach-after-bindings-non-delegated`):

```svelte
<script>
	let open = $state(false);
</script>

<details bind:open ontoggle={() => console.log('ontoggle', open)}></details>
```

- Expected failures: `12-events/attach-after-bindings-non-delegated`, `11-bindings/handler-order-non-delegated`.
- Evidence: The documentation says that event attributes fire after events from bindings. sveltejs/svelte#11230 made this hold for spread attributes; the review of sveltejs/svelte#14387 accepted the limitation for non-delegated events without spread, to be revisited if it causes problems.
- Upstream: sveltejs/svelte#17305 (open issue) and sveltejs/svelte#18870 (open pull request).

#### Falsy exceptions of delegated handlers are dropped {#sec-annex-f-delegate-falsy}

Violates [[ref:event.delegate.errors]]. A falsy value thrown by a delegated handler is not reported, and a later truthy one is rethrown in its place.

Minimal reproduction (test `12-events/delegate-errors-falsy`):

```svelte
<div onclick={() => console.log('outer')}>
	<button onclick={() => { console.log('inner'); throw 0; }}>zero</button>
</div>
<p><span onclick={() => { throw null; }}>null</span></p>
```

- Expected failures: `12-events/delegate-errors-falsy`.
- Evidence: The truthiness test was introduced by sveltejs/svelte#11840, a refactoring for speed.
- Upstream: no issue found.

#### Delegated handlers of the target run twice {#sec-annex-f-delegate-path}

Violates [[ref:event.delegate.path-order]]. When the node at which the previous walk over the event ended is not on the current path, the handlers of the target run twice: when an event is dispatched again in another application, or for a single event in an application inside a closed shadow root whose host belongs to another application.

Minimal reproduction (test `12-events/delegate-redispatch-other-root-after-stop`):

`main.svelte`:

```svelte
<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	export function mountInner(target) {
		const app = mount(Inner, { target });
		return () => unmount(app);
	}
</script>

<button onclick={(e) => { console.log('a'); e.stopPropagation(); }}>a</button>
```

`Inner.svelte`:

```svelte
<button onclick={() => console.log('b')}>b</button>
```

- Expected failures: `12-events/delegate-closed-shadow-root-nested [client]`, `12-events/delegate-redispatch-other-root-after-stop`.
- Evidence: A regression of 5.55.10 (sveltejs/svelte#18268); the unguarded index dates from sveltejs/svelte#12024. 5.55.9 runs each handler of both tests once. The shadow root test needs no event object that is dispatched again, so the comment in the code that accepts a second call for that "super rare" case does not cover it; it was also reproduced in Chrome. The two tests share their cause: in an experiment, one guard for an index of -1 fixed both. sveltejs/svelte#18268 names one intended difference, which is another one.
- Upstream: no issue found.

#### Arrow handlers lose lexical `this` in development mode {#sec-annex-f-arrow-this}

Violates [[ref:event.handler.arrow-lexical]]. In development mode an arrow function handler is rewritten to a function expression, so `this` and `arguments` differ from production.

Minimal reproduction (test `12-events/handler-arrow-lexical-this-dev`):

```svelte
<button onclick={() => console.log('click', this === undefined)}>x</button>
<p onping={() => console.log('ping', this === undefined)}></p>
<svelte:window onping={() => console.log('window', this === undefined)} />
```

- Expected failures: `12-events/handler-arrow-lexical-this-dev`.
- Evidence: The rewrite serves to name the function for debugging (sveltejs/svelte#17703); that it dropped `async` was fixed as a bug (sveltejs/svelte#17710, issue sveltejs/svelte#17709).
- Upstream: no issue found.

#### Falsy spread handlers are not replaced {#sec-annex-f-spread-update}

Violates [[ref:event.spread.update]]. When a spread event handler changes from a falsy value that is not nullish to a function, the function is called twice per event; when it changes from such a value to a nullish one, each later event throws a TypeError.

Minimal reproduction (test `12-events/spread-update-falsy-to-null`):

```svelte
<script>
	let props = $state({ onping: 0 });
</script>

<p {...props}></p>
<button onclick={() => (props = { onping: null })}>clear</button>
```

- Expected failures: `12-events/spread-update-falsy-to-null`, `12-events/spread-update-from-falsy`.
- Evidence: sveltejs/svelte#11942 adds the listener when the value is not nullish, but removes or reuses it only when the previous value is truthy (a test from before that change), so the two conditions do not match.
- Upstream: no issue found.

### Transitions {#sec-annex-f-chapter-13-transitions}

#### `svelte:element` enables intros during mount and hydration {#sec-annex-f-intro}

Violates [[ref:transition.intro.mount-option]], [[ref:transition.intro.hydrate-option]]. After a `svelte:element`, intros of the template play although `intro` is false.

Minimal reproduction (test `13-transitions/intro-svelte-element-hydrate`):

```svelte
<script>
	function t(node) {
		console.log(`intro ${node.className}`);
		return {};
	}
</script>

<p class="before" in:t|global></p>
<svelte:element this={'div'}></svelte:element>
<p class="after" in:t|global></p>
```

- Expected failures: `13-transitions/intro-svelte-element-hydrate`, `13-transitions/intro-svelte-element-mount-false [client]`, `13-transitions/intro-svelte-element-mount-false [hydrate]`.
- Evidence: `intro: false` is documented for mount and hydrate (sveltejs/svelte#10798, sveltejs/svelte#11280, sveltejs/svelte#12351); sveltejs/svelte#16977 is related.
- Upstream: sveltejs/svelte#15887 (open).

### Element directives {#sec-annex-f-chapter-14-element-directives}

#### Shorthand `class:` and `style:` read raw bindings on the server {#sec-annex-f-shorthand-server}

Violates [[ref:class.shorthand]], [[ref:class.spread]], [[ref:style.shorthand]], [[ref:style.server]]. Server output for shorthand directives uses the bare identifier: a store subscription throws a ReferenceError, and a derived is rendered as its function.

Minimal reproduction (test `14-element-directives/class-shorthand-derived-spread-server`):

```svelte
<script>
	let on = $state(false);
	const active = $derived(on);
	const props = { id: 'a' };
</script>

<p class="x" class:active {...props}>a</p>
```

- Expected failures: `14-element-directives/class-shorthand-derived-spread-server [server]`, `14-element-directives/class-shorthand-store-spread-server`, `14-element-directives/style-shorthand-derived-server [server]`, `14-element-directives/style-shorthand-store-server`.
- Evidence: Shorthands are documented as equal to the long form (sveltejs/svelte#4104, sveltejs/svelte#11421, sveltejs/svelte#12392). The store case dates from sveltejs/svelte#11660, which says that its shortcut makes no observable difference, the derived case from 5.52.0 (sveltejs/svelte#17674): 5.51.5 is correct. Three lines of `element.js` have the same omission, one for class directives with a spread, one for style directives with a spread, and one for style directives without; in experiments, the first alone fixed both class tests, the last alone the style store test, and the style derived test needed both style lines. No statement by a maintainer about it was found.
- Upstream: sveltejs/svelte#19100 (open).

#### Semicolons in blocks and after escaped quotes split the `style` attribute {#sec-annex-f-style-split}

Violates [[ref:style.precedence]], [[ref:style.set]]. On an element with `style:` directives, the `style` attribute is split into declarations by a scan that tracks quotes and parentheses but not `[]` and `{}` blocks or escaped quotes, so a semicolon inside such a block, or after `\'` inside a string, ends the declaration early. The rest of the attribute and the directive's declaration then end up inside the value of the earlier declaration, and are lost, although the attribute is a well-formed declaration list.

Minimal reproduction (test `14-element-directives/style-precedence-declaration-list-blocks`):

```svelte
<div style="--x: [a;b]; color: blue; width: 1px" style:color={'green'}></div>
```

The element has no `color` and no `width`; the expected values are `green` and `1px`.

- Expected failures: `14-element-directives/style-precedence-declaration-list-blocks [client]`, `14-element-directives/style-precedence-declaration-list-blocks [server]`, `14-element-directives/style-precedence-declaration-list-blocks [hydrate]`, and the generated tests `90-formal-render-integration/style-000`, `style-001`, `style-005`, `style-006` and `style-007` ([[ref:sec-annex-d-render-integration]]).
- Evidence: `to_style` (`internal/shared/attributes.js`, from sveltejs/svelte#15418) parses the attribute as a declaration list, with strings, comments and parentheses, so that `url(...)` with a semicolon is kept (test `14-element-directives/style-precedence-declaration-list`, which passes); blocks and escapes of CSS Syntax are not handled. Without `style:` directives the attribute is set as it is, and the host parses it correctly. Found by the Lean model of [[ref:sec-annex-d-render-integration-style]].
- Upstream: no issue found.

#### Comment delimiters in strings and URLs change the `style` attribute {#sec-annex-f-style-comment}

Violates [[ref:style.precedence]], [[ref:style.set]]. On an element with `style:` directives, the reference removes every text from `/*` to the next `*/` from the `style` attribute before it splits it into declarations, also inside strings and `url(...)` tokens, where CSS Syntax starts no comment. The value of such a declaration changes (`--x: "/* a */"` becomes `--x: ""`, `url(a/*b*/c)` becomes `url(ac)`), and when the two delimiters are in two strings the declarations between them are lost.

Minimal reproduction (test `14-element-directives/style-precedence-comment-in-string`):

```svelte
<div style={'--x: "/* a */"; width: 1px'} style:color={'green'}></div>
```

The custom property `--x` is `""`; the expected value is `"/* a */"`.

- Expected failures: `14-element-directives/style-precedence-comment-in-string [client]`, `[server]`, `[hydrate]`, and the generated tests `90-formal-render-rows-1016w/style-comment-in-string`, `style-comment-across-strings`, `style-comment-across-strings-important` and `style-comment-in-url`, each in client, server and hydrate mode ([[ref:sec-annex-d-render-rows-1016-quiet]]).
- Evidence: `to_style` (`internal/shared/attributes.js`) strips comments with a regular expression over the whole value; sveltejs/svelte#15418 (commit 30562b878) introduced it as `/\s*\/\*.*?\*\/\s*/g`, and sveltejs/svelte#18553 (commit 950e2a837) only dropped the `\s*` around it. The scan that follows tracks strings and parentheses, and its own comment handling would treat these cases correctly. Without `style:` directives the attribute is set as it is, and the host parses it correctly. The reference's own test `style-directive-mutations` has a comment outside strings only. Found by the Lean model of [[ref:sec-annex-d-render-rows-1016-quiet]].
- Upstream: no issue found.

### Components {#sec-annex-f-chapter-15-components}

#### Omitted component context leaks lifecycle and context {#sec-annex-f-context-omitted}

Violates [[ref:context.set.no-effect-on-ancestors]], [[ref:lifecycle.during-init]]. In production a component whose calls are believed harmless (aliases of local bindings, globals, tagged templates) has no context of its own, so `setContext` and `onDestroy` act on the parent.

Minimal reproduction (test `15-components/context-alias-set-no-leak`):

`main.svelte`:

```svelte
<script>
	import A from './A.svelte';
	import B from './B.svelte';
</script>

<A />
<B />
```

`A.svelte`:

```svelte
<script>
	import { setContext } from 'svelte';
	const set = setContext;
	set('k', 'from A');
</script>

<p>A</p>
```

`B.svelte`:

```svelte
<script>
	import { getContext } from 'svelte';
	const value = getContext('k') ?? 'none';
</script>

<p>{value}</p>
```

- Expected failures: `15-components/context-alias-set-no-leak`, `15-components/lifecycle-alias-call-ondestroy [client]`, `15-components/lifecycle-alias-call-ondestroy [hydrate]`, `15-components/lifecycle-tagged-template-call [client]`, `15-components/lifecycle-tagged-template-call [hydrate]`.
- Evidence: The omission (sveltejs/svelte#11297, sveltejs/svelte#11319) is an optimization; sveltejs/svelte#14049 (issue sveltejs/svelte#14042) corrected another missed call. In `15-components/lifecycle-tagged-template-call` the child's only call is a tagged template whose tag is the imported function `register`: a direct call of the import marks the component as needing a context, but the visitor of tagged templates (`TaggedTemplateExpression.js`) never does, so the parent's `onMount` runs before the child's.
- Upstream: no issue found.

### Special elements {#sec-annex-f-chapter-16-special-elements}

#### Server prefers the `pending` attribute over the snippet {#sec-annex-f-boundary-pending}

Violates [[ref:svelte-boundary.snippet-wins]]. On the server the attribute wins over a snippet (on the client, and for `failed`, the snippet wins), and a nullish attribute with a snippet throws a TypeError.

Minimal reproduction (test `16-special-elements/boundary-pending-nullish-attribute-snippet-server`):

```svelte
<svelte:boundary pending={null}>
	<p>content</p>
	{#snippet pending()}<p>snippet</p>{/snippet}
</svelte:boundary>
```

- Expected failures: `16-special-elements/boundary-pending-nullish-attribute-snippet-server [server]`, `16-special-elements/boundary-pending-snippet-wins-server`.
- Evidence: sveltejs/svelte#16855 changed this code for the nullish attribute without the case of both; for `failed`, added by sveltejs/svelte#17672, the snippet is used. For the nullish attribute, a maintainer wrote in sveltejs/kit#14447, from which sveltejs/svelte#16855 was made, that the presence of the attribute was incorrectly interpreted as a guarantee that it is not nullish. The documentation says that during server rendering a boundary with a `pending` snippet renders that snippet (sveltejs/svelte#18922); it does not discuss an attribute next to it, so which of the two wins rests on this sentence, the client and `failed`. The nullish test is a defect by itself: in experiments, preferring the snippet fixed both tests, and preferring it for a literal `null` fixed only this one.
- Upstream: no issue found.

#### `reset` is unusable after `onerror` threw {#sec-annex-f-boundary-reset}

Violates [[ref:svelte-boundary.reset-after-onerror-throws]]. After an `onerror` that threw, the saved `reset` always throws `svelte_boundary_reset_onerror`.

Minimal reproduction (test `16-special-elements/boundary-reset-after-onerror-throws`):

```svelte
<script>
	let n = $state(0);
	let saved;
	function check(v) {
		if (v === 1) throw new Error('x');
		return v;
	}
</script>

<svelte:boundary
	onerror={(e, reset) => {
		saved = reset;
		throw new Error('from onerror');
	}}
>
	<p>{check(n)}</p>
</svelte:boundary>
<button onclick={() => n++}>inc</button>
<button
	onclick={() => {
		n++;
		saved();
	}}>reset</button
>
```

- Expected failures: `16-special-elements/boundary-reset-after-onerror-throws`.
- Evidence: The flag (sveltejs/svelte#16171) describes calls made during `onerror`; it is not cleared on a throw.
- Upstream: no issue found.

#### `svelte:element` with the MathML namespace is created in SVG {#sec-annex-f-element-mathml}

Violates [[ref:svelte-element.ns.mathml]]. On the client a `svelte:element` with the static MathML namespace, inherited or given by `xmlns`, is created in the SVG namespace.

Minimal reproduction (test `16-special-elements/element-ns-mathml`):

```svelte
<script>
	let tag = $state('mi');
</script>

<math><svelte:element this={tag}>x</svelte:element></math>
```

- Expected failures: `16-special-elements/element-ns-mathml`, `16-special-elements/element-ns-xmlns-mathml`, and the generated tests `90-formal-render-options/ns-005 [client]` and `ns-008 [client]` (a `svelte:element` in a component placed in a `math` element and compiled with `namespace: 'mathml'`, [[ref:sec-annex-d-render-rows-options-command]]).
- Evidence: MathML support (sveltejs/svelte#11387); server rendering is correct.
- Upstream: sveltejs/svelte#19295 (open).

#### Head-only each items are duplicated on hydration {#sec-annex-f-head-each}

Violates [[ref:svelte-head.hydrate]]. Items of an each block that render only head content are taken for missing items, so hydration stops and duplicates the head content.

Minimal reproduction (test `16-special-elements/head-hydrate-each-headonly`):

`main.svelte`:

```svelte
<script>
	import Item from './Item.svelte';
	let n = $state(1);
</script>

{#each [0, 1] as i}
	<Item {i} {n} />
{/each}
<button onclick={() => n++}>inc</button>
```

`Item.svelte`:

```svelte
<script>
	let { i, n } = $props();
</script>

<svelte:head><meta name={'spec-item-' + i} content={String(n)} /></svelte:head>
```

- Expected failures: `16-special-elements/head-hydrate-each-headonly [hydrate]`.
- Evidence: Head content is claimed without duplication by design (sveltejs/svelte#12335, sveltejs/svelte#12475).
- Upstream: no issue found.

#### Render tag in `svelte:head` throws during hydration in development mode {#sec-annex-f-head-snippet-dev}

Violates [[ref:svelte-head.hydrate]]. In development mode, hydrating a render tag that is a direct child of `svelte:head` throws `invalid_snippet_arguments`.

Minimal reproduction (test `16-special-elements/head-render-snippet-dev`, compiled with `dev: true`):

```svelte
{#snippet meta(name)}
	<meta name={name} />
{/snippet}

<svelte:head>
	{@render meta('spec-snippet')}
</svelte:head>
<p>x</p>
```

- Expected failures: `16-special-elements/head-render-snippet-dev [hydrate]`.
- Evidence: The head block passes no anchor while hydrating, and the development check of snippet arguments (sveltejs/svelte#15521, first in 5.26.0) requires a node. sveltejs/svelte#15755 (issue sveltejs/svelte#15753) fixed the same error for server rendering only; its test runs on the server only. Fails on main at commit 0dfc773fb.
- Upstream: no issue found.

### Styling {#sec-annex-f-chapter-17-styling}

#### Escapes in attribute selector names are kept {#sec-annex-f-css-attr-name}

Violates [[ref:css.analysis.escapes]], [[ref:css.analysis.attribute]]. `p[data\-x]` is reported as unused and removed although it matches.

Minimal reproduction (test `17-styling/analysis-attribute-name-escape`):

```svelte
<p data-x="1">x</p>

<style>
	p[data\-x] { color: red; }
	p[data\2d x] { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-attribute-name-escape`, `17-styling/analysis-attribute-name-escape-runtime [client]`, `17-styling/analysis-attribute-name-escape-runtime [hydrate]`.
- Evidence: sveltejs/svelte#15976 fixed the same false positive for hexadecimal escapes, in attribute names too.
- Upstream: no issue found.

#### Attribute selector values are unquoted twice {#sec-annex-f-css-attr-quote}

Violates [[ref:css.analysis.attribute]]. A value that contains quotes at its ends loses code points, so the selector is wrongly reported as unused.

Minimal reproduction (test `17-styling/analysis-attribute-quote-in-value`):

```svelte
<span title='"q"'>a</span>
<span data-x="'r'">b</span>
<span data-y='"abc'>c</span>
<span data-z="'s">d</span>

<style>
	span[title='"q"'] { color: red; }
	span[data-x="'r'"] { color: red; }
	span[data-y='"abc'] { color: red; }
	span[data-z="'s"] { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-attribute-quote-in-value`, `17-styling/analysis-attribute-quote-in-value-runtime [client]`, `17-styling/analysis-attribute-quote-in-value-runtime [hydrate]`.
- Evidence: The second removal is a leftover of Svelte 4, whose CSS parser kept the quotes (commit d2f5296bd); the parser removes them since commit fe8a9ce31.
- Upstream: no issue found.

#### End of the source right after `/*` in a style sheet {#sec-annex-f-css-comment-eof}

Violates [[ref:css.syntax.expected-token-eof]]. When the source text ends immediately after the `/*` of a comment in a top-level `style` element, the code is `unexpected_eof`; with any text after `/*` it is `expected_token`.

Minimal reproduction (test `17-styling/syntax-eof-comment-empty`):

```svelte
<p>x</p>
<style>p { color: red /*
```

- Expected failures: `17-styling/syntax-eof-comment-empty`.
- Evidence: `read_comment` (packages/svelte/src/compiler/phases/1-parse/read/style.js) reads the text of the comment with `read_until('*/')`, which reports `unexpected_eof` when it starts at the end of the source text, before `eat('*/', true)` can report `expected_token`. Present since commit fe8a9ce31; unchanged on main at commit b3d8f3e68.
- Upstream: no issue found.

#### Sibling `svelte:component` is ignored {#sec-annex-f-css-sibling}

Violates [[ref:css.analysis.sibling]]. A `svelte:component` or `svelte:self` sibling is skipped by the sibling search, so rules that match its output are removed.

Minimal reproduction (test `17-styling/analysis-sibling-svelte-component`):

`main.svelte`:

```svelte
<script>
	import C from './C.svelte';
</script>

<div><svelte:component this={C} /><p class="a">x</p></div>
<div><C /><p class="b">x</p></div>

<style>
	:global(.x) + p.a { color: red; }
	:global(.x) + p.b { color: red; }
</style>
```

`C.svelte`:

```svelte
<span class="x">c</span>
```

- Expected failures: `17-styling/analysis-sibling-svelte-component`, `17-styling/analysis-sibling-svelte-component-runtime [client]`, `17-styling/analysis-sibling-svelte-component-runtime [hydrate]`.
- Evidence: sveltejs/svelte#15630 (issue sveltejs/svelte#15523) treats components as unknown siblings (also sveltejs/svelte#14456).
- Upstream: no issue found.

#### Global block mixing check depends on order {#sec-annex-f-css-global-order}

Violates [[ref:css.global-block.list-mixed]]. `.y, .x :global { ... }` is accepted and `.x :global, .y { ... }` is rejected.

Minimal reproduction (test `17-styling/global-block-list-mixed-order`):

```svelte
<p class="x">x</p><p class="y">y</p>
<style>
.y, .x :global { color: red; }
</style>
```

- Expected failures: `17-styling/global-block-list-mixed-order`; the tests generated from the model of Annex D.8 `90-formal-style-full/errors-073`, `errors-075`, `errors-077` and `errors-079` (`p, .x :global`, `p, :global .x`, `.y, .x :global` and `.y, :global .x`, each followed by a nested rule).
- Evidence: A regression of 5.27.0 (sveltejs/svelte#15762): before, both orders were rejected, and the documentation of the error describes lists without regard to order.
- Upstream: no issue found.

#### Escapes of zero, surrogates and out-of-range values are not replaced {#sec-annex-f-css-escape}

Violates [[ref:css.syntax.accept]], [[ref:css.analysis.escapes]]. A hexadecimal escape above U+10FFFF makes the compiler throw a RangeError without a code; an escape of zero or of a surrogate is decoded to that code point instead of U+FFFD, so the selector never matches, is reported as `css_unused_selector` and is removed.

Minimal reproduction (test `17-styling/syntax-escape-out-of-range`):

```svelte
<p>x</p>
<style>
.\110000 { color: red; }
</style>
```

- Expected failures: `17-styling/syntax-escape-out-of-range`, `17-styling/syntax-escape-out-of-range-runtime`, `17-styling/syntax-escape-zero [client]`, `17-styling/syntax-escape-zero [hydrate]`, `17-styling/syntax-escape-zero-compile`, `17-styling/syntax-escape-surrogate [client]`, `17-styling/syntax-escape-surrogate [hydrate]`, `17-styling/syntax-escape-surrogate-compile`.
- Evidence: CSS Syntax ([consume an escaped code point](https://www.w3.org/TR/css-syntax-3/#consume-escaped-code-point)) maps all three to U+FFFD; the decoding (`String.fromCodePoint`) was added by sveltejs/svelte#15976, whose identifier reader cites that specification. jsdom matches the selectors against a class U+FFFD.
- Upstream: no issue found.

#### White space before the colon hides a keyframes reference {#sec-annex-f-keyframes-colon}

Violates [[ref:css.keyframes.reference]]. In `animation :drop 1s` the name is not rewritten to the scoped keyframes name, so the declaration refers to keyframes that do not exist.

Minimal reproduction (test `17-styling/keyframes-reference-space-before-colon`):

```svelte
<p class="a">a</p><p class="b">b</p><p class="c">c</p>

<style>
@keyframes drop { from { opacity: 0; } }
.a { animation: 1s drop; }
.b { animation : drop 1s; }
.c { animation :drop 1s; }
</style>
```

- Expected failures: `17-styling/keyframes-reference-space-before-colon [client]`, `17-styling/keyframes-reference-space-before-colon [hydrate]`.
- Evidence: The transform starts scanning one character after the property name and reads `:drop` as one token; [CSS Syntax](https://www.w3.org/TR/css-syntax-3/#consume-declaration) allows white space before the colon. A regression of sveltejs/svelte#10432 (commit 49bfb6b1d); the code before split the parsed value.
- Upstream: no issue found.

#### Removing a selector with `:global(...)` breaks the CSS {#sec-annex-f-css-unused-global}

Violates [[ref:css.scope.unused-removal]], [[ref:css.scope.own-elements]]. In CSS output that is not minified, an unused complex selector that starts with `:global(...)` and is first in its selector list, or ends with `:global(...)` and is last, is commented out with an unopened or unclosed comment. The CSS is invalid: the rule with the used selectors is dropped, or the comment swallows the following rules.

Minimal reproduction (test `17-styling/scope-unused-global-in-list`):

```svelte
<span>a</span><em>b</em><div>c</div><b>d</b>

<style>
	:global(.y) i, span { color: red; }
	em { color: red; }
	div, i:global(.y) { color: red; }
	b { color: red; }
</style>
```

- Expected failures: `17-styling/scope-unused-global-in-list [client]`, `17-styling/scope-unused-global-in-list [hydrate]`, `90-formal-style/global-005 [client]`, `90-formal-style/global-005 [hydrate]`, `90-formal-style/global-009 [client]`, `90-formal-style/global-009 [hydrate]`, `90-formal-style/global-014 [client]`, `90-formal-style/global-014 [hydrate]`.
- Evidence: `remove_global_pseudo_class` removes `:global(` and `)` with MagicString's `remove`, which discards the comment text attached at those positions (sveltejs/svelte#10482, commit cec3540ac). sveltejs/svelte#15762 (commit a051f96ed) changed the bare `:global` case to `update` because "there could be a closing unused comment at the end", but not the `:global(...)` case. Minified output (`css: "injected"` without `dev`) is not affected. Unchanged on main (b3d8f3e68).
- Upstream: no issue found.

#### Sibling components inside blocks are ignored {#sec-annex-f-css-sibling-nested}

Violates [[ref:css.analysis.sibling]]. A component inside a block, or inside the children of another component, is skipped by the sibling search, so rules that match the children passed to it are removed.

Minimal reproduction (test `17-styling/analysis-sibling-component-in-block`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
	let show = $state(true);
</script>

<div>{#if show}<Child><i>i</i></Child>{/if}<p>p</p></div>
<div><Child><Child><b>b</b></Child></Child><span>s</span></div>

<style>
	i + p { color: red; }
	b + span { color: red; }
</style>
```

`Child.svelte`:

```svelte
<script>
	let { children } = $props();
</script>

{@render children()}
```

- Expected failures: `17-styling/analysis-sibling-component-in-block`, `17-styling/analysis-sibling-component-in-block-runtime [client]`, `17-styling/analysis-sibling-component-in-block-runtime [hydrate]`; the compile mode of the tests generated from the model of Annex D.8 `90-formal-style-full/corrections-000` to `corrections-003` (a component in an `#if` block, in an `#each` block, in the children of another component, and in an `#if` block inside an element), and their client and hydrate modes, which compare computed styles and run only at level language, where the warnings are not compared.
- Evidence: sveltejs/svelte#15630 (commit e035e2838, issue sveltejs/svelte#15523) made components possible siblings and scans their children, but the scan of the fragments of blocks and components (`loop_child`) still skips them. Unchanged on main (b3d8f3e68).
- Upstream: no issue found.

#### Elements with a `slot` attribute inside custom elements are not siblings {#sec-annex-f-css-slot-attribute}

Violates [[ref:css.analysis.sibling]] (step 2.a.i of [[ref:sec-possibleelementsiblings]]). The sibling search skips every element that has a `slot` attribute, also under a custom element or a regular element, where the attribute is an ordinary attribute ([[ref:legacy.slot-attr.early.placement]]) and the element is rendered in place; rules that rely on it as a sibling are reported as unused and removed. Because a skipped element also no longer ends the search for an adjacent sibling, the search can go on to an element that is not adjacent, and a rule that the specification reports as unused is kept (`90-formal-style-int/ce-002`).

Minimal reproduction (test `17-styling/analysis-sibling-slot-attribute-custom-element`):

```svelte
<my-el><i slot="x"></i><p class="a">x</p></my-el>

<style>
	i + p.a { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-sibling-slot-attribute-custom-element`, `17-styling/analysis-sibling-slot-attribute-custom-element-runtime [client]`, `17-styling/analysis-sibling-slot-attribute-custom-element-runtime [hydrate]`, and the generated tests `90-formal-style-int/ce-002 [compile]`, `ce-006 [compile]` and `ce-009 [compile]` ([[ref:sec-annex-d-style-tests]]); with the `slot` attributes removed, the reference gives the warnings of the model in all three. The harness does not run the runtime modes of a test whose compile assertion failed, so the loss of the styles of `div + .a` (ce-006) and `div + section` (ce-009) at run time is not checked there.
- Evidence: The skip came with the scoping of sibling combinators in sveltejs/svelte#5427 (commit 967b88186), when an element with a `slot` attribute in the children of a component was rendered in a slot of that component, not in place; `css-prune.js` still skips the element whatever its parent is. Found by the Lean model of Annex D.8 ([[ref:sec-annex-d-style-not-proved]]); this document skipped every such element until it was corrected.
- Upstream: no issue found.

#### Elements with a `slot` attribute in the children of a component end the sibling scan {#sec-annex-f-css-slot-nested}

Violates [[ref:css.analysis.sibling]] (step 4.b of NestedSiblings, [[ref:sec-possibleelementsiblings]]). When the sibling search scans the children of a component, an element with a `slot` attribute counts as an adjacent sibling and ends the scan, although it is passed to a slot of the component and not rendered at its place; an element before it that is adjacent to what follows the component is missed, and rules that rely on it are reported as unused and removed.

Minimal reproduction (test `17-styling/analysis-sibling-slot-attribute-component-children`, with `Child.svelte` being `<slot />`):

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child><div class="b"></div><b slot="x">t</b></Child><p>p</p>

<style>
	.b + p { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-sibling-slot-attribute-component-children`, `17-styling/analysis-sibling-slot-attribute-component-children-runtime [client]`, `17-styling/analysis-sibling-slot-attribute-component-children-runtime [hydrate]`.
- Evidence: Step 2.a.i of the search skips such an element because it is rendered in a slot (sveltejs/svelte#5427, commit 967b88186); the scan of the fragments (`loop_child` in `css-prune.js`) has no such check. Server rendering of the reproduction gives `<div class="b"></div><p>p</p>`, which `.b + p` matches. Found by the Lean model of Annex D.8 (`slotNested_counter`, [[ref:sec-annex-d-style-not-proved]]); this document had the same defect until it was corrected.
- Upstream: no issue found.

#### The sibling search from an element passed to a named slot sees only that slot's children {#sec-annex-f-css-slot-group}

Violates [[ref:css.analysis.sibling]] (step 2.a.i of [[ref:sec-possibleelementsiblings]], which keeps such an element at its place among the children of the component). The analysis visits the children of a component element as one fragment per slot name, so the sibling search from an element with a `slot` attribute sees only the other children passed to the same slot, and then continues at the siblings of the component element. In one direction a selector that matches the render is reported unused and removed; in the other a selector that the analysis as specified reports unused is kept.

Minimal reproduction (test `90-formal-style-named/after-003`, reduced; `C.svelte` is `<slot /><slot name="x" />`):

```svelte
<script>
	import C from './C.svelte';
</script>

<C><i>i</i><b slot="x">b</b></C>

<style>
	i + b { color: red; }
</style>
```

The rendered DOM is `<i>i</i><b slot="x">b</b>`, but `i + b` is reported as `css_unused_selector` and removed. Conversely, `<span>s</span><C><p>p</p><b slot="x">b</b></C>` with `span + b` gives no warning, although by step 2.a.i the element adjacent to `b` is `p` (tests `before-007`, `top-001`, `top-007`; with `C` being `<slot name="x" /><slot />` the selector matches at runtime, which the NOTE of [[ref:sec-css-selector-analysis]] lists among the cases where the analysis does not over-approximate).

- Expected failures: the generated tests `90-formal-style-named/after-003`, `after-011`, `before-007`, `top-001` and `top-007`, each `[compile]`, `[client]` and `[hydrate]` ([[ref:sec-annex-d-style-not-proved]]); and the generated tests of `90-formal-style-slots`, with elements passed to named slots on either side of `+` and `~` ([[ref:sec-annex-d-style-theorems]]): `after-001`, `after-005`, `after-006`, `after-007`, `after-008` and `after-011`, each `[compile]`, `[client]` and `[hydrate]`, where a selector that matches the render is removed (in `after-007`, `.c + b` is removed although `<span class="c">` and `<b slot="x">` are adjacent in the render), and `after-002`, `before-006` and `before-009` `[client]` and `[hydrate]` and `wrap-000` and `wrap-010` `[compile]`, `[client]` and `[hydrate]`, where the reference marks or keeps less than the analysis as specified, which over-approximates there. At the reference and diagnostic levels a test whose compilation fails does not run its `[client]` and `[hydrate]` assertions; at the language level, where warnings are not compared, they run and fail.
- Evidence: the fragment per slot name (`2-analyze/visitors/shared/component.js`, `context.visit({ ...node.fragment, nodes: nodes[slot_name] }, state)`) gives each slot its own scope for `let:` directives (sveltejs/svelte#12651); the style analysis reads that path (`get_possible_element_siblings` in `css-prune.js`) and was not changed for it. No search that ignores the markup of the component is both sound and precise here (`slotAdjacent_counter`, `slotTop_counter`, `slotAfter_renders`, [[ref:sec-annex-d-style-not-proved]]), so either choice misses some renders; this document keeps the element at its place. Leaving the case implementation-defined would also resolve it.
- Upstream: no issue found.

#### Falsy literals on the left of `&&` are not possible values {#sec-annex-f-css-gather-falsy}

Violates [[ref:css.analysis.attribute-values-falsy]]. `<p title={0 && 'x'}>` renders `title="0"`, but `p[title="0"]` is reported as unused and removed.

Minimal reproduction (test `17-styling/analysis-gather-and-falsy-literal`):

```svelte
<p title={0 && 'x'}>a</p>
<p title={false && 'x'}>b</p>

<style>
	p[title='0'] { color: red; }
	p[title='false'] { background-color: red; }
</style>
```

- Expected failures: `17-styling/analysis-gather-and-falsy-literal`, `17-styling/analysis-gather-and-falsy-literal-runtime [client]`, `17-styling/analysis-gather-and-falsy-literal-runtime [hydrate]`; the compile mode of the tests generated from the model of Annex D.8 `90-formal-style-full/corrections-013`, `corrections-014` and `corrections-015` (`0 && 'x'`, `false && 'x'` and `0n && 'x'`), and their client and hydrate modes, which run only at level language. `'' && 'x'` (`corrections-016`) is kept by the reference.
- Evidence: The `&&` case was added by sveltejs/svelte#14714 (commit 015210a1a, svelte 5.16.0); its comment says that the left operand is included when it is falsy, and it keeps falsy values that are not nullish, but the literal case converts the value to a string first, so only `""` is falsy. Before it, the expression was unknown and the selector was used. Unchanged on main (b3d8f3e68).
- Upstream: no issue found.

#### Spread attributes after an attribute are ignored by the analysis {#sec-annex-f-css-spread-after}

Violates [[ref:css.analysis.spread]]. In `<p id="y" {...props}>`, the analysis stops at `id="y"`, so `#x` is reported as unused and removed although the spread sets `id="x"`.

Minimal reproduction (test `17-styling/analysis-attribute-spread-after`):

```svelte
<script>
	const props = { id: 'x', title: 'b' };
</script>

<p id="y" title="a" {...props}>a</p>

<style>
	#x { color: red; }
	p[title='b'] { background-color: red; }
</style>
```

- Expected failures: `17-styling/analysis-attribute-spread-after`, `17-styling/analysis-attribute-spread-after-runtime [client]`, `17-styling/analysis-attribute-spread-after-runtime [hydrate]`.
- Evidence: Svelte 4 returned true for an element with a spread attribute before it examined the other attributes; the single loop that replaced this at the start of Svelte 5 (commit fe8a9ce31) returns at the first attribute with the name. Unchanged on main (b3d8f3e68).
- Upstream: no issue found.

#### Case-insensitive attribute values follow another list than HTML's {#sec-annex-f-css-attr-case}

Violates [[ref:css.analysis.attribute-case]]. `p[lang="EN"]` is reported as unused and removed although it matches `<p lang="en">` in a browser, and `span[role="BUTTON"]` is kept without a warning although it never matches `<span role="button">`.

Minimal reproduction (test `17-styling/analysis-attribute-case-html-list`):

```svelte
<p lang="en">a</p>
<a href="/" hreflang="en">b</a>
<span role="button">c</span>

<style>
	p[lang='EN'] { color: red; }
	a[hreflang='EN'] { color: red; }
	span[role='BUTTON'] { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-attribute-case-html-list`, `17-styling/analysis-attribute-case-html-list-runtime [client]`, `17-styling/analysis-attribute-case-html-list-runtime [hydrate]`.
- Evidence: The list was added by sveltejs/svelte#17712 (commit 60a425193, svelte 5.51.3, issue sveltejs/svelte#17207) to match like the browser; its code comment cites [Case-sensitivity of selectors](https://html.spec.whatwg.org/multipage/semantics-other.html#case-sensitivity-of-selectors), but the list is one of enumerated attributes, not the one of that section. Unchanged on main (b3d8f3e68).
- Upstream: no issue found.

### Server rendering {#sec-annex-f-chapter-18-ssr-hydration}

#### `hashes.script` of a synchronous result is a string {#sec-annex-f-hashes}

Violates [[ref:api.render.hashes]]. `render(App).hashes.script` is `''` instead of an empty list.

Minimal reproduction (test `18-ssr-hydration/render-hashes-sync`):

`main.svelte.js`:

```js
import { render } from 'svelte/server';
import App from './App.svelte';

export function hashes() {
	return render(App).hashes;
}
```

`App.svelte`:

```svelte
<p>hello</p>
```

- Expected failures: `18-ssr-hydration/render-hashes-sync`.
- Evidence: sveltejs/svelte#17338 changed `script` from a string (commit 6669b9a90) to a list (commit 66f3255ac), but left this literal, which sveltejs/svelte#18798 carried over; the type declarations and the documentation describe a list.
- Upstream: no issue found.

#### Empty text runs of several expression tags break hydration {#sec-annex-f-text-empty-run}

Violates [[ref:api.hydrate.adopt]]. When a text run of several expression tags (such as `{a}{b}`) is empty on the server, the server output has no text node for it, and the client does not create the missing text node, as it does for a single expression tag; it takes the next node, or none, for the text. Hydration reports `hydration_mismatch` and mounts the component again.

Minimal reproduction (test `18-ssr-hydration/hydrate-adopt-empty-text-run`):

```svelte
<script>
	let a = $state('');
	let b = $state('');
	let c = $state('');
</script>

<div>{a}{b}<code>{c}</code></div>
```

- Expected failures: `18-ssr-hydration/hydrate-adopt-empty-text-run [hydrate]`.
- Evidence: The client asks for a missing text node only for a sequence of length one (`const is_text = sequence.length === 1;` in `3-transform/client/visitors/shared/fragment.js`, since sveltejs/svelte#12914, commit 23bce2da2, and unchanged on main, b3d8f3e68). A single empty expression tag hydrates. The issue is confirmed upstream.
- Upstream: sveltejs/svelte#19170 (open issue; sveltejs/svelte#19243 closed as its duplicate); sveltejs/svelte#19171 (open pull request).

#### Split text next to static text is a hydration mismatch {#sec-annex-f-text-split-mixed}

Violates [[ref:hydrate.text.split]]. When the server text of static text combined with an expression tag is split into Text nodes of which the first has 65536 code units, hydration reports `hydration_mismatch` and mounts the component again; an expression tag alone is merged.

Minimal reproduction (test `18-ssr-hydration/hydrate-text-split-mixed`, which splits the server output with `splitText` before hydrating it):

```svelte
<script>
	let value = $state('x'.repeat(70000));
</script>

<p>start {value} end</p>
```

- Expected failures: `18-ssr-hydration/hydrate-text-split-mixed`.
- Evidence: sveltejs/svelte#17587 (commit 8933653fb, issue sveltejs/svelte#17582) merges split text only when the compiler passes the flag for a text sequence of length one; its pull request states the goal in general terms, and its test covers an expression tag alone. Observed in jsdom only: the split itself, which sveltejs/svelte#17582 reports for Chrome, was not reproduced in a current Chromium (Chrome 158), so whether browsers still produce it is open.
- Upstream: no issue found.

### Custom elements {#sec-annex-f-chapter-19-custom-elements}

#### Removed listeners are still called {#sec-annex-f-ce-remove}

Violates [[ref:ce.event.remove-before-creation]], [[ref:ce.event.remove]], [[ref:ce.event.registration-per-type]]. A listener removed before the instance exists is still called, and a function registered for two types loses or keeps the wrong registration when removed for one.

Minimal reproduction (test `19-custom-elements/event-remove-before-creation`):

`main.svelte`:

```svelte
<script>
	import './Child.svelte';
</script>
```

`Child.svelte`:

```svelte
<svelte:options customElement="ce-t-event-remove-early" />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button onclick={() => dispatch('greet', 'hi')}>go</button>
```

- Expected failures: `19-custom-elements/event-remove-before-creation`, `19-custom-elements/event-remove-per-type`.
- Evidence: sveltejs/svelte#13556 (Svelte 4 branch only, commit 82861641) fixed the first case; the per-type loss dates from sveltejs/svelte#8457. The DOM contract of `removeEventListener` is per type.
- Upstream: no issue found.

#### Spread names are lowercased on custom elements {#sec-annex-f-ce-spread-case}

Violates [[ref:ce.data.spread]] (step 6.i of [[ref:sec-applyspreadattributes]]). On a custom element, the name of a spread property is lowercased before the setters are looked up, so a setter whose name has upper-case letters is not called and the value becomes an attribute, while an attribute with the same name written in the template reaches the setter, and the server keeps the case ([[ref:ce.data.server-spread-case]]).

Minimal reproduction (test `19-custom-elements/data-spread-camel-case-setter`):

```svelte
<script>
	customElements.define('x-camel', class extends HTMLElement {
		set camelBar(v) { console.log(v); }
	});
	const props = { camelBar: 'y' };
</script>

<x-camel {...props}></x-camel>
```

Nothing is logged, and the element has the attribute `camelbar="y"`.

- Expected failures: `19-custom-elements/data-spread-camel-case-setter [client]`.
- Evidence: `set_attributes` (`attributes.js`) lowercases every name with `normalize_attribute` unless the element is not in the HTML namespace; the custom element case is not excepted, although the server keeps the case of spread names on custom elements and SetCustomElementData looks up the setter by the name as written. Unchanged on main (b3d8f3e68, from reading). Found by the Lean model of Annex D.12 ([[ref:sec-annex-d-elements-full]]).
- Upstream: sveltejs/svelte#16590 (open).

### Stores and reactive classes {#sec-annex-f-chapter-20-stdlib-reactivity}

#### Derived stores with more than 32 dependencies glitch {#sec-annex-f-store-diamond}

Violates [[ref:lib.store.derived.glitch-free]]. Pending dependencies are kept in a 32-bit mask, so with more than 32 dependencies the callback can run with a mix of old and new values.

Minimal reproduction (test `20-stdlib-reactivity/derived-diamond-many`):

```js
export * from 'svelte/store';
export { untrack } from 'svelte';

/**
 * Runs `fn` in a user effect inside a new effect root and pushes each result to `log`.
 * @param {any[]} log
 * @param {() => any} fn
 */
export function watch(log, fn) {
	return $effect.root(() => {
		$effect(() => {
			log.push(fn());
		});
	});
}

/**
 * Returns a function that reads a derived computed by `fn`.
 * @param {() => any} fn
 */
export function inDerived(fn) {
	const d = $derived.by(fn);
	return () => d;
}

/** @param {any} initial */
export function counter(initial) {
	let value = $state(initial);
	return {
		get: () => value,
		set: (/** @type {any} */ v) => (value = v)
	};
}
```

- Expected failures: `20-stdlib-reactivity/derived-diamond-many [client]`, `20-stdlib-reactivity/derived-diamond-many [server]`.
- Evidence: Glitch freedom is the purpose of the mask and is documented. The server variant of `svelte/store` (`src/store/index-server.js`) re-exports the same `derived` (`src/store/shared/index.js`), so the server mode fails the same way.
- Upstream: sveltejs/svelte#18706 was closed because stores are in maintenance mode; sveltejs/svelte#19273 (open) fixes it.

#### `toStore` misses a change between two starts {#sec-annex-f-tostore}

Violates [[ref:lib.store.tostore.initial]]. A restart compares with the value from the call of `toStore` instead of the current one, so a new subscriber can get a stale value.

Minimal reproduction (test `20-stdlib-reactivity/tostore-restart`):

```js
export * from 'svelte/store';

/** @param {any} initial */
export function counter(initial) {
	let value = $state(initial);
	return {
		get: () => value,
		set: (/** @type {any} */ v) => (value = v)
	};
}
```

- Expected failures: `20-stdlib-reactivity/tostore-restart`.
- Evidence: The comparison was added by sveltejs/svelte#14015 (issue sveltejs/svelte#14010) to synchronize the latest value, and covers only the first start.
- Upstream: sveltejs/svelte#19459 (open).

#### `href` and `origin` readers miss changes that no component shows {#sec-annex-f-url-href}

Violates [[ref:lib.reactivity.url.composite]]. The getters `href` and `origin` of `SvelteURL` depend only on the sources of the components, which do not determine them: adding or removing an empty query or fragment changes `href` but no component, and the origin of a `blob:` URL comes from its path. A reaction that read `href` (or `toString()`, `toJSON()`) or `origin` then keeps its old value.

Minimal reproduction (test `20-stdlib-reactivity/url-href-empty-query`):

```js
const url = new SvelteURL('https://a.test/p');
$effect(() => console.log(url.href));
// later:
url.search = '?'; // href is now https://a.test/p?, but the effect does not run
```

- Expected failures: `20-stdlib-reactivity/url-href-empty-query [client]`.
- Evidence: `SvelteURL` (`url.js`) reads the eight component sources in its `href` getter and three of them in its `origin` getter; the JSDoc of `SvelteURL` says that readers of `href` "will be re-evaluated as necessary when the URL changes". Also reproduced: `searchParams.sort()` on `https://a.test/p?` removes the empty query without notifying `href`; and in Chromium, `url.href = 'blob:https://b.com/x'` on `new SvelteURL('blob:https://a.com/x')` changes `origin` without notifying its readers (in Node the built-in `origin` getter reads the overridden `pathname` getter, so the reaction happens to re-run there). Unchanged on main (b3d8f3e68, from reading). Found by the Lean model of Annex D.10 ([[ref:sec-annex-d-stdlib-full]]).
- Upstream: no issue found.

### Motion {#sec-annex-f-chapter-21-stdlib-motion}

#### Superseded tween movements keep running {#sec-annex-f-tween}

Violates [[ref:sec-tween-set]], [[ref:lib.motion.tween.supersede]]. Only the task of the last `set` is stopped, so a movement that is still running while the next one is in its delay continues after a third `set` and can leave the value different from the target.

Minimal reproduction (test `21-stdlib-motion/tween-supersede-all`):

```js
import './match-media.js';
export * from 'svelte/motion';
export * as easing from 'svelte/easing';
export { MediaQuery } from 'svelte/reactivity';
import { Spring, Tween } from 'svelte/motion';

/** Calls fn while a derived is evaluated (the derived is read once, outside any reaction). */
export function inDerived(fn) {
	const d = $derived.by(fn);
	return d;
}

/** Runs fn in an effect root; returns the destroy function. */
export function root(fn) {
	return $effect.root(fn);
}

/** Creates Spring.of / Tween.of in an effect root, reading a $state source. */
export function makeOf(Class, initial, options) {
	const src = $state({ v: initial });
	const calls = [];
	let instance;
	const destroy = $effect.root(() => {
		instance = Class.of(() => {
			calls.push(src.v);
			return src.v;
		}, options);
	});
	return {
		get instance() {
			return instance;
		},
		calls,
		setSource(v) {
			src.v = v;
		},
		destroy
	};
}

/** Logs the given getter in a user effect inside an effect root; returns the destroy function. */
export function watch(get, log) {
	return $effect.root(() => {
		$effect(() => {
			log(get());
		});
	});
}
```

- Expected failures: `21-stdlib-motion/legacy-tweened-duration-zero-all`, `21-stdlib-motion/legacy-tweened-supersede-all`, `21-stdlib-motion/tween-duration-zero-all`, `21-stdlib-motion/tween-supersede-all`.
- Evidence: A new `set` supersedes the old movement by design (sveltejs/svelte#1937, sveltejs/svelte#4847, issue sveltejs/svelte#4846; sveltejs/svelte#11519, sveltejs/svelte#14937).
- Upstream: no issue found.

### Custom renderers {#sec-annex-f-chapter-22-custom-renderers}

#### Hydrated sole custom renderer child is not removed {#sec-annex-f-renderer-hydrate}

Violates [[ref:renderer.server.hydrate]], [[ref:renderer.cross.context]]. When a custom renderer component is the only content of the hydrated root, directly or through components that have no other content, its node is inserted before the start marker and stays after unmount.

Minimal reproduction (test `22-custom-renderers/hydrate-sole-custom-child`):

`main.svelte`:

```svelte
<script>import Scene from './Scene.svelte';</script>
<Scene />
```

`Scene.svelte`:

```svelte
<svelte:options customRenderer="./renderer.js" />
<box>x</box>
```

- Expected failures: `22-custom-renderers/context-across-crossings [hydrate]`, `22-custom-renderers/hydrate-sole-custom-child`, `22-custom-renderers/hydrate-sole-custom-child-nested` (the component reached through a component whose only content it is; found by the Lean model of [[ref:sec-annex-d-elements-rext]]).
- Evidence: The custom renderer tests of sveltejs/svelte#19309 assert after every test that a component leaves nothing behind after unmount.
- Upstream: no issue found.

#### Custom element with a custom renderer crashes on styles {#sec-annex-f-renderer-style}

Violates [[ref:renderer.css.not-injected]], [[ref:renderer.ce.crossing]]. A custom renderer component compiled as a custom element with a style throws a TypeError when it is created.

Minimal reproduction (test `22-custom-renderers/custom-element-style-not-injected`):

```svelte
<svelte:options customElement="cr-scene-b" customRenderer="./renderer.js" />
<script>let { n = 1 } = $props();</script>
<box>{n}</box>
<style>box { color: red; }</style>
```

- Expected failures: `22-custom-renderers/custom-element-style-not-injected`.
- Evidence: Only the crash is certain; that styles are not injected is inferred from sveltejs/svelte#19314.
- Upstream: no issue found.

#### `noscript` is emptied for custom renderers {#sec-annex-f-renderer-noscript}

Violates [[ref:renderer.tree.elements]]. An element named `noscript` is created without attributes, listeners and children.

Minimal reproduction (test `22-custom-renderers/element-noscript`):

```svelte
<svelte:options customRenderer="./renderer.js" />
<script>let n = $state(1);</script>
<noscript a={n} b="s" onclick={() => {}}><nos>x</nos>{n}</noscript>
<noScript><nos>y</nos></noScript>
```

- Expected failures: `22-custom-renderers/element-noscript`.
- Evidence: The documentation says that elements are passed to the renderer without HTML rules (sveltejs/svelte#18042); the special case is for browsers (sveltejs/svelte#9953).
- Upstream: sveltejs/svelte#19385 (open).

#### Legacy slot content uses the wrong renderer {#sec-annex-f-renderer-slots}

Violates [[ref:renderer.snippet.slots]]. Named slots and default slots with `let:` are rendered with the renderer of the `slot` element instead of the renderer of the component that wrote the content.

Minimal reproduction (test `22-custom-renderers/slot-let-dom-into-custom`):

`Dom.svelte`:

```svelte
<svelte:options customRenderer={null} runes={false} />
<script>import Scene from './Scene.svelte';</script>
<Scene let:v><p>default {v}</p></Scene>
```

`Scene.svelte`:

```svelte
<svelte:options customRenderer="./renderer.js" runes={false} />
<box><slot v={1} /></box>
```

- Expected failures: `22-custom-renderers/slot-let-custom-into-dom`, `22-custom-renderers/slot-let-dom-into-custom`, `22-custom-renderers/slot-named-custom-into-dom`, `22-custom-renderers/slot-named-dom-into-custom`.
- Evidence: sveltejs/svelte#19309 states that content of a different renderer crosses; default content was wrapped for this in sveltejs/svelte#18042 (commit cd5e2ee6a), named slots were not.
- Upstream: no issue found.

### Legacy mode {#sec-annex-f-chapter-91-legacy}

#### `sync: false` flushes synchronously {#sec-annex-f-create-class-sync}

Violates [[ref:legacy.api.create-class-component-sync]]. `createClassComponent` with `sync: false` flushes, contrary to the comment next to the condition.

Minimal reproduction (test `91-legacy/create-class-component-sync-false`):

`main.svelte`:

```svelte
<script>
	import { flushSync } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	function go() {
		const c = createClassComponent({ component: Child, target: container, sync: false });
		console.log('returned');
		flushSync();
		console.log('flushed');
		c.$destroy();
	}
</script>

<div bind:this={container}></div>
<button on:click={go}>go</button>
```

`Child.svelte`:

```svelte
<script>
	import { onMount } from 'svelte';
	onMount(() => console.log('child mounted'));
</script>

<p>child</p>
```

- Expected failures: `91-legacy/create-class-component-sync-false`.
- Evidence: The option was added by sveltejs/svelte#12970 so that the flush can be omitted (for sveltejs/kit#12248); a later comment there reports the inverted condition.
- Upstream: no issue found.

#### `let:` patterns with defaults or rest throw {#sec-annex-f-let-destructure}

Violates [[ref:legacy.let.destructure]]. On the client the bindings of an array pattern with defaults, or of a pattern with a rest element, are not in scope of the slot content: a ReferenceError is thrown.

Minimal reproduction (test `91-legacy/let-destructure-rest`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child let:x={[...rest]}>{rest.length}</Child>
```

`Child.svelte`:

```svelte
<slot x={[2, 3]} />
```

- Expected failures: `91-legacy/let-destructure-default [client]`, `91-legacy/let-destructure-default [hydrate]`, `91-legacy/let-destructure-rest [client]`, `91-legacy/let-destructure-rest [hydrate]`.
- Evidence: The server supports them; Svelte 4 rejected some forms (`invalid-let`), so rejecting would be another remedy, but Svelte 5 has no error for them. The helper that collects the identifiers (`extract_identifiers_from_destructuring`, commit fe8a9ce31) is marked as incomplete and lacks a case for each form; comments nearby say that the pattern cannot contain spread elements, although object rest is collected. In experiments, a case for rest fixed only the rest test and a case for defaults only the default test.
- Upstream: no issue found.

#### Exported class is compiled as a prop {#sec-annex-f-export-class}

Violates [[ref:legacy.props.specifier-class]]. `class Foo {} export { Foo }` becomes a prop, and instantiating the component throws.

Minimal reproduction (test `91-legacy/props-export-class-specifier`):

```svelte
<script>
	class Foo {}
	export { Foo };
</script>

<p>{typeof Foo}</p>
```

- Expected failures: `91-legacy/props-export-class-specifier [client]`, `91-legacy/props-export-class-specifier [hydrate]`.
- Evidence: A regression of 5.0.0-next.142 (sveltejs/svelte#11794); Svelte 4 exported the class.
- Upstream: no issue found.

#### Classes used as legacy state crash the component {#sec-annex-f-each-class}

Violates [[ref:legacy.state.each-item-class]], [[ref:legacy.state.mutated-class]]. A class referenced in an each collection whose item is updated, or mutated and referenced in the template, becomes a source that is never initialized.

Minimal reproduction (test `91-legacy/state-mutated-class`):

```svelte
<script>
	class Counter {}
	Counter.n = 1;
</script>

<button on:click={() => (Counter.n += 1)}>{Counter.n}</button>
```

- Expected failures: `91-legacy/state-each-class-collection [client]`, `91-legacy/state-each-class-collection [hydrate]`, `91-legacy/state-mutated-class [client]`, `91-legacy/state-mutated-class [hydrate]`.
- Evidence: Svelte 4 renders both components and updates them; 5.0.0 and the later versions tried throw. A class binding is classified as state, and the client transform has no case that makes its declaration a source. The tests are classified in two places: in experiments, excluding classes in one fixed only the mutated-class test, and excluding them in the other, or in both, did not fix the each test. For the each case, the same crash was fixed for imports (sveltejs/svelte#13892, issue sveltejs/svelte#13876) and functions (sveltejs/svelte#17431, issue sveltejs/svelte#17393); these changes do not touch the mutated case, for which they are an analogy only.
- Upstream: no issue found.

#### Compound assignment to an implicitly declared binding reads its source {#sec-annex-f-implicit-compound}

Violates [[ref:legacy.reactive.implicit-declaration]]. On the client, a reactive statement `$: x += 1` (or `??=`, or any other compound or logical operator) whose target is implicitly declared uses the internal source object of `x` as the left operand instead of the value of `x`, so `x` becomes `[object Object]1` (and `y ??= 5` keeps the source object). The server evaluates the operator on the value and renders `NaN`.

Minimal reproduction (test `91-legacy/reactive-implicit-compound-assignment`):

```svelte
<script>
	$: x += 1;
	$: y ??= 5;
</script>

<p>{x} {y}</p>
```

- Expected failures: `91-legacy/reactive-implicit-compound-assignment [client]`, `91-legacy/reactive-implicit-compound-assignment [hydrate]`.
- Evidence: The analysis declares the binding for any assignment operator, with the left-hand identifier as the declaring node. The client transform rewrites `x += 1` as `x = x + 1` with the same identifier node on the right (`build_assignment_value`), and `build_getter` does not transform an identifier that is the declaring node of its binding (`client/utils.js`, unchanged since sveltejs/svelte#12780, commit 57a7b0cd4, and on main). With a declared binding (`let x; $: x += 1;`) or with `$: x = x + 1` the value is read. The server and the client disagree. Svelte 4 was not checked.
- Upstream: no issue found.

### Diagnostics {#sec-annex-f-chapter-92-diagnostics}

#### Tag names of inherited properties crash the accessibility checks {#sec-annex-f-a11y-prototype}

Violates [[ref:a11y.prototype-names]]. An element named `constructor` makes compilation fail with an internal TypeError.

Minimal reproduction (test `92-diagnostics/prototype-names`):

```svelte
<constructor></constructor>
<toString></toString>
<valueOf></valueOf>
```

- Expected failures: `92-diagnostics/prototype-names [compile]`.
- Evidence: The lookup (since sveltejs/svelte#1721, moved by sveltejs/svelte#16345) is guarded by a truthiness test meant for names without an entry; other unknown names compile.
- Upstream: no issue found.

## Defects fixed upstream {#sec-annex-f-fixed}

These defects are present in the pinned version and fixed on the main branch.

### Spread functions are not passed to `setAttribute` {#sec-annex-f-renderer-spread-function}

Violates [[ref:renderer.attr.value-as-is]]. A spread property whose value is a function is not passed to the renderer of a custom renderer component.

Minimal reproduction (test `22-custom-renderers/attribute-spread-function-value`):

```svelte
<svelte:options customRenderer="./renderer.js" />
<script>
	const fn = () => {};
	const props = { fn, b: 2 };
</script>
<box {...props}></box>
```

- Expected failures: `22-custom-renderers/attribute-spread-function-value`.
- Evidence: sveltejs/svelte#19431, fixed by sveltejs/svelte#19433 (commit 35753ba31).
- Upstream: fixed on main, not released with the pinned version.

### Content after a mismatched branch survives a boundary error {#sec-annex-f-boundary-hydrate-mismatch}

Violates [[ref:svelte-boundary.catch.render]], [[ref:svelte-boundary.failed]]. When a branch inside a boundary does not match the server output during hydration and the branch created on the client throws, the server-rendered content after the branch stays next to the `failed` snippet.

Minimal reproduction (test `16-special-elements/boundary-hydrate-client-error-after-mismatch`):

```svelte
<script>
	function boom() {
		throw new Error('oops');
	}
</script>

<svelte:boundary>
	{#if $effect.tracking()}
		{boom()}
	{/if}
	<p>content</p>
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
<p>after</p>
```

- Expected failures: `16-special-elements/boundary-hydrate-client-error-after-mismatch [hydrate]`.
- Evidence: sveltejs/svelte#19020, fixed by sveltejs/svelte#19021 (commit f076077c6), whose sample `hydration-mismatch-error-boundary` covers the same path. The test passes on main at commit 0dfc773fb.
- Upstream: fixed in svelte 5.60.0, after the pinned version.

### An each block with an empty else clause throws when items are added {#sec-annex-f-each-empty-else}

Violates [[ref:each.fallback]]. When the list of an each block whose else clause is empty becomes non-empty, the client throws a `TypeError` (`Cannot read properties of null (reading 'start')`, in `move` of `each.js`), so the items are not shown. Custom renderers fail the same way.

Minimal reproduction (test `09-control-flow/each-fallback-empty-grow`):

```svelte
<script>
	let items = $state([]);
</script>

<button onclick={() => (items = ['a'])}>add</button>
<output>{#each items as item}<p>{item}</p>{:else}{/each}</output>
```

- Expected failures: `09-control-flow/each-fallback-empty-grow [client]`, `[hydrate]`. The generated tests of [[ref:sec-annex-d-elements-rblocks]] meet it with seeds that are not in the suite.
- Evidence: sveltejs/svelte#19307, fixed by sveltejs/svelte#19321 ("fix: omit empty each fallback callbacks", merge commit 74a4958ce).
- Upstream: fixed on main, not released with the pinned version.

## Unclear items {#sec-annex-f-unclear}

The following behavior is unclear. This document leaves it implementation-defined, and no test asserts it:

- **Custom property wrapper of custom renderer content in SVG positions** ([[ref:renderer.attr.custom-properties-wrapper]]): in a custom renderer component, a component with custom properties is wrapped in an element created with `createElement('g')`, without `display: contents`, when the compiler infers the SVG namespace from the names of the surrounding elements (inside an element named `svg`, or next to elements with SVG names such as `path`), and in `svelte-css-wrapper` otherwise (`3-transform/client/visitors/shared/component.js`, which does not check for a custom renderer). For a defect: the documentation says that the elements of a custom renderer component "have no special meaning to Svelte", and the author of sveltejs/svelte#18042 wrote that "every special case for the DOM should be skipped in custom renderers" (about runtime special cases). For intent: the same pull request kept the namespace inference for white space, and its custom renderer branch of `css_props` handles a wrapper without a base style, which only the `g` wrapper is. The code is unchanged on main. The test `22-custom-renderers/component-custom-properties-svg-names` checks only that one wrapper carries the custom properties.
- **`svelte:element` whose tag is nullish on the client only** ([[ref:svelte-element.hydrate]]): rendered on the server with a tag and hydrated with a nullish tag, the reference keeps the server-rendered element, which a client-side mount does not create (`svelte-element.js`, `element`, claims the element before it evaluates the tag and never removes it). For a defect: blocks that select a different branch than the server remove the server content ([[ref:if.hydrate.mismatch]]), and the element stays when the tag later becomes truthy, next to the new one (reproduced on 5.59.2). For intent: a Svelte maintainer described keeping the server's element for a different tag as expected (sveltejs/svelte#14272), which the specification leaves implementation-defined. Found by the Lean model of server rendering ([[ref:sec-annex-d-ssr-findings]]). Is a nullish client tag to remove the server-rendered element?
- **`bind:this` after the outros of a replaced instance** ([[ref:component.bind.this.dynamic]], [[ref:sec-bindthis]]): on a dynamic component element whose components have outros, the switch binds the new instance, and when the outros of the old instance finish its BindThis teardown reads the bound value through the teardown view of [[ref:transition.outro.teardown-view]], sees the old instance and assigns null, so the binding is null while the new instance is shown (reproduced on 5.59.2). For a defect: sveltejs/svelte#8891 reported the same symptom for Svelte 4 ("incorrectly nulling the bound value, in situations where the variable has since been bound to another element") and was closed as fixed in Svelte 5; the teardown view came later (sveltejs/svelte#15469, sveltejs/svelte#19030). For intent: the teardown view is applied to every teardown, and the algorithms of this document, read together, give the same result. Found by the Lean model of [[ref:sec-annex-d-render-integration]], whose generated tests accept both values. Is the teardown of BindThis to read the current value?
- **`toStore` started after its effect was destroyed** ([[ref:sec-store-tostore]], [[ref:lib.store.tostore.update]]): a store returned by `toStore` inside an effect P and started (subscribed to) for the first time, or again, after P was destroyed creates its effect root as a child of P, which no traversal reaches, so later changes are not delivered (reproduced on 5.59.2, `index-client.js` sets `active_effect` to the captured effect around `effect_root`). For a defect: [[ref:lib.store.tostore.outlives-parent]] keeps a store that was started while P existed. For intent: the captured effect is set on purpose so that the root is traversed with P, and no source speaks of a start after P is gone. Found by the Lean model of [[ref:sec-annex-d-stdlib-ext]] (`tostore_late_start`). Is a store started after P was destroyed to deliver changes?
- **Boolean attribute names on elements whose property does not reflect them** ([[ref:attr.runtime.boolean]]): for `<div disabled={v}>`, the reference client sets the property `disabled`, which creates no attribute on a `div`, while server rendering outputs `disabled=""` for a truthy value and hydration keeps it, so the DOM after hydration differs from the DOM after `mount`. For a defect: Svelte 4 used the property only for the elements to which the attribute applies (`applies_to` in its `attribute_lookup`) and set the attribute otherwise. For intent: Svelte 5 dropped that table from the start (commit fe8a9ce31), and the reference's own tests do not use such attributes. Is the client to set the attribute, or the server to omit it?
- **A value of `transformError` that `JSON.stringify` does not serialize** ([[ref:svelte-boundary.server.failed]], [[ref:sec-svelte-boundary-hydration]]): `render(C, { transformError: () => undefined })` (or a function as the value), where C has a boundary with a `failed` snippet whose content throws, throws `TypeError: Cannot read properties of undefined (reading 'replace')` instead of rendering the `failed` snippet (`#serialize_failed_boundary` in `internal/server/renderer.js` calls `replace` on the result of `JSON.stringify`). For a defect: the crash was introduced by the escaping of the serialization in commit 0298e9793 (a security fix); before it, the comment contained the text `undefined`. For intent: the documentation says that `transformError` "must return a JSON-stringifiable object" (sveltejs/svelte#17672 introduced it with that condition).
- **A const tag referenced from a component nested inside a snippet prop, with `experimental.async`** ([[ref:snippet.props.const-reference-async]]): `<Child>{@const x = f()}{#snippet prop()}<Child>{#snippet t()}{x}{/snippet}</Child>{/snippet}</Child>` is accepted, and server rendering throws a `ReferenceError` (`x is not defined`), as without the option; the reference to the same binding directly in `prop` is rejected. The check in `2-analyze/visitors/Identifier.js` stops at the first component on the path. Its comment limits it to a snippet block "at the same level", but the binding is as unavailable in the nested snippet as in `prop`. Reproduced with 5.59.2.
- **`non_reactive_update` for a reassigned snippet** ([[ref:state.warn.non-reactive-update]]): `{#snippet s()}x{/snippet}<button onclick={() => (s = null)}>b</button>` in runes mode gets `non_reactive_update` at the name of the snippet, whose only mention in the template is its own declaration (the loop over the bindings of the instance scope in `2-analyze/index.js` counts the snippet block as a reference; reproduced on 5.59.2). For a defect: the requirement names plain variables of the scripts, and the snippet is not rendered, so no update is lost. For intent: a reassigned snippet that is rendered does not update the template, which is what the warning reports. Found by the unified check of [[ref:sec-annex-d-static-unified]]; `03-scoping/assign-allowed-global-and-snippet` lists no warnings.

The six items that were listed here earlier were decided by a Svelte maintainer, and this document was updated accordingly:

- **Debug tag in legacy mode** ([[ref:debug.legacy-rerun]]): a defect. The untrack of sveltejs/svelte#13690 was meant only for deep changes; a reassigned argument must be logged again ([[ref:sec-annex-f-debug-legacy]]).
- **String-literal import of `beforeUpdate`** ([[ref:source.import.before-after-update]]): intended. The runtime error `lifecycle_legacy_only` is enough, and no compile error is required ([[ref:sec-annex-f-intended]]).
- **Empty class on the server** ([[ref:attr.class.server]]): a defect. The server must output no class attribute, like the client ([[ref:sec-annex-f-class-empty]]).
- **Content that is only a no-break space next to a `children` snippet** ([[ref:snippet.props.conflict]]): a defect. The content is a `snippet_conflict` ([[ref:sec-annex-f-snippet-conflict-nbsp]]).
- **Holes and undefined elements in the dependency array of a derived store** ([[ref:lib.store.derived.falsy]]): undefined behavior ([[ref:sec-undefined-behavior]]). This document places no requirement on it, lists it in Annex E ([[ref:sec-annex-e-00-front-undefined]]), and no test asserts it.
- **Class components of custom renderers** ([[ref:renderer.mount.class-component-new]], [[ref:renderer.mount.class-component-new-dom-target]]): intended. `new` mounts with the component's own renderer, so a target of that renderer works and a DOM target throws ([[ref:sec-annex-f-intended]]).

For the following confirmed defects only the remedy is unclear:

- [[ref:sec-annex-f-for-await]]: is top-level `for await` to be supported or rejected, and with which code?
- [[ref:sec-annex-f-class-expression]]: is a class expression whose name starts with `$` to be rejected or accepted?
- [[ref:sec-annex-f-store-global]]: is a name such as `$1foo` to be rejected, or to be a plain global reference?
- [[ref:sec-annex-f-snippet-module-name]]: is the snippet to shadow the module binding, or is `declaration_duplicate` to be reported?
- [[ref:sec-annex-f-flushsync-throws]]: are the pending changes to be flushed in a microtask, or before the exception propagates?
- [[ref:sec-annex-f-model-lost-deps]]: is an effect to be re-entered by its own nested `flushSync()`, or is the run to be deferred?
- [[ref:sec-annex-f-pending-untracked]]: is the untracked call to return the count, or to throw `effect_pending_outside_reaction`?
- [[ref:sec-annex-f-group-unresolved]]: is the expression to be accepted or rejected with a code?
- [[ref:sec-annex-f-default-value-server]] and [[ref:sec-annex-f-textarea-hydrate]]: is the server (hydration) to follow mount in full, including the value of the bound variable?
- [[ref:sec-annex-f-attach-order]]: is the code to be corrected, or the documented order to be limited to delegated events?
- [[ref:sec-annex-f-let-destructure]]: are these patterns to be supported or rejected?
- [[ref:sec-annex-f-for-heads]]: is such a head to assign, or to be rejected?
- [[ref:sec-annex-f-state-fields]]: is `['x'] = 1` after `x = $state(0)` to be kept, or to be rejected as a duplicate?
- [[ref:sec-annex-f-each-class]]: is the class to become reactive, as in Svelte 4, or only not to crash?

## Behavior found to be intended {#sec-annex-f-intended}

The following candidates were intended behavior. The specification was corrected and they are no longer expected failures.

- A boolean attribute whose dynamic value is `''` is absent on the client ([[ref:attr.runtime.boolean]]); the server is the defect ([[ref:sec-annex-f-attr-boolean-empty]]).
- Class expressions whose name starts with `$` and has a lower-case letter, or that occur in the module script, give the diagnostics of [[ref:scope.dollar.class-expression]].
- During server rendering a derived is memoized, and is not evaluated again after a write or an override ([[ref:derived.server.memo]]; sveltejs/svelte#17674, sveltejs/svelte#15964).
- Temporal dead zone checks of each patterns, snippet parameters and const tags are guaranteed only in development mode ([[ref:each.context-pattern.tdz]], [[ref:snippet.params.defaults-tdz]], [[ref:const.forward-reference-runes]]; sveltejs/svelte#10714, sveltejs/svelte#15369).
- An exception thrown by a derived that is declared outside a boundary, and that is read in the boundary's content only by an expression that reads nothing else that changed, propagates out of `flushSync()` and is not handled by the boundary ([[ref:svelte-boundary.catch.update-outside-derived]]); sveltejs/svelte#16091 changed the reference sample `error-boundary-12` to assert this, and its description says that a boundary must not trigger depending on where a value is read first.
- A key that is `NaN` is volatile ([[ref:each.key.volatile]]; sveltejs/svelte#18707).
- Without `experimental.async`, a reference from a snippet prop to a const tag is not a compile error ([[ref:snippet.props.const-reference]]; sveltejs/svelte#16643).
- Spread touch handlers are not passive in every form ([[ref:event.spread.passive]]; sveltejs/svelte#13322, sveltejs/svelte#12639).
- The constructors of the reactive map and set accept falsy values in production mode, and entries are not validated there ([[ref:lib.reactivity.map.constructor-invalid]], [[ref:lib.reactivity.set.constructor]]; sveltejs/svelte#10803, sveltejs/svelte#10781, sveltejs/svelte#14103).
- An import of `beforeUpdate` or `afterUpdate` from `svelte` whose imported name is a string literal is not a compile error in runes mode; calling it throws `lifecycle_legacy_only` ([[ref:source.import.before-after-update]]). Decided by a Svelte maintainer; this document already followed the reference implementation.
- With `compatibility.componentApi` set to 4, `new` on a custom renderer component mounts it with its own renderer, so a target of that renderer works and a DOM target throws ([[ref:renderer.mount.class-component-new]], [[ref:renderer.mount.class-component-new-dom-target]]; sveltejs/svelte#19309). Decided by a Svelte maintainer; this document already followed the reference implementation and now states it more plainly.

## Observations not investigated {#sec-annex-f-observations}

These were noticed during the review. They have no test, and whether they are defects was not decided.

- Siblings of `svelte:boundary` are ignored by the sibling search of the style analysis (reproduced). The same holds for `{@html ...}` tags (reproduced), which [[ref:sec-css-selector-analysis]] lists among the cases in which the analysis does not over-approximate.
- Escapes in the values of attribute selectors are not decoded (reproduced).
- A nullish `value` attribute next to `defaultValue` on a server-rendered input is handled like a present value ([[ref:attr.server.default-value]]).
- Unknown compiler options with the name of a property of `Object.prototype` may not be reported.
- Listeners of custom elements may be registered again when an element is connected again.
- The documentation says that an empty number input yields `undefined`; the runtime gives `null`.
- `prop++` with a BigInt or string value, and updates of deriveds with a string value on the server, may not convert like ECMAScript (from reading only).
- In legacy mode a function declaration that is mutated and referenced in the template crashes the component like a class ([[ref:sec-annex-f-each-class]]; reproduced, no test).
- A snippet parameter default that refers to its own parameter in a closure is compiled like the reference to a later one ([[ref:sec-annex-f-const-closure]]; compiled output only).
- Other checks of the runes flag may be affected like [[ref:sec-annex-f-unsafe-mutation]].
- The executable model isolated further mechanisms in which the reference and the specification, or both and the documentation, differ ([[ref:sec-annex-d-model-open]]). Reproduced, not reviewed:
  - An effect re-entered by its own flush throws a `TypeError` if the inner run reads fewer signals (since 5.58.1); not the code of [[ref:sec-annex-f-model-lost-deps]].
  - An effect whose first run threw is run again by the specification although the versions it recorded hold, and by the reference only up to 5.58.0 ([[ref:sec-isdirty]]).
  - An effect that was invalidated by its own write and read nothing is removed from the tree before it runs again (since 5.58.1); the documentation does not ask for the run.
  - Dirty deriveds are checked against runs that a batch keeps, and batches are merged outside async mode, which changes the order or number of evaluations and runs.
- The model of async updates found four differences in which the reference shows a value of a batch that is not committed or a stale one ([[ref:sec-annex-d-async-full]]; reproduced on 5.59.2 and on main at commit b3d8f3e68, not reduced to a test):
  - With `d = $derived(s0 ? s0 : s1)` read by `{s0} {s1} {await q(d)}`, a write `s0 = 10` in one batch and then `s1 = 11` in a second batch: the view of the first batch drops the dependency of `d` on `s1`, so the second batch is committed without waiting for the async expression, and the paragraph shows `0 11 1000` instead of `0 0 1000` ([[ref:sec-commitbatch]], [[ref:async.batch.wait]]).
  - A boundary whose async expression calls `getAbortSignal()` shows a value written by a batch that is not committed (`<p>0 a0</p><div>b1</div>`).
  - A boundary with a `pending` snippet keeps stale content after the batch that wrote its dependency was committed (`<p>1 a1</p><div>b0</div>`).
  - In one generated program (`gen-07-148`, seed 7), the root shows the value of the replaced run after it settles.
- The Lean models of row 08 ([[ref:sec-annex-d-async-row08-findings]]) found, on generated programs of seeds 2 to 5 that are not in the suite: an async expression evaluated again with the request of a run that has just settled, and the update then not shown; two settlements in one task that combine two batches that do not overlap; an update committed without the evaluation its view requires; and a rejection inside a boundary that shows its `pending` snippet handled at once when the pending work is in a nested boundary without a `pending` snippet, but at the reveal otherwise. Reproduced on 5.59.2, not reduced to a test.
- `@keyframes /*x*/ foo` is renamed by inserting the prefix before the comment, while `animation: foo` is rewritten to the prefix followed by `foo`, so the animation refers to keyframes that do not exist ([[ref:css.keyframes.reference]], whose name is the prelude without comments; compiled output only, not observable in the conformance harness).
- The `svelte-ignore` code `module-script-reactive-declaration` of legacy mode is mapped to `reactive_declaration_module_script`, a warning that was renamed to `reactive_declaration_module_script_dependency` (commit 57a4b5d19, sveltejs/svelte#12824), so the legacy word no longer suppresses it ([[ref:sec-svelte-ignore-evaluation]]; reproduced, no test).
- A nested namespace declaration in TypeScript (`namespace N { declare namespace M { const a: number; } }`) is rejected with `typescript_invalid_feature`, and `namespace N.M { export type T = number; }` makes the compiler throw an internal error ([[ref:ts.invalid.namespace]]; reproduced, no test).
- In a constructor, `this.x ||= $state(0)` after a class field `x = 1` is rejected with `duplicate_class_field` instead of `state_invalid_placement`: the compound assignment is treated as a state field declaration for the duplicate check ([[ref:state.field.invalid-operator]], [[ref:state.field.duplicate-member]]; reproduced, no test).

When the pinned version is updated, sveltejs/svelte#19467 (commit 90718c0d8, `bind:this` in custom renderers) and sveltejs/svelte#19437 (commit 0f61bdd1b, `checked` and `value` passed as they are) change behavior that this document specifies.
