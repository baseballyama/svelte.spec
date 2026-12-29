---
id: sec-annex-f
title: "Annex F (informative): Known defects of the reference implementation"
---

This annex lists the known deviations of the reference implementation, svelte 5.59.2, from this document. It adds no requirement. "Confirmed" below means confirmed by the review process of this document, not by the Svelte maintainers: these entries are proposals that have not been reported to or accepted by the Svelte project unless an entry says so. Every entry of the expected failures of the reference (`tests/adapters/reference.expected-failures.json`) is described here.

A deviation is listed as a **confirmed defect** if a review of the sources that were found (the commits and pull requests that introduced or changed the code, issues, documentation, tests of the reference implementation, earlier versions) supports it, and a second review, which tried to show that the behavior is intended, agreed. Which of these sources exist, and what they say, differs between the items; that no source speaks of intent is not by itself taken as evidence of a defect. That two tests of an entry show a similar symptom does not mean that one change would correct both; where this was tried, the entry says so. Where the behavior turned out to be intended, this document was corrected instead ([[ref:sec-annex-f-intended]]). Where the sources do not settle the question, the item is listed as unclear ([[ref:sec-annex-f-unclear]]). A consequence that was reproduced but not reviewed is marked as such. The proofs of Annex D.1 ([[ref:sec-annex-d-lean]]) hold for the specified algorithms under the abstractions that clause states; a deviation from a proved property is a defect if the algorithm expresses the intended behavior, which is why the model defects are reviewed like the others.

Each entry names the violated requirements, describes the behavior of the reference implementation, and gives a minimal reproduction, which is the source of one conformance test. The evidence is abridged: the NOTE next to the violated requirement has the details, including commits. The expected failures were also run against the main branch of the reference implementation at commit b7d22d3f1 (after svelte 5.61.1): the tests of [[ref:sec-annex-f-fixed]] pass there, and all others fail, except the tests that the Upstream line of an entry names as corrected. A test that asserts an empty list of warnings can fail there only because of the deprecation warnings that main adds for legacy syntax. Remarks in the entries about "main" at another commit are from earlier reviews. "No issue found" means that the searches of the reviews found no issue or pull request that reports the defect; they were not exhaustive.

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

#### The exported name of `export * as` is taken for a reference {#sec-annex-f-namespace-export-reference}

Violates [[ref:source.module.evaluation]], [[ref:source.module.store-subscription]], [[ref:state.warn.referenced-locally]]. In a Svelte module or a module script, the name `s` of `export * as s from '...'` is treated as a reference to a local binding `s`. If that is a state variable or a derived, the client output is `export * as $.get(s) from ...`, which does not parse, and `state_referenced_locally` is emitted. A name such as `$s` is rejected with `store_invalid_subscription_module` when `s` is declared, and a name such as `$$s` with `global_reference_invalid`.

Minimal reproduction (tests `01-source/module-reexport-namespace-same-name` and `04-state/warn-referenced-locally-namespace-export`; `01-source/module-reexport-namespace-dollar-name` has the store name):

```js
let s = $state(1);
s = 2;

export * as s from './other.js';
```

- Expected failures: `01-source/module-reexport-namespace-same-name [client]`, `01-source/module-reexport-namespace-dollar-name`, `04-state/warn-referenced-locally-namespace-export`.
- Evidence: The generated code is no valid program. The same declaration works when no local binding has the name, and sveltejs/svelte#14768, which asked for `export * as` in `.svelte.js` files, was fixed. The package `is-reference` has no case for `ExportAllDeclaration` and gives `true` for its `exported` name. The specifiers of `export { x } from` have a similar defect with another cause ([[ref:sec-annex-f-reexport]]).
- Upstream: no issue found. The compiler gives the same results on main at commit b7d22d3f1 (svelte 5.61.1).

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
- Upstream: top-level `for await` is supported in async mode by sveltejs/svelte#19688, commit 6342deb8f, after svelte 5.61.1. There it also selects runes mode, which differs from [[ref:mode.for-await]] ([[ref:sec-annex-f-later-changes]]), so `01-source/tla-for-await-default-mode-async`, `90-formal-static/for-await-000` and `90-formal-static/for-await-006` still fail.

#### A re-export marks a legacy component {#sec-annex-f-reexport-marks}

Violates [[ref:mode.unmarked.declaration-tag]], [[ref:source.export.reexport-not-local]]. An export specifier of a declaration with a `from` clause makes a legacy component marked ([[ref:sec-unmarked-legacy]]) if a `let` binding has the same name, although the specifier does not refer to it. A declaration tag is then rejected with `declaration_tag_no_legacy_mode`.

Minimal reproduction (test `01-source/mode-unmarked-reexport-same-name`):

```svelte
<script>
	let x = 1;
	export { x } from './y.js';
</script>

{const a = 1}
<p>{a}</p>
```

- Expected failures: `01-source/mode-unmarked-reexport-same-name`.
- Evidence: The same component is accepted if the specifier has another name. The condition for `maybe_runes` (`2-analyze/index.js`) reads `node.specifiers` without looking at `node.source`. This is the confusion of [[ref:sec-annex-f-reexport]] in another check; sveltejs/svelte#14620 corrected it in a third one.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### A `var` declaration in a block loses its rune {#sec-annex-f-block-var-initializer}

Violates [[ref:store.sub.rune-declared-by-rune]], [[ref:mode.rune-reference]], [[ref:ce.compile.boolean-inference]]. A `var` declaration nested in a block or control-flow statement and initialized with a rune call is not recognized as such when the variable has the name of the rune. `$state` is then taken for a subscription to the store `state`: the component is compiled in legacy mode with the warning `store_rune_conflict`, and throws when it is created. In a custom element, a name of the `props` configuration does not get the type `"Boolean"` from such a declaration with a Boolean literal (`if (true) { var p = false; }`), as it does from a top-level one (test `19-custom-elements/compile-boolean-inference-var-block`).

Minimal reproduction (test `01-source/mode-rune-initialized-block-var`):

```svelte
<script>
	if (true) {
		var state = $state(0);
	}
</script>

<button onclick={() => state++}>{state}</button>
```

- Expected failures: `01-source/mode-rune-initialized-block-var`, `19-custom-elements/compile-boolean-inference-var-block [client]`.
- Evidence: The same declaration at the top level, or with another variable name, works. For a `var` in a nested block, `Scope.declare` (`scope.js`) calls `this.parent.declare(node, kind, declaration_kind)` without the argument `initial`, which the next line passes on for an import; the check in `2-analyze/index.js` ("const state = $state(0) is valid") then finds no initializer. The code dates from the initial Svelte 5 compiler (commit fe8a9ce31).
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### An exported import or reassigned function is a snapshot {#sec-annex-f-exported-import}

Violates [[ref:source.interface.instance-export-value]], [[ref:source.interface.instance-export-module-binding]]. When an export specifier of the instance script names an import, or a function declaration that the script reassigns, the property of the instance exports object keeps the value that the binding had when the instance was created.

Minimal reproduction (test `01-source/instance-exports-function-reassigned`, `Child.svelte`):

```svelte
<script>
	function f() {
		return 'old';
	}

	function change() {
		f = () => 'new';
	}

	export { f, change };
</script>
```

After `child.change()`, `child.f()` still returns `'old'`. In the generated test, the component exports an import, and the exporting module changes its value.

- Expected failures: `01-source/instance-exports-function-reassigned`, `90-formal-pkg-01-source-text-05/defect-exported-import [client]`.
- Evidence: With the option `dev`, and for a `let` variable, the property is a getter and gives the current value. `3-transform/client/transform-client.js` (`component_returned_object`) emits a getter for `let` and `var` bindings and, outside development mode, a data property for every other binding that is read as an identifier (sveltejs/svelte#12345, commit e8c3729fc), which is right for constants only.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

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
- Upstream: fixed by sveltejs/svelte#19887 (commit 28a2c00b7), merged after commit b7d22d3f1; not run here.

#### A comment after one that ignores the bidirectional character warning is not evaluated {#sec-annex-f-bidi-ignore-evaluation}

Violates [[ref:markup.ignore.unknown-code]], [[ref:markup.ignore.legacy-code]]. For a text node with bidirectional control characters, the comments before it are read only up to the first one that lists `bidirectional_control_characters`. An unknown or legacy word of a later comment, which applies to no node, is not reported.

Minimal reproduction (test `02-markup/bidi-ignore-later-comment-unknown-code`, in runes mode):

```svelte
<!-- svelte-ignore bidirectional_control_characters -->
<!-- svelte-ignore foo -->
a&#x202a;
```

- Expected failures: `02-markup/bidi-ignore-later-comment-unknown-code`.
- Evidence: With the two comments in the other order, `unknown_code` is reported (test `02-markup/bidi-ignore-earlier-comment-unknown-code`). `2-analyze/visitors/Text.js` collects the comments with `is_ignored ||= extract_svelte_ignore(...)` (sveltejs/svelte#15893, commit aa041a9e6), and the operator skips the call that also reports the codes.
- Upstream: no issue found. The compiler gives the same result on main at commit b7d22d3f1 (after svelte 5.61.1).

#### String literals and comments of nodes that the analysis does not visit {#sec-annex-f-unvisited-nodes}

Violates [[ref:text.warning.bidi-js]], [[ref:markup.ignore.script]], [[ref:markup.ignore.unknown-code]]. The analysis does not visit the parts of an import declaration, the patterns of each and await blocks, the call expression of a render tag (it visits the callee and the arguments), and the functions of a `bind:` directive with a getter and a setter (it visits their bodies). A string literal with a bidirectional control character in an import declaration or in such a pattern is not reported. A `svelte-ignore` comment directly before the call of a render tag or before the getter suppresses nothing, and its unknown words are not reported.

Minimal reproduction (test `02-markup/ignore-js-comment-render-tag`, in runes mode):

```svelte
{#snippet s(a)}{a}{/snippet}
{@render /* svelte-ignore perf_avoid_nested_class */ s(() => {
	class A {}
	return A;
})}
```

The compiler emits `perf_avoid_nested_class`. The same comment and expression in an expression tag give no warning.

- Expected failures: `02-markup/ignore-js-comment-render-tag`, `02-markup/ignore-js-comment-render-tag-unknown-code`, `02-markup/ignore-js-comment-bind-function`, `02-markup/bidi-js-import-source`, `02-markup/bidi-js-each-pattern`, `02-markup/bidi-js-then-pattern`, `02-markup/bidi-js-catch-pattern`.
- Evidence: `ImportDeclaration.js`, `EachBlock.js`, `AwaitBlock.js`, `RenderTag.js` and `BindDirective.js` (`2-analyze/visitors`) do not call `next()`, or visit only some of the children, while the comments and the literals are read by the visitors of the nodes themselves. The missing early errors in the same nodes are described in [[ref:sec-annex-f-block-pattern-unchecked]] and [[ref:sec-annex-f-bind-functions]].
- Upstream: no issue found. The compiler gives the same results on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Empty class renders an empty attribute on the server {#sec-annex-f-class-empty}

Violates [[ref:attr.class.server]], [[ref:attr.class.static-empty]]. For an empty class String, server rendering outputs `class=""` when the value is a string literal or chunks that are folded to one, and when the element has a spread attribute; the client produces no class attribute, and hydration removes it. This is the `class` counterpart of [[ref:sec-annex-f-attr-boolean-empty]]: in both, only the server mode is an expected failure. Empty `style` values were not part of the decision and stay implementation-defined ([[ref:attr.style.server]]).

Minimal reproduction (test `02-markup/class-empty-literal`):

```svelte
<div class={''}></div><div {...{ class: '' }}></div>
```

- Expected failures: `02-markup/class-empty-literal [server]`, `02-markup/class-empty-server-forms [server]`.
- Evidence: The rule that omitted an empty class next to a spread attribute was removed by sveltejs/svelte#15418 (commit 30562b878); string literals are inlined into the output. Decided by a Svelte maintainer: a defect; the server must match the client.
- Upstream: no issue found.

#### A `class` attribute without a value adds the class `true` {#sec-annex-f-class-no-value}

Violates [[ref:attr.class.static-empty]]. When the element is scoped by a style sheet (on the server), or has a `class:` directive (on the client and on the server), a `class` attribute without a value contributes the class name `true`: `<p class>` is rendered as `class="true svelte-hash"`.

Minimal reproduction (test `02-markup/class-no-value-scoped`):

```svelte
<p class>a</p>
<p class class:x={true}>b</p>

<style>
	p { color: red; }
</style>
```

- Expected failures: `02-markup/class-no-value-scoped [client]`, `02-markup/class-no-value-scoped [server]`, `02-markup/class-no-value-scoped [hydrate]`.
- Evidence: Without a scoping class and without directives the result is `class=""` on both sides, and the client gives a scoped element only its scoping class. The value of an attribute without a value is the literal `true` in the compiler; `build_element_attributes` (server `visitors/shared/element.js`) maps it to the empty string only after the scoping class has been appended to `String(true)`, and `build_set_class` (client `visitors/shared/element.js`) and the call of `$.attr_class` pass `true` on.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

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
- Evidence: A crash on a source that the compiler accepts without a diagnostic. With the compile option `fragments: 'tree'` (sveltejs/svelte#15538) the same component mounts and updates (reproduced on 5.59.2). Elements that the HTML parser only moves into the HTML namespace (inside `desc`, `title`, `mi` and the other integration points) are rendered and updated in place; the exception is `annotation-xml` ([[ref:sec-annex-f-ns-annotation-xml]]). Static content that ends foreign content is rendered on `mount`, but hydration reports `hydration_mismatch` and mounts the component anew. Whether such content is to be rendered or rejected with a compile error, as [[ref:sec-content-restrictions]] does for HTML content, is open.
- Upstream: no issue found.

#### Dynamic content of an `annotation-xml` element with HTML content crashes the client {#sec-annex-f-ns-annotation-xml}

Violates [[ref:ns.foreign-breakout.render]]. Dynamic content of an `annotation-xml` element whose `encoding` is `text/html` or `application/xhtml+xml` throws a `TypeError` on `mount`. Hydration and server rendering are correct.

Minimal reproduction (test `02-markup/ns-annotation-xml-integration-point`):

```svelte
<script>
	let n = $state(0);
</script>

<math><semantics><annotation-xml encoding="text/html"><b>{n}</b></annotation-xml></semantics></math>
```

- Expected failures: `02-markup/ns-annotation-xml-integration-point [client]`.
- Evidence: With `fragments: 'tree'` the same component mounts and updates. The compiler takes the name with a hyphen for a custom element and sets `encoding` with `set_custom_element_data` after the element has been created, so the template is `<annotation-xml><b> </b></annotation-xml>`. Without the attribute the element is no HTML integration point, and the HTML parser moves `b` out of `math`. In the other integration points (`desc`, `title`, `mi`), which do not depend on an attribute, the content is rendered in place.
- Upstream: no issue found. The compiler gives the same output on main at commit b7d22d3f1 (svelte 5.61.1).

#### Nested `svg` and `math` get their own namespace with `fragments: "tree"` {#sec-annex-f-ns-fragments-tree}

Violates [[ref:ns.nested-foreign]], [[ref:ns.children-svg]], [[ref:ns.children-mathml]], [[ref:options.fragments]]. With the compile option `fragments: 'tree'`, a `math` element inside `svg` is created in the MathML namespace, and an `svg` element inside `math` in the SVG namespace, with their content.

Minimal reproduction (test `02-markup/ns-nested-foreign-fragments-tree`):

```svelte
<svg><math><mi>x</mi></math></svg>
<math><svg><rect /></svg></math>
```

- Expected failures: `02-markup/ns-nested-foreign-fragments-tree [client]`.
- Evidence: With `fragments: 'html'`, and in the DOM that the HTML parser creates from the server output, `math` is an SVG element and `svg` a MathML element. The two values of the option are to give the same DOM. `fragment_from_tree` (`internal/client/dom/template.js`, sveltejs/svelte#15538, commit d1141a19b) maps the names `svg` and `math` to their namespaces at every depth.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (svelte 5.61.1).

#### Non-array value of a multiple select clears the selection {#sec-annex-f-select-multiple-value}

Violates [[ref:html.select.multiple-invalid]], [[ref:html.select.multiple-nullish]]. For a `select` with `multiple`, a `value` attribute is compiled to an assignment to the `value` property before the selection is updated, and the assignment converts the value to a String. A value that is not an array (a number, `null` or `undefined`, initially or after an update) therefore deselects every option, although the selection that follows keeps it.

Minimal reproduction (test `02-markup/select-multiple-invalid-number`):

```svelte
<select multiple value={123}><option selected>a</option><option>b</option></select>
```

- Expected failures: `02-markup/select-multiple-invalid-nullish [client]`, `02-markup/select-multiple-invalid-nullish [hydrate]`, `02-markup/select-multiple-invalid-number [client]`, `02-markup/select-multiple-invalid-number [hydrate]`, `02-markup/select-multiple-invalid-prod [client]`, `02-markup/select-multiple-invalid-prod [hydrate]`, `90-formal-pkg-02-markup-14/defect-multiple-invalid-dev [client]`, `90-formal-pkg-02-markup-14/defect-multiple-invalid-dev [hydrate]`, `90-formal-pkg-02-markup-14/defect-multiple-invalid-prod [client]`, `90-formal-pkg-02-markup-14/defect-multiple-invalid-prod [hydrate]`, `90-formal-pkg-02-markup-14/defect-multiple-nullish [client]`, `90-formal-pkg-02-markup-14/defect-multiple-nullish [hydrate]`.
- Evidence: The comments of `select_option` ("If value is null or undefined, keep the selection as is", "If not an array, warn and keep the selection as is"), the text and documentation of the warning `select_multiple_invalid_value` ("The selection will be kept as is") and the binding ([[ref:bind.select.multiple-nullish]]) keep the selection. The assignment was introduced by sveltejs/svelte#10848 (commit efe85fcce) and kept by sveltejs/svelte#15326 (commit d8e78f7f5); the checks and the warning were added later by sveltejs/svelte#14816 (commit de8094910) for sveltejs/svelte#14815, an issue about a crash, and its sample checks only the warnings. Calling `select_option` alone keeps the selection (reproduced). The warning is also emitted in production mode, which the expected failures do not concern.
- Upstream: no issue found.

#### The client ignores the expression value of an option with a spread attribute {#sec-annex-f-option-implicit-spread}

Violates [[ref:html.option.implicit-value]]. When an `option` without a `value` has a spread attribute and its content is a single expression tag, the client does not remember the value of the expression, so the option is matched by its text. A value that is not a String selects nothing.

Minimal reproduction (test `90-formal-pkg-02-markup-14/defect-option-implicit-spread`):

```svelte
<select value={2}><option {...{}}>{1}</option><option {...{}}>{2}</option></select>
```

- Expected failures: `90-formal-pkg-02-markup-14/defect-option-implicit-spread [client]`, `90-formal-pkg-02-markup-14/defect-option-implicit-spread [hydrate]`.
- Evidence: Server rendering selects the second option, and so does the client without the spread attribute. `RegularElement.js` (client `visitors`) sets the synthetic value only under `!has_spread`. Found by the Lean model of package 02-markup-14.
- Upstream: no issue found. The same code is in a checkout of main at 5.61.1.

#### A changed text of an option does not update the selection {#sec-annex-f-select-option-text-update}

Violates [[ref:html.select.value-update]]. When the text or the single expression tag of an `option` without a `value` attribute changes, the option has another value, but the selection is not matched with the value of the `select` again.

Minimal reproduction (test `90-formal-pkg-02-markup-14/defect-value-update-text`):

```svelte
<script>
	let i = $state(1);
</script>

<button onclick={() => i++}>next</button>
<select value={2}><option>a</option><option>{i}</option></select>
```

- Expected failures: `90-formal-pkg-02-markup-14/defect-value-update-text [client]`, `90-formal-pkg-02-markup-14/defect-value-update-text [hydrate]`.
- Evidence: With `<option value={i}>` the option is selected. The `MutationObserver` of `init_select` observes `childList` and the attribute `value`, but neither the text nor the remembered value. Found by the Lean model of package 02-markup-14.
- Upstream: no issue found. The same code is in a checkout of main at 5.61.1.

#### The `value` attribute of a textarea is recognized on the server only in lower case {#sec-annex-f-textarea-value-case}

Violates [[ref:html.textarea.server]], [[ref:attr.runtime.case]]. `<textarea Value={x}>` is rendered on the server with a `value` attribute and without text, so the element is empty until hydration.

Minimal reproduction (test `90-formal-pkg-02-markup-14/defect-server-value-case`):

```svelte
<script>
	let z = $state('x');
</script>

<textarea Value={z}></textarea>
```

- Expected failures: `90-formal-pkg-02-markup-14/defect-server-value-case [server]`.
- Evidence: `shared/element.js` (server `visitors`) compares `attribute.name === 'value'` with the name as written, although it writes the name in lower case. Found by the Lean model of package 02-markup-14.
- Upstream: no issue found. The same code is in a checkout of main at 5.61.1.

#### An undefined `value` of a spread attribute is remembered as null {#sec-annex-f-select-spread-undefined}

Violates [[ref:html.select.value-update]], [[ref:html.select.spread]]. When the `value` property of a spread attribute of a `select` becomes `undefined`, the client remembers `null` as the current value. When the options change afterwards, an option whose value is `null` is selected, and an option whose value is `undefined` is not.

Minimal reproduction (test `90-formal-pkg-02-markup-14/defect-spread-value-undefined`):

```svelte
<script>
	let value = $state('b');
	let more = $state(false);
</script>

<button onclick={() => (value = undefined)}>1</button>
<button onclick={() => (more = true)}>2</button>
<select {...{ value }}><option value="b">b</option>{#if more}<option value={undefined}>u</option>{/if}</select>
```

- Expected failures: `90-formal-pkg-02-markup-14/defect-spread-value-undefined [client]`, `90-formal-pkg-02-markup-14/defect-spread-value-undefined [hydrate]`.
- Evidence: With `<select {value}>` the new option is selected (test `90-formal-pkg-02-markup-14/value-update-undefined`). `set_attributes` (client `dom/elements/attributes.js`) sets `__value` to `null` when `value` is removed, and the `MutationObserver` of `init_select` matches the options with it. Found by the Lean model of package 02-markup-14.
- Upstream: no issue found. The same code is in a checkout of main at 5.61.1.

#### An option whose value is undefined is selected on the server {#sec-annex-f-option-undefined-server}

Violates [[ref:html.select.server]]. An `option` with a `value` attribute whose value is `undefined` gets the `selected` attribute on the server when its `select` has no value, or when there is no `select`. A client mount selects the first option; hydration keeps the selection of the server.

Minimal reproduction (test `02-markup/select-server-option-value-undefined`):

```svelte
<script>
	let u = $state();
</script>

<select><option>x</option><option value={u}>y</option></select>
```

- Expected failures: `02-markup/select-server-option-value-undefined [server]`, `02-markup/select-server-option-value-undefined [hydrate]`, `90-formal-pkg-02-markup-14/defect-server-option-undefined [server]`.
- Evidence: `option` in `internal/server/renderer.js` compares the value of the option with `this.local.select_value`, which is also `undefined` when the `select` has no value. The server output and the client mount differ. Found by the Lean model of package 11-bindings-04.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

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

Violates [[ref:html.textarea.server-default-value]], [[ref:bind.server.textarea]]. Server rendering omits `defaultValue` of a `textarea` and renders an empty element, so the content appears only after hydration, also when the element has a `bind:value` whose value is nullish.

Minimal reproduction (test `02-markup/textarea-server-default-value`):

```svelte
<textarea defaultValue="t"></textarea>
```

- Expected failures: `02-markup/textarea-server-default-value [server]`, `11-bindings/textarea-default-value-server [server]`, `90-formal-pkg-11-bindings-04/defect-textarea-default-value [server]`, `90-formal-pkg-02-markup-14/defect-server-textarea-default [server]`.
- Evidence: Server rendering of `defaultValue` for inputs is supported, and the omission for `textarea` is reported as a bug.
- Upstream: sveltejs/svelte#18446 (open issue); sveltejs/svelte#18771 and sveltejs/svelte#18911 (open pull requests).

#### Leading line feed of a dynamic textarea value is lost {#sec-annex-f-textarea-newline}

Violates [[ref:html.textarea.server]], [[ref:bind.server.textarea]]. The line feed that protects a leading line feed from the HTML parser is added only if the first chunk of the value is static text, so the server-rendered value of `value={'\n' + x}`, and that of `bind:value`, loses its first line feed.

Minimal reproduction (test `02-markup/textarea-server-newline-dynamic`):

```svelte
<textarea value={"\nx"}></textarea>
```

- Expected failures: `02-markup/textarea-server-newline-dynamic [server]`, `11-bindings/textarea-server-newline [server]`, `90-formal-pkg-11-bindings-04/defect-textarea-newline [server]`, `90-formal-pkg-02-markup-14/defect-server-textarea-newline [server]`.
- Evidence: The protection was added by sveltejs/svelte#7280 (a requirement of the HTML parser). Static and dynamic values otherwise agree.
- Upstream: sveltejs/svelte#19594 (open) covers it, also for `bind:value`; sveltejs/svelte#19796 (open, replaces sveltejs/svelte#19073) covers spread attributes and `svelte:element`.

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

#### Content of an element such as `bR` is lost {#sec-annex-f-void-case}

Violates [[ref:markup.void.case-sensitive]], [[ref:markup.element.create]]. The parser compares void element names as they are written, so `<bR>a</bR>` has content and needs its end tag. The transforms lowercase the tag name of an element in the HTML namespace first and then test whether it is a void element name, so the client creates the element without its content.

Minimal reproduction (test `02-markup/void-case-content`):

```svelte
<div><bR>a</bR>b</div>
```

- Expected failures: `02-markup/void-case-content`.
- Evidence: With `fragments: 'tree'` the `br` element contains the text. The template code (`3-transform/client/transform-template/template.js`) calls `is_void` with the lowercased name; the lowercasing was made unconditional by sveltejs/svelte#17664, commit bcd170ceb. The server writes the content after the element (`<br/>a`), because HTML gives a `br` element no content.
- Upstream: no issue found. The result is the same at commit b7d22d3f1 (after svelte 5.61.1).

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

#### A nullish `value` hides `defaultValue` on the server {#sec-annex-f-default-value-nullish}

Violates [[ref:attr.server.default-value]]. When an input has a `value` attribute whose value is null or undefined, server rendering omits `defaultValue`, although it renders no `value` either. The client shows the default. The same holds for `checked` and `defaultChecked`.

Minimal reproduction (test `02-markup/attr-server-default-value-nullish-value`):

```svelte
<script>
	let { value = undefined, checked = null } = $props();
</script>

<input {value} defaultValue="fallback" />
<input value={null} defaultValue="fallback" />
<input type="checkbox" {checked} defaultChecked={true} />
<input value="given" defaultValue="fallback" />
```

- Expected failures: `02-markup/attr-server-default-value-nullish-value [server]`.
- Evidence: The server output and the client mount differ. The requirement did not say what a nullish value means and was made explicit.
- Upstream: no issue found; sveltejs/svelte#18446 (open) is related.

#### An empty `value` is not applied over a default value {#sec-annex-f-value-empty-default}

Violates [[ref:attr.runtime.value-property]]. The client skips the assignment of a `value` that is the empty String when the `value` property is already empty. The input then still follows its default value, so an input with `value={''}` and a `defaultValue` shows the default value, after `mount` and after hydration, unless `defaultValue` comes first in the source.

Minimal reproduction (test `02-markup/attr-value-empty-with-default`):

```svelte
<script>
	let v = $state('');
</script>

<input value={v} defaultValue="D" />
<input value={''} defaultValue="D" />
<input defaultValue="D" value={v} />
```

- Expected failures: `02-markup/attr-value-empty-with-default [client]`, `02-markup/attr-value-empty-with-default [hydrate]`.
- Evidence: Server rendering outputs `value=""`. A `value` that is another String wins over the default value, and so does `checked={false}` over `defaultChecked`; the tests of the reference (`runtime-runes/samples/form-default-value`) show the default only for `undefined` and `null`. With `defaultValue` written first the input is empty. `set_value` (`dom/elements/attributes.js`) returns when `element.value === value` (sveltejs/svelte#13574, commit eafddf435, to keep the state of `minlength`), but the assignment also makes the control independent of its default value.
- Upstream: no issue found. The code still compares Strings on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Hydration removes a static `checked` attribute {#sec-annex-f-static-checked-hydrate}

Violates [[ref:attr.runtime.hydration-remove-defaults]], [[ref:attr.runtime.static]]. When an `input` element with a `checked` attribute without a value is hydrated, the attribute is removed as if it had an expression. The element is not checked by default any more, so a form reset unchecks it, while it checks it after a client mount.

Minimal reproduction (test `02-markup/attr-hydration-keep-static-checked`):

```svelte
<script>
	let { a = 'a' } = $props();
</script>

<form><p>{a}</p><input type="checkbox" checked /></form>
```

- Expected failures: `02-markup/attr-hydration-keep-static-checked [hydrate]`.
- Evidence: After `mount` the attribute is present, and a static `value="x"` is kept by hydration. The purpose of the removal is that the element has the defaults of a client mount (comment of `remove_input_defaults`, `dom/elements/attributes.js`). The compiler (`3-transform/client/visitors/RegularElement.js`) emits the call for a `value` or `checked` attribute for which `is_text_attribute` is false; that is also the case for an attribute without a value. In entirely static content the compiler emits no code for the element, and the attribute stays.
- Upstream: no issue found; sveltejs/svelte#16843 (open) asks whether a static `value` is to be a default value at all. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A static `defaultvalue` of a `select` in lower case is lost or throws {#sec-annex-f-select-default-lowercase}

Violates [[ref:html.select.default-value]], [[ref:attr.runtime.static-name-exact]]. A `select` whose only dynamic part is a static `defaultvalue` attribute, in another spelling than `defaultValue`, is treated as static content. Next to dynamic content, the client applies the default to the parent element and throws `TypeError: select.options is not iterable`, on `mount` and on hydration. In content that is entirely static, the client selects no option, while the server marks the option.

Minimal reproduction (test `02-markup/select-default-value-lowercase`):

```svelte
<script>
	let { a = 'a' } = $props();
</script>

<div><p>{a}</p><select defaultvalue="2"><option>1</option><option>2</option></select></div>
```

- Expected failures: `02-markup/select-default-value-lowercase [client]`, `02-markup/select-default-value-lowercase [hydrate]`, `02-markup/select-default-value-lowercase-static [client]`.
- Evidence: The same component with `defaultValue` works, and so does `defaultvalue` on a `select` with other dynamic parts. `RegularElement.js` (`3-transform/client/visitors`) looks for the attribute under its normalized name, while `is_static_element` (`visitors/shared/fragment.js`) compares the name as written with `defaultValue`, so no variable is created for the element, and the generated call refers to the parent. Support for `defaultValue` on `select` was added by sveltejs/svelte#18591 (commit c575b07bc).
- Upstream: no issue found. The code of `is_static_element` is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### An unchanged attribute is assigned again when another attribute changes {#sec-annex-f-attr-property-reapplied}

Violates [[ref:attr.runtime.update]]. Attributes that the client applies as properties are written in one effect per element without comparing the value, so a change of one attribute assigns the others again. A `details` element that the user opened closes when its `title` changes.

Minimal reproduction (test `02-markup/attr-unchanged-open-not-reapplied`):

```svelte
<script>
	let open = $state(false);
	let count = $state(0);
</script>

<details {open} title={count}><summary>s</summary></details>
<button onclick={() => (count += 1)}>count</button>
<button onclick={() => (open = !open)}>toggle</button>
```

The attributes of a custom element have an effect each, which does not compare the value either: `<x-a foo={a % 2}></x-a>` calls the setter `foo` of a defined element again with 1 when `a` changes from 1 to 3 (test `19-custom-elements/data-same-value-not-reapplied`, [[ref:sec-custom-element-data-client]]).

- Expected failures: `02-markup/attr-unchanged-open-not-reapplied`, `19-custom-elements/data-same-value-not-reapplied`.
- Evidence: Attributes that are set with `setAttribute` are compared with their last value (`3-transform/client/visitors/RegularElement.js`). For custom elements a comment in the same file says that the update is not grouped with others "because set_custom_element_data may not be idempotent".
- Upstream: reported in sveltejs/svelte#19138 (open).

#### The first update after hydration resets what the user entered {#sec-annex-f-hydrated-value-reapplied}

Violates [[ref:attr.runtime.update]]. After hydration, the first change of any attribute of an input applies the unchanged `value` and `checked` attributes again, so the text that the user entered is lost. After a client mount the input is kept.

Minimal reproduction (test `02-markup/attr-unchanged-value-after-hydration`):

```svelte
<script>
	let value = $state('initial');
	let checked = $state(true);
	let count = $state(0);

	function change() {
		value = 'changed';
		checked = false;
	}
</script>

<input {value} title={count} />
<input type="checkbox" {checked} title={count} />
<button onclick={() => (count += 1)}>count</button>
<button onclick={change}>change</button>
```

- Expected failures: `02-markup/attr-unchanged-value-after-hydration [hydrate]`.
- Evidence: `remove_input_defaults` (`dom/elements/attributes.js`) removes the attributes during hydration without recording the value that they stand for.
- Upstream: reported in sveltejs/svelte#19038 (open).

#### The check of `src` and `srcset` in development mode makes hydration fail {#sec-annex-f-hydrate-src-check-throws}

Violates [[ref:attr.runtime.hydration-src]], [[ref:attr.runtime.hydration-src-warning]]. In development mode, when the client value of `src` (`href` of a `link`) differs from the server-rendered one and one of the two is not a valid URL, or when `srcset` differs on an element without a `srcset` property, the check throws. The runtime reports that hydration failed and mounts the component anew, so the server-rendered value is not kept and `hydration_attribute_changed` is not emitted.

Minimal reproduction (tests `02-markup/attr-hydration-src-invalid-url` and `02-markup/attr-hydration-srcset-other-element`), with another value on the server:

```svelte
<img src={'http://['} alt="" />
<p srcset={'b.png'}>t</p>
```

- Expected failures: `02-markup/attr-hydration-src-invalid-url [hydrate]`, `02-markup/attr-hydration-srcset-other-element [hydrate]`.
- Evidence: In production mode both values are kept. `src_url_equal` (`dom/elements/attributes.js`) calls `new URL` without a guard, and `srcset_url_equal` reads `element.srcset`, which is undefined on such an element.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (svelte 5.61.1).

#### White space written as a character reference is treated differently on the client {#sec-annex-f-ws-character-reference}

Violates [[ref:markup.whitespace.trim-edges]], [[ref:markup.whitespace.collapse-between]], [[ref:markup.whitespace.server]]. White space characters that are written as character references are not trimmed or collapsed in the templates of the client, but they are on the server.

Minimal reproduction (test `02-markup/ws-character-reference`):

```svelte
<p><span>&#32;Hello,&#32;</span><b>world</b></p>
<p><b>x</b>&#32;&#x20;<i>y</i></p>
```

- Expected failures: `02-markup/ws-character-reference [client]`.
- Evidence: The client output and the server output of one component differ.
- Upstream: reported in sveltejs/svelte#19089 (open); sveltejs/svelte#19090 (open) corrects it.

#### Static attribute values are escaped twice on the server {#sec-annex-f-server-double-escape}

Violates [[ref:attr.server.serialize]], [[ref:attr.server.spread]], [[ref:class.server]], [[ref:style.server]], [[ref:html.textarea.server]], [[ref:html.select.server-compare]], [[ref:bind.server.group]]. A static attribute value that is passed to a runtime function on the server is escaped at compile time and again by the function: on an element with a spread attribute, with `class:` or `style:` directives, and for the `value` of a textarea, `a&b` is rendered as `a&amp;amp;b`. A static value that is compared (options of a `select`, `bind:group`) is compared in its escaped form, so the option or input is not selected.

Minimal reproduction (test `02-markup/server-static-value-escaped-once`):

```svelte
<script>
	let rest = { id: 'i' };
</script>

<span {...rest} title="a&b"></span>
<textarea value="a&b"></textarea>
```

- Expected failures: `02-markup/server-static-value-escaped-once`, `02-markup/select-server-static-value-reference`, `11-bindings/group-server-static-value-reference`, `14-element-directives/server-static-base-escaped-once`, `90-formal-pkg-02-markup-14/defect-server-option-text [server]`.
- Evidence: `build_attribute_value` (`3-transform/server/visitors/shared/utils.js`) escapes static text for the case in which it is written into the markup directly.
- Upstream: reported in sveltejs/svelte#18938 (open); sveltejs/svelte#18939 (open) corrects it.

#### Default values from spreads are rendered as attributes on the server {#sec-annex-f-server-spread-defaults}

Violates [[ref:attr.server.default-value]], [[ref:html.textarea.server]], [[ref:html.textarea.server-default-value]]. Server rendering does not treat `value` and `defaultValue` of a spread on a textarea as its content, nor `defaultValue` and `defaultChecked` of a `svelte:element` that renders an input as `value` and `checked`, so the browser does not show them.

Minimal reproduction (test `02-markup/textarea-server-spread`):

```svelte
<script>
	let first = { value: 'a' };
	let second = { defaultValue: 'b' };
</script>

<textarea {...first}></textarea>
<textarea {...second}></textarea>
```

- Expected failures: `02-markup/textarea-server-spread`, `16-special-elements/element-server-default-checked`, `90-formal-pkg-02-markup-14/defect-server-textarea-spread [server]`.
- Evidence: The same attributes are handled when they are written on a regular element.
- Upstream: reported in sveltejs/svelte#19072 (open); sveltejs/svelte#19796 (open) corrects it.

#### `defaultValue` and `defaultChecked` are rendered as attributes or lost on the server {#sec-annex-f-server-default-names}

Violates [[ref:attr.server.default-value]]. Server rendering writes attributes named `defaultvalue` and `defaultchecked` for a spread attribute of an element that is not an `input`, and `defaultchecked` for a `select` that has a `value` or a `defaultValue`. For an `input` whose tag name has upper-case letters it writes nothing, so the default is not shown before hydration.

Minimal reproduction (tests `02-markup/attr-server-default-value-other-elements` and `02-markup/attr-server-default-value-input-case`):

```svelte
<p {...{ defaultValue: 'x', defaultChecked: true }}>t</p>
<select defaultValue="a" defaultChecked={true}><option>a</option></select>
<iNPUT defaultValue="q" />
```

The output is `<p defaultvalue="x" defaultchecked="true">`, `<select defaultchecked="true">` and `<input/>`.

- Expected failures: `02-markup/attr-server-default-value-other-elements`, `02-markup/attr-server-default-value-input-case [server]`.
- Evidence: A comment in `shared/element.js` (server `visitors`) says that these properties do not exist as attributes, and the attributes are omitted when they are written on a `p`, or on a `select` without a value. `attributes` (`internal/server/index.js`) knows the two names only for an `input` (sveltejs/svelte#16481). A `select` with a value passes all its attributes to that function, and the test for `input` compares the tag name as written.
- Upstream: sveltejs/svelte#19072 (open) reports the same output for `textarea` and `svelte:element`; the cases here are not mentioned. The compiler gives the same output on main at commit b7d22d3f1 (svelte 5.61.1).

#### A legacy `svelte-ignore` code is mapped to a renamed warning {#sec-annex-f-ignore-legacy-name}

Violates [[ref:markup.ignore.legacy-table]], [[ref:markup.ignore.legacy-list]], [[ref:markup.ignore.legacy-code]]. In legacy mode the Svelte 4 code `module-script-reactive-declaration` is mapped to `reactive_declaration_module_script`, a code that no longer exists, so the warning `reactive_declaration_module_script_dependency` is not suppressed. In runes mode the word is reported with `unknown_code` instead of `legacy_code`.

Minimal reproduction (test `02-markup/ignore-legacy-code-module-script-reactive-declaration`):

```svelte
<script module>
	let a = 1;

	export function update() {
		a += 1;
	}
</script>

<script>
	let b;

	// svelte-ignore module-script-reactive-declaration
	$: b = a;
</script>

<p>{b}</p>
```

- Expected failures: `02-markup/ignore-legacy-code-module-script-reactive-declaration`, and the generated test `90-formal-static-codes/ignore-006`.
- Evidence: sveltejs/svelte#12824 (commit 57a4b5d19) renamed the warning without changing the table in `extract_svelte_ignore.js`. This document had copied the table.
- Upstream: no issue found.

#### Comments hide or fake the parentheses of a sequence in an attribute {#sec-annex-f-attr-sequence-comment}

Violates [[ref:attr.sequence-expression]], [[ref:component.attr.sequence-expression]], [[ref:component.attr.sequence-expression.attach]]. A `(` in a comment before the expression makes an attribute (in runes mode) or an attach tag of a component accept an unparenthesized sequence expression, and a `{` in a comment after the `(` makes them reject a parenthesized one.

Minimal reproduction (test `02-markup/attr-sequence-comment`):

```svelte
<script>
	let a = 1;
	let b = 2;
</script>

<div title={/* ( */ a, b}></div>
```

- Expected failures: `02-markup/attr-sequence-comment`, `02-markup/attr-sequence-comment-parenthesized`, `15-components/sequence-expression-comment`, `15-components/sequence-expression-comment-parenthesized`, `15-components/attach-sequence-comment`, `15-components/attach-sequence-comment-parenthesized`.
- Evidence: The check (sveltejs/svelte#11032, sveltejs/svelte#11149) is about parentheses, not comments. `disallow_unparenthesized_sequences` (`2-analyze/visitors/shared/component.js`) and the same loop in `shared/element.js` scan the source text backwards from the start of the expression for `(` or `{`, without skipping comments. It is the defect of [[ref:sec-annex-f-const-sequence]] in other code.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### Raw text in SVG and MathML is parsed as markup {#sec-annex-f-raw-text-foreign}

Violates [[ref:text.charref.no-other-decoding]], [[ref:markup.raw-text.content]], [[ref:markup.element.server-raw]]. The text of a `style` or `script` element inside SVG or MathML is written as it is into the client template and the server output. The HTML parser does not treat these elements as raw text in foreign content, so it decodes character references in the text and reads `<` as markup.

Minimal reproduction (test `02-markup/raw-text-foreign-not-decoded`):

```svelte
<svg><style>i { --x: "&lt;"; }</style></svg>
```

The text of the element becomes `i { --x: "<"; }`.

- Expected failures: `02-markup/raw-text-foreign-not-decoded`, `90-formal-pkg-02-markup-15/server-raw-foreign [server]`.
- Evidence: The same element in HTML content keeps its text, and so does the client output with `fragments: 'tree'` (read in the compiled output, not run). For `script` in SVG and `style` in MathML only the server output was checked.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### Leading line feed before text with an expression tag is kept {#sec-annex-f-pre-newline-expression}

Violates [[ref:markup.whitespace.pre-newline]], [[ref:markup.whitespace.server]], [[ref:renderer.static.textarea]]. When the first text of a `pre` element starts with a line feed, has more text after it and is followed by an expression tag, the client sets the data of the text node to the whole text, with the line feed. The server output has the line feed after the start tag, where the HTML parser drops it, so the text after hydration differs from the text of the parsed server output. The same happens to the children of a `textarea` element in a custom renderer component; there the line feed is also kept when the expression tag follows it directly.

Minimal reproduction (test `02-markup/ws-pre-newline-expression`):

`main.svelte`:

```svelte
<script>
	let name = $state('n');
</script>

<pre>
a {name}</pre><pre>

b {name}</pre>
<button onclick={() => (name = 'm')}>go</button>
```

- Expected failures: `02-markup/ws-pre-newline-expression [client]`, `02-markup/ws-pre-newline-expression [hydrate]`, `22-custom-renderers/textarea-leading-line-feed [client]`.
- Evidence: The first `pre` contains `"\na n"` on the client and `"a n"` in the parsed server output; the same content without the expression tag has no leading line feed on both. `clean_nodes` (`3-transform/utils.js`) drops the first text node only if it is exactly one line feed, and only for `pre`; for a longer text the line feed is dropped by the HTML parser or, in a custom renderer, by the code that creates the template, but text next to an expression tag is a placeholder in the template and gets its data from `$.set_text`.
- Upstream: no issue searched for. The compiled output of the first test is the same on main at commit b7d22d3f1; the tests were not run there.

#### A function in a spread attribute is applied through a property {#sec-annex-f-spread-function}

Violates [[ref:attr.spread.skipped]]. On an element with a spread attribute, the client converts a function value of `class`, `style` or `value`, and of a name that has a property on the element, such as `title`, `lang` or `hidden`, to a String or a Boolean, so the attribute is present.

Minimal reproduction (test `02-markup/attr-spread-function-property`):

```svelte
<script>
	const f = () => 1;
</script>

<div {...{ title: f, lang: f, hidden: f, class: f, style: f }}></div><input {...{ value: f }} />
```

- Expected failures: `02-markup/attr-spread-function-property [client]`, `02-markup/attr-spread-function-property [hydrate]`.
- Evidence: Server rendering omits every function of a spread attribute (the comment in `attributes` of `internal/server/index.js` says "omit functions"), and the client omits one for a name without a property: `set_attributes` (`dom/elements/attributes.js`) tests `typeof value !== 'function'` only in the last branch, after those for `class`, `style`, `value` and properties.
- Upstream: no issue found. The code for elements that are not in a custom renderer component is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### The empty String of `selected` and `autofocus` counts as false next to a spread attribute {#sec-annex-f-spread-empty-boolean}

Violates [[ref:attr.spread.boolean-string]]. On an element with a spread attribute, the client gives an `option` no `selected` attribute for `selected=""` and an element no `autofocus` attribute for `autofocus=""`, also when the attribute is not a spread property.

Minimal reproduction (test `02-markup/attr-spread-empty-selected-autofocus`):

```svelte
<select><option>a</option><option {...{ selected: '' }}>b</option></select><select><option>a</option><option {...{}} selected="">b</option></select><input {...{ autofocus: '' }} /><input {...{}} autofocus="" />
```

- Expected failures: `02-markup/attr-spread-empty-selected-autofocus [client]`, `02-markup/attr-spread-empty-selected-autofocus [hydrate]`.
- Evidence: Server rendering outputs both attributes, and the client applies the empty String of the other boolean attributes. sveltejs/svelte#18721 states that a boolean attribute written as `""` is to be present on both sides when the attributes go through an object. `set_attributes` passes `Boolean(value)` to `autofocus`, and `set_selected` tests the truthiness.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A spread `value` that is removed leaves an attribute behind {#sec-annex-f-spread-value-removed}

Violates [[ref:attr.spread.removed]], [[ref:attr.runtime.nullish-removed]]. When the `value` property of a spread attribute disappears or becomes null, a `progress`, `meter` or `li` element gets `value="0"` and a `button` or `data` element `value=""`, instead of no attribute. A `progress` element with the spread value null is not indeterminate from the start.

Minimal reproduction (test `02-markup/attr-spread-value-removed`; `02-markup/attr-spread-progress-value-null` has the value null from the start):

```svelte
<script>
	let on = $state(true);
</script>

<button onclick={() => (on = false)}>remove</button><progress {...on ? { value: 3, max: 5 } : { max: 5 }}></progress><meter {...on ? { value: 3, max: 5 } : { max: 5 }}></meter><li {...on ? { value: 3 } : {}}>a</li><data {...on ? { value: 'x' } : {}}>b</data>
```

- Expected failures: `02-markup/attr-spread-value-removed [client]`, `02-markup/attr-spread-value-removed [hydrate]`, `02-markup/attr-spread-progress-value-null [client]`, `02-markup/attr-spread-progress-value-null [hydrate]`.
- Evidence: Server rendering outputs no attribute. The branch of `set_attributes` that keeps the default value of an `input` when `value` is removed (sveltejs/svelte#15239, commit afae27458, which is about form controls only) runs for every element and assigns null to the `value` property, which these elements reflect.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A nullish spread `value` clears the input on later updates {#sec-annex-f-spread-input-default}

Violates [[ref:attr.spread.input-clear]], [[ref:attr.spread.update]]. When a spread `value` (`checked`) that was undefined or absent becomes null, the client sets the input to the empty String (unchecked) instead of its default value. When the value is undefined before and after an update that changes another property, and the input has a default value, the client clears the input, including the text that the user has entered.

Minimal reproduction (test `02-markup/attr-spread-input-undefined-unchanged`):

```svelte
<script>
	let title = $state('x');
</script>

<button onclick={() => (title = 'y')}>change</button>
<input {...{ defaultValue: 'd', value: undefined, title }} />
<input {...{ defaultValue: 'd', value: undefined, title }} />
```

After a click, both inputs are empty; the first should show `d` and the second the text that the user has entered.

- Expected failures: `02-markup/attr-spread-input-undefined-unchanged [client]`, `02-markup/attr-spread-input-undefined-unchanged [hydrate]`, `02-markup/attr-spread-input-default-kept [client]`, `02-markup/attr-spread-input-default-kept [hydrate]`.
- Evidence: `set_attributes` uses the default value only if there is no previous object at all (`use_default = prev === undefined`), not if the previous value of the key is undefined. It applies an unchanged undefined value again when the element has the content attribute; sveltejs/svelte#16178 (commit 579d0e663) added this to remove attributes during hydration, but the `value` attribute is also there because of `defaultValue`. An unchanged `value` is not to overwrite the text that the user has entered (sveltejs/svelte#18864), and with the value null, or without a spread attribute, it does not.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Static `xml:` and `xlink:` attributes are in the wrong namespace with `fragments: "tree"` {#sec-annex-f-fragments-tree-namespaces}

Violates [[ref:options.fragments]], [[ref:attr.runtime.xlink]]. With `fragments: "tree"`, the static attributes `xml:lang`, `xml:space` and `xmlns:xlink` of an SVG or MathML element are in no namespace, and `xlink:href` of an HTML element and `xlink:foo` are in the XLink namespace. The HTML parser, and so `fragments: "html"`, server rendering and hydration, puts them in the XML and XMLNS namespaces, and in no namespace, respectively.

Minimal reproduction (test `02-markup/attr-foreign-namespace-fragments-tree`, `fragments: "tree"`):

```svelte
<svg xlink:href="b" xml:lang="en"></svg><p xlink:href="c"></p>
```

- Expected failures: `02-markup/attr-foreign-namespace-fragments-tree`.
- Evidence: The option is meant to change only how the nodes are created (sveltejs/svelte#15538). `set_attribute` (`dom/operations.js`) calls `setAttributeNS` exactly for the names that start with `xlink:`, whatever the element, and `setAttribute` for the others. A `lang` attribute that is not in the XML namespace does not set the language of the element.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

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

- Expected failures: `03-scoping/store-sub-assign-for-of`, `04-state/assign-for-of-head [client]`, `04-state/assign-for-of-head [hydrate]`, `06-props/assign-for-of-head [client]`, `06-props/assign-for-of-head [hydrate]`, `06-props/assign-for-in-head [client]`, `06-props/assign-for-in-head [hydrate]`, `90-formal-pkg-04-state-05/for-heads [client]`.
- Evidence: Plain and destructuring assignments of the same bindings are supported; `for (x of list)` is an ECMAScript assignment. The documentation says that state is updated "like you would update any other variable" and that a child can temporarily override a prop. The gap dates from the initial Svelte 5 compiler (commit fe8a9ce31) and is not a regression: Svelte 4.2.19 does not invalidate for such a head either. No statement that the form is unsupported was found. The causes overlap and are not one: the client transform visits the head as a read, and the analysis does not record it as an update. In experiments, correcting the former alone fixed the store test on the client only (the server needs a change of its own), and the state and prop tests needed both.
- Upstream: sveltejs/svelte#19877 (issue) and sveltejs/svelte#19878 (open pull request), which makes such heads assign.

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

Violates [[ref:scope.top-level-snippet-shadows-module]], [[ref:scope.top-level-snippet]], [[ref:ce.compile.boolean-inference]]. When the module script declares the name of a top-level snippet that is not hoisted, a template expression that reads a binding computed from that name in the instance script is replaced by a constant computed from the module declaration, while the instance script itself sees the snippet.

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

In a custom element, a shadowed module variable with a Boolean literal as initializer (`let x = false`) likewise gives the name `x` of the `props` configuration the type `"Boolean"` (test `19-custom-elements/compile-boolean-inference-snippet-shadow`).

- Expected failures: `03-scoping/top-level-snippet-shadows-module-script-read`, `19-custom-elements/compile-boolean-inference-snippet-shadow [client]`.
- Evidence: The output disagrees with the value of the binding it reads, whichever name resolution is intended. The static evaluation of an `Identifier` (`phases/scope.js`) looks the name up from the instance scope, which does not contain the snippet, and evaluates the initializer of the module binding because it is never updated. Not related to hoisting ([[ref:sec-annex-f-snippet-module-name]]).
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

#### The patterns of each and await blocks are not analyzed {#sec-annex-f-block-pattern-unchecked}

Violates [[ref:scope.arguments]], [[ref:scope.dollar.runes-declarations]], [[ref:state.placement.invalid]], [[ref:state.snapshot.anywhere]], [[ref:state.eager.anywhere]], [[ref:derived.placement.invalid]], [[ref:derived.override.const]], [[ref:effect.placement]], [[ref:effect.arguments]], [[ref:props.early.placement]], [[ref:props.early.illegal-member]], [[ref:props.id.early.constant]], [[ref:props.id.early.placement]], [[ref:bindable.early.location]], [[ref:host.early.placement]], [[ref:inspect.trace.early.placement]], [[ref:legacy.reactive.invalid-placement]]. The default values and computed keys in the context pattern of an each block, and in the pattern of a `{:then}` or `{:catch}` clause, are not analyzed. No early error is reported there: rune calls at invalid places, `arguments`, assignments to constants, and names that start with `$` in functions are accepted. In legacy mode, `reactive_declaration_invalid_placement` is not emitted for a statement labelled `$` there. On the server, `$state.snapshot(...)` and `$state.eager(...)` stay in the output and throw a `ReferenceError`. A `$effect()` without an argument in a function there makes the compiler throw an internal `TypeError` without a code.

Minimal reproduction (test `04-state/placement-each-pattern`):

```svelte
{#each [{}] as { x = $state(0) }}{x}{/each}
```

- Expected failures: `04-state/placement-each-pattern`, `04-state/placement-each-pattern-key`, `04-state/placement-then-pattern`, `04-state/placement-catch-pattern`, `04-state/snapshot-each-pattern [server]`, `04-state/snapshot-each-pattern [hydrate]`, `04-state/eager-each-pattern [server]`, `04-state/eager-each-pattern [hydrate]`, `03-scoping/arguments-each-pattern`, `03-scoping/arguments-then-pattern`, `03-scoping/dollar-prefix-runes-each-pattern-function`, `03-scoping/dollar-prefix-runes-then-pattern-function`, `05-derived-effects/derived-placement-each-pattern`, `05-derived-effects/derived-placement-then-pattern`, `05-derived-effects/derived-override-const-each-pattern`, `05-derived-effects/effect-placement-each-pattern`, `05-derived-effects/effect-arguments-each-pattern`, `06-props/props-illegal-member-each-pattern`, `06-props/props-illegal-member-then-pattern`, `06-props/props-id-assign-each-pattern`, `90-formal-pkg-06-props-01/bindable-template-catch-pattern`, `90-formal-pkg-06-props-01/bindable-template-each-pattern`, `90-formal-pkg-06-props-01/bindable-template-then-pattern`, `90-formal-pkg-06-props-01/host-each-pattern-none`, `90-formal-pkg-06-props-01/props-id-template-catch-pattern`, `90-formal-pkg-06-props-01/props-id-template-each-pattern`, `90-formal-pkg-06-props-01/props-id-template-then-pattern`, `90-formal-pkg-06-props-01/props-template-catch-pattern`, `90-formal-pkg-06-props-01/props-template-each-pattern`, `90-formal-pkg-06-props-01/props-template-each-pattern-key`, `90-formal-pkg-06-props-01/props-template-then-pattern`, `90-formal-pkg-06-props-01/trace-template-each-pattern`, `91-legacy/reactive-invalid-placement-each-pattern`.
- Evidence: The same expressions in the parameters of a snippet are analyzed and rejected. The visitors `EachBlock.js` and `AwaitBlock.js` (`2-analyze/visitors`) visit the expression, the key and the fragments, but not the pattern.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### The discriminant of a `switch` statement is resolved in the scope of its cases {#sec-annex-f-switch-discriminant}

Violates [[ref:scope.resolution]], [[ref:store.sub.scoped]]. A name in the discriminant of a `switch` statement is resolved to a declaration in one of its cases. If the outer binding is state, the client output compares the internal source object instead of its value, so no case matches. A rune name declared in a case also hides the rune in the discriminant when the mode is determined, and a store subscription in the discriminant is rejected with `store_invalid_scoped_subscription` when a case declares the name of the store.

Minimal reproduction (test `03-scoping/switch-discriminant-scope`):

```svelte
<script>
	let x = $state(1);
	let result = $state('none');

	function run() {
		x += 1;
		switch (x) {
			case 2:
				let x = 'inner';
				result = x;
		}
	}
</script>

<button onclick={run}>{x} {result}</button>
```

- Expected failures: `03-scoping/switch-discriminant-scope [client]`, `03-scoping/switch-discriminant-scope [hydrate]`, `03-scoping/store-scoped-switch-discriminant`.
- Evidence: ECMA-262 evaluates the discriminant before it creates the environment of the case block (14.12.4). `scope.js` creates one scope for the whole `SwitchStatement` node. The generated program relies on the ECMAScript rule, so the compiler disagrees with its own output. The code dates from the initial Svelte 5 compiler (commit fe8a9ce31).
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### A parameter with the name of its function expression is rejected {#sec-annex-f-function-expression-parameter}

Violates [[ref:scope.duplicate]]. `const f = function g(g) {}` is rejected with `declaration_duplicate`, although the name of a function expression is declared in a scope that encloses its parameters ([[ref:sec-scope-tree]]).

Minimal reproduction (test `03-scoping/function-expression-name-parameter`):

```svelte
<script>
	const f = function g(g) {
		return g;
	};
</script>

<p>{f('parameter')}</p>
```

- Expected failures: `03-scoping/function-expression-name-parameter`.
- Evidence: The program is valid ECMAScript, and the corresponding function declaration `function g(g) {}` is accepted. `scope.js` declares the name and the parameters in one scope (commit fe8a9ce31); the error is meant for two declarations that conflict.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### A `var` of a reactive statement is visible in the server output {#sec-annex-f-reactive-statement-var}

Violates [[ref:scope.instance-scope]], [[ref:scope.global]]. A `var` declaration inside a reactive statement (legacy mode) belongs to the scope of that statement ([[ref:sec-scope-tree]]), and the analysis and the client output treat it so. In the server output the statement is an ordinary block, so a reference to the name elsewhere, which the compiler has classified as a global reference, reads the variable.

Minimal reproduction (test `03-scoping/reactive-statement-var-scope`):

```svelte
<script>
	let seen;
	$: {
		var inner = 1;
		seen = inner;
	}
</script>

<p>{seen} {typeof inner}</p>
```

The server renders `<p>1 number</p>`; the client renders `<p>1 undefined</p>`.

- Expected failures: `03-scoping/reactive-statement-var-scope [server]`.
- Evidence: The client and the server disagree, and the analysis creates a scope for the statement on purpose (`LabeledStatement` in `scope.js`, "create a scope for the $: block").
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### Server attributes see the declarations in the children of their element {#sec-annex-f-element-attribute-scope}

Violates [[ref:scope.fragment]], [[ref:scope.shadowing]], [[ref:scope.expr.scope]]. When the children of a regular element contain a declaration tag, the server output puts the start tag into the block of the children, after the declaration. An attribute that refers to an outer binding of the same name reads the inner one.

Minimal reproduction (test `03-scoping/attribute-scope-child-declaration-tag`):

```svelte
<script>
	const b = 'outer';
</script>

<div title={b}>{const b = 'inner'}{b}</div>
```

The server renders `<div title="inner">inner</div>`. The client conforms.

- Expected failures: `03-scoping/attribute-scope-child-declaration-tag [server]`.
- Evidence: The client and the server disagree. `3-transform/server/visitors/RegularElement.js` builds the attributes with the outer scope, but places all statements of the element, attributes included, in one block when `has_child_declarations` is true (added with declaration tags by sveltejs/svelte#18282).
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### Default values of patterns read a declaration of the body on the client {#sec-annex-f-pattern-default-scope}

Violates [[ref:scope.await]], [[ref:scope.snippet]]. A default value in the pattern of a `{:then}` clause or in a snippet parameter that refers to an outer binding reads, on the client, a const tag or a snippet block of the same name in the branch or body. For a const tag, the value is then the internal object of the const tag.

Minimal reproduction (test `03-scoping/await-then-default-scope`):

```svelte
<script>
	const a = 'outer';
</script>

{#await {} then { x = a }}{@const a = 'inner'}<p>{x} {a}</p>{/await}
```

- Expected failures: `03-scoping/await-then-default-scope [client]`, `03-scoping/await-then-default-scope [hydrate]`, `03-scoping/snippet-param-default-scope [client]`, `03-scoping/snippet-param-default-scope [hydrate]`, `10-template-tags/snippet-params-default-body-snippet [client]`, `10-template-tags/snippet-params-default-body-snippet [hydrate]`.
- Evidence: The analysis resolves the name to the outer binding (`scope.js` gives the pattern of a `{:then}` clause a scope of its own, sveltejs/svelte#10849, and the parameters of a snippet a scope outside that of its body), and the server renders the outer value. The client output evaluates the default value in a closure inside the function that also declares the const tag.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### `arguments` is accepted in the names of tags {#sec-annex-f-arguments-tag-names}

Violates [[ref:scope.arguments]]. `arguments` as the name of a `use:`, `transition:`, `in:`, `out:` or `animate:` directive, of a shorthand `style:` directive or of a component (`<arguments.x />`) is accepted, and the output refers to the `arguments` object of a generated function.

Minimal reproduction (test `03-scoping/arguments-use-directive`):

```svelte
<div use:arguments></div>
```

- Expected failures: `03-scoping/arguments-use-directive`, `03-scoping/arguments-style-shorthand`, `03-scoping/arguments-component-name`.
- Evidence: The message of the error says that `arguments` "cannot be used within the template" (sveltejs/svelte#12191), and the shorthand `class:arguments` is rejected. The check is in the visitor of `Identifier` nodes (`2-analyze/visitors/Identifier.js`), and the names of these tags are not such nodes.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### An import with the name of a module-script `var` is accepted {#sec-annex-f-import-var-duplicate}

Violates [[ref:scope.duplicate]]. An import declaration of the instance script with the name of a `var` declaration of the module script is accepted. The generated module contains both declarations at its top level and does not parse.

Minimal reproduction (test `03-scoping/duplicate-import-across-scripts-var`):

```svelte
<script module>
	var x = 1;
</script>

<script>
	import x from './x.js';
</script>

<p>{x}</p>
```

- Expected failures: `03-scoping/duplicate-import-across-scripts-var`.
- Evidence: The generated code fails to load, and the same import is rejected when the module script declares the name with `let`, `const` or `function`. `Scope.declare` exempts every pair in which one declaration is a `var`, which is right for two `var` declarations but not for an import (ECMA-262 16.2.1.1).
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### The functions of a `bind:` directive are not analyzed as functions {#sec-annex-f-bind-functions}

Violates [[ref:scope.assign.allowed]], [[ref:scope.assign.const]], [[ref:state.placement.invalid]], [[ref:state.warn.referenced-locally]], [[ref:derived.referenced-locally]]. Only the body of an arrow function that is the getter or the setter of a `bind:` directive is analyzed, in the scope and at the function depth of the element. When the body is an expression, an assignment to a parameter is checked against an outer constant, each item or snippet parameter of the same name, and a valid component is rejected. The default values of the parameters are not analyzed: an assignment to a constant and a misplaced rune are accepted there. A state or derived variable that is declared and read in the function does not cause `state_referenced_locally`.

Minimal reproduction (test `03-scoping/assign-bind-setter-parameter-shadows-const`):

```svelte
<script>
	const a = 1;
	let b = $state(1);
</script>

<input bind:value={() => b, (a) => (a = 1)} />
```

- Expected failures: `03-scoping/assign-bind-setter-parameter-shadows-const`, `03-scoping/assign-bind-setter-parameter-shadows-each-item`, `03-scoping/assign-bind-setter-parameter-shadows-snippet-param`, `03-scoping/assign-const-bind-setter-default`, `04-state/placement-bind-setter-default`, `04-state/warn-referenced-locally-bind-setter`, `05-derived-effects/derived-referenced-locally-bind-getter`.
- Evidence: The same functions in an event attribute, and function expressions in the same `bind:` directive, are analyzed correctly, and so is `(a) => { a = 1; }`. `BindDirective.js` (`2-analyze/visitors`) visits `set.body` instead of the function, "to avoid the expression metadata field being reset to null" (sveltejs/svelte#17120, commit 68d4f9c3b); nothing there speaks of scopes.
- Upstream: no issue found. The result is the same at commit b7d22d3f1 (after svelte 5.61.1).

#### A store subscription at the start of the module script is accepted {#sec-annex-f-store-module-first}

Violates [[ref:store.sub.module-script]]. A store subscription that is the first token of the module script is not rejected. The generated module reads an undeclared global variable of that name.

Minimal reproduction (test `03-scoping/store-module-script-first-token`):

```svelte
<script module>$Store;</script>
```

- Expected failures: `03-scoping/store-module-script-first-token`.
- Evidence: The same reference after any other token is rejected with `store_invalid_subscription`. The check (`2-analyze/index.js`) compares the positions with `node.start > module.ast.start`, and the program begins at its first token.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### A class expression name is not a local binding for store subscriptions {#sec-annex-f-class-expression-store}

Violates [[ref:store.sub.scoped]]. `$C` in the body of a class expression named `C` is compiled to a subscription to a global `C`, instead of being rejected with `store_invalid_scoped_subscription`.

Minimal reproduction (test `03-scoping/store-scoped-class-expression`):

```svelte
<script>
	const c = class C {
		static x = $C;
	};
</script>

<p>{c.x}</p>
```

- Expected failures: `03-scoping/store-scoped-class-expression`.
- Evidence: The same cause as [[ref:sec-annex-f-class-expression]]: the name of a class expression is not declared. The reference is rejected for a function expression named `C` and for a parameter `C`.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### `store_rune_conflict` cannot be ignored {#sec-annex-f-store-conflict-ignore}

Violates [[ref:markup.ignore.script]], [[ref:markup.ignore.script-element]], [[ref:markup.ignore.suppress]]. A `svelte-ignore` comment does not suppress the warning `store_rune_conflict`, wherever the comment is: before the statement, before the `script` element, or before the element that contains the call.

Minimal reproduction (test `03-scoping/store-rune-conflict-ignored-script`):

```svelte
<svelte:options runes />

<script>
	import state from './state.js';

	// svelte-ignore store_rune_conflict
	const x = $state(0);
</script>

<p>{x}</p>
```

- Expected failures: `03-scoping/store-rune-conflict-ignored-script`, `03-scoping/store-rune-conflict-ignored-script-element`, `03-scoping/store-rune-conflict-ignored-template`.
- Evidence: `2-analyze/index.js` emits the warning while it creates the store subscriptions, before the walk that evaluates the `svelte-ignore` comments and records the ignored codes of each node. `warnings.js` lists the code among those that a comment can name, so no `unknown_code` is reported for it. It is not a warning of the parser, for which the order is a rule of this document ([[ref:markup.ignore.parse-warnings]]).
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A `let:` directive does not shadow a store directly in the slot content {#sec-annex-f-store-let}

Violates [[ref:store.sub.scoped]]. In the default slot content of a component with `let:a`, `$a` is rejected with `store_invalid_scoped_subscription` inside an element, but accepted directly in the content. It then subscribes to the outer `a`, although `a` next to it is the slot prop.

Minimal reproduction (test `03-scoping/store-scoped-let-directive`):

```svelte
<script>
	import { writable } from 'svelte/store';
	import Foo from './Foo.svelte';

	const a = writable(0);
</script>

<Foo let:a>{$a}</Foo>
```

- Expected failures: `03-scoping/store-scoped-let-directive`.
- Evidence: The test `03-scoping/store-scoped-let-directive-nested`, with the reference inside a `p` element, passes. `scope.js` keeps the scopes of slot contents in the metadata of the component node and not in the map that the check of `2-analyze/index.js` searches; with a nested element the search finds the scope of the element, whose parent is the scope of the slot content.
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A store that is replaced and assigned again is not subscribed {#sec-annex-f-store-change-back}

Violates [[ref:store.sub.store-change]], [[ref:store.sub.update]], [[ref:store.sub.value]]. When a store name is assigned another store and then its previous store, with no evaluation of the store subscription in between, the store is not subscribed again, and later values are not shown.

Minimal reproduction (test `03-scoping/store-sub-store-change-back`):

```svelte
<script>
	import { writable } from 'svelte/store';

	const a = writable(1);
	const b = writable(2);
	let s = $state.raw(a);

	function swap() {
		s = b;
		s = a;
	}
</script>

<button onclick={swap}>swap</button>
<button onclick={() => a.set(5)}>set</button>
<p>{$s}</p>
```

After a click on `swap` and one on `set`, the text is 1 instead of 5.

- Expected failures: `03-scoping/store-sub-store-change-back [client]`, `03-scoping/store-sub-store-change-back [hydrate]`.
- Evidence: `store_unsub` (`client/reactivity/store.js`, sveltejs/svelte#10727, commit ae4af6841) unsubscribes at the assignment and leaves the store in the entry, "so that store_get above can resubscribe to new store if necessary". `store_get` then finds the store that it expects and does not subscribe. The server, which unsubscribes at the next evaluation only, is correct.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A replaced store can still change the value {#sec-annex-f-store-replaced-late}

Violates [[ref:store.sub.value]]. The subscriber of an earlier subscription still sets the value of the store subscription. A `writable` store calls every subscriber that was registered when `set` was called, also one that has been removed since, so its value replaces that of the new store, on the client and on the server.

Minimal reproduction (test `03-scoping/store-sub-replaced-store-late-value`, in runes mode):

```svelte
<script>
	import { writable } from 'svelte/store';

	const a = writable(1);
	const b = writable(2);
	let s = a;

	// this subscriber is called before that of the store subscription
	a.subscribe((v) => {
		if (v === 7) {
			s = b;
			console.log($s);
		}
	});

	console.log($s);
	a.set(7);
	console.log($s);
</script>
```

The last log is 7, although `s` is `b`, whose value is 2.

- Expected failures: `03-scoping/store-sub-replaced-store-late-value`.
- Evidence: The function that `store_get` passes to the store (`client/reactivity/store.js`, `server/index.js`) writes to the entry without checking that its subscription is the current one.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A new store without a value shows the value of the previous store {#sec-annex-f-store-change-async-first}

Violates [[ref:store.sub.async-first-value]]. When a store is replaced by one that does not call its subscriber during `subscribe`, the store subscription keeps the value of the previous store until the new one passes a value.

Minimal reproduction (test `03-scoping/store-sub-async-first-value-after-change`):

```svelte
<script>
	import { writable } from 'svelte/store';

	const a = writable(1);
	// calls no subscriber
	const b = { subscribe: () => () => {} };
	let s = $state.raw(a);
</script>

<button onclick={() => (s = b)}>change</button>
<p>{String($s)}</p>
```

After the click, the text is `1` instead of `undefined`.

- Expected failures: `03-scoping/store-sub-async-first-value-after-change [client]`, `03-scoping/store-sub-async-first-value-after-change [hydrate]`.
- Evidence: With `b` as the first store the value is `undefined`, and so it is on the server after a change of the store (`store_get` of `server/index.js` replaces the entry). The client resets the value only for a store that is `undefined` or `null`.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A nullish store gives the last value of the old store after the destruction {#sec-annex-f-store-nullish-destroyed}

Violates [[ref:store.sub.nullish]]. When the store name is set to `undefined` or `null` after the component has been destroyed, the store subscription evaluates to the last value of the previous store instead of `undefined`.

Minimal reproduction (test `03-scoping/store-sub-nullish-after-destroy`, `Child.svelte`):

```svelte
<script>
	let { store, expose } = $props();
	let s = store;

	expose({
		read: () => $s,
		clear: () => {
			s = null;
		}
	});
</script>

<p>{$s}</p>
```

After the component has been destroyed, `clear()` and then `read()` return 3.

- Expected failures: `03-scoping/store-sub-nullish-after-destroy`.
- Evidence: `store_get` does not change the entry after the destruction (sveltejs/svelte#14968, commit 41fb51349). It reads a store directly then, because "the source will be out of sync" in the words of its comment, but returns the value of the source when there is no store.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### An assignment to an each item evaluates to `undefined` {#sec-annex-f-each-item-value}

Violates [[ref:store.sub.each-item-mutation]], and step 4 of [[ref:sec-legacyeachitemassign]] ([[ref:legacy.state.each-item-assign]]). On the client, an assignment or update expression whose target is a context binding of an each block, or a member expression rooted at one, evaluates to `undefined` when the collection expression references a store subscription, and, in legacy mode, for a collection that is legacy state.

Minimal reproduction (test `03-scoping/store-sub-each-item-mutation-value`, in runes mode):

```svelte
<script>
	import { writable } from 'svelte/store';
	const items = writable([{ n: 1 }]);
</script>

{#each $items as item}
	<button
		onclick={() => {
			console.log((item.n = 5));
			console.log((item.n += 2));
			console.log(item.n++);
			console.log(++item.n);
		}}>{item.n}</button>
{/each}
```

The button logs `undefined` four times instead of 5, 7, 7 and 9. The write itself is performed.

- Expected failures: `03-scoping/store-sub-each-item-mutation-value [client]`, `03-scoping/store-sub-each-item-mutation-value [hydrate]`, `91-legacy/state-each-item-assign-value [client]`, `91-legacy/state-each-item-assign-value [hydrate]`.
- Evidence: The transforms `assign` and `mutate` in `3-transform/client/visitors/EachBlock.js` generate a sequence expression that starts with the assignment and ends with the call of `$.invalidate_inner_signals` or `$.invalidate_store`, which return nothing, so the value of the assignment is lost. The other assignments to a store subscription return the value (`store_set`, `store_mutate`), and the same assignment in runes mode with a collection that is not a store is not wrapped and has its value. The call for stores was added by sveltejs/svelte#10785 (commit fbbd89a91) to notify the store, with no mention of the value.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A write to an each item throws when the store of the collection was not read {#sec-annex-f-store-each-unevaluated}

Violates [[ref:store.sub.each-item-mutation]]. When the collection expression of an each block references a store subscription that the component instance has not evaluated, a write to a member of an item is performed and then throws a `TypeError`, so the rest of the handler does not run.

Minimal reproduction (test `03-scoping/store-sub-each-item-mutation-unevaluated`):

```svelte
<script>
	import { writable } from 'svelte/store';
	const items = writable([]);
	const list = $state([{ n: 1 }]);
</script>

{#each list ?? $items as item}
	<button
		onclick={() => {
			item.n = 2;
			console.log('after');
		}}>{item.n}</button>
{/each}
```

The button shows 2, but `after` is not logged.

- Expected failures: `03-scoping/store-sub-each-item-mutation-unevaluated [client]`, `03-scoping/store-sub-each-item-mutation-unevaluated [hydrate]`.
- Evidence: `invalidate_store` (`client/reactivity/store.js`) reads `entry.store` of the record of the store name, which `store_get` creates at the first evaluation. The function tests whether the record holds a store, but not whether there is a record. When sveltejs/svelte#10785 (commit fbbd89a91) added the function, it was called only for a collection expression that is an identifier or a member expression, which is always evaluated; the compiler now calls it for every collection expression that references a store subscription.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Invalid assignment targets in parentheses are accepted with TypeScript {#sec-annex-f-ts-parenthesized-target}

Violates [[ref:scope.assign.invalid-target]] and [[ref:scope.expr.strict]]. In a component with `lang="ts"`, an assignment inside parentheses or in the argument list of a call is not checked for a valid target: `(eval = 1)` and `f(eval = 1)` are accepted, in a script and in a template expression, and `([o] += 1)` makes the compiler throw an error without a code ("Unexpected assignment type ArrayExpression") instead of `js_parse_error`.

Minimal reproduction (test `03-scoping/assign-strict-eval-parenthesized-ts`):

```svelte
<script lang="ts">
	(eval = 1);
</script>
```

- Expected failures: `03-scoping/assign-strict-eval-parenthesized-ts`, `03-scoping/assign-strict-eval-argument-ts`, `03-scoping/expr-strict-eval-parenthesized-ts`, `03-scoping/assign-compound-pattern-parenthesized-ts`.
- Evidence: The same assignments are rejected with `js_parse_error` without `lang="ts"` (test `03-scoping/assign-strict-eval-parenthesized`), and with it when they are not in parentheses. `parseMaybeAssignOrigin` of `@sveltejs/acorn-typescript` (1.0.13) calls `checkLValPattern` and `checkLValSimple` only when `maybeInArrowParameters` is false, since the text in parentheses can be the parameters of an arrow function; when no `=>` follows, the check is not made up for. The parser of acorn, which it copies, always makes it.
- Upstream: no issue found; sveltejs/acorn-typescript#149 (open) reports type annotations that are accepted for the same reason. The behavior is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### An export declaration with an empty list is removed with TypeScript {#sec-annex-f-ts-export-empty}

Violates [[ref:ts.erase.imports]]. With `lang="ts"`, `export {} from './dep.js'` in the module script is removed, so the module is not loaded. The declaration contains no TypeScript syntax.

Minimal reproduction (test `03-scoping/ts-export-empty-list`):

```svelte
<script module lang="ts">
	export {} from './dep.js';
</script>

<script lang="ts">
	const loaded: boolean = globalThis.__ts_export_empty_list === true;
</script>

<p>{loaded ? 'loaded' : 'not loaded'}</p>
```

The module `dep.js` sets the global variable. The text is `not loaded` instead of `loaded`.

- Expected failures: `03-scoping/ts-export-empty-list`.
- Evidence: Without `lang="ts"` the declaration is kept, and with it `import {} from './dep.js'` is kept (test `03-scoping/ts-import-empty-list`). TypeScript 6.0.3 keeps both with the option `verbatimModuleSyntax`. In `1-parse/remove_typescript_nodes.js` (sveltejs/svelte#10329, commit bce4f3f01) the visitor of import declarations returns early when the list is empty as written; the visitor of export declarations has no such check and removes the declaration because no specifier remains.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A type assertion in the head of `for-of` and `for-in` is rejected {#sec-annex-f-ts-for-head}

Violates [[ref:ts.erase.expressions]], [[ref:ts.lang]]. With `lang="ts"`, a target in the head of a `for-of` or `for-in` statement that is wrapped in an `as` or `satisfies` expression, a non-null assertion or an angle-bracket type assertion is rejected with `js_parse_error` ("Unexpected type cast in parameter position").

Minimal reproduction (test `03-scoping/ts-for-head-wrapped-target`):

```svelte
<script lang="ts">
	let a: any;
	let out = '';
	for (a! of [1]) out += a;
	for ((a as any) of [2]) out += a;
	for ((a as any) in { a: 1 }) out += a;
	for ((a satisfies any) of [2]) out += a;
</script>

<p>{out}</p>
```

- Expected failures: `03-scoping/ts-for-head-wrapped-target`.
- Evidence: TypeScript 6.0.3 accepts these heads and removes the wrapper. The reference accepts the same targets in assignments (`(a as any) = 1`, `[a!] = xs`), and a wrapped object of a member target in such a head (test `03-scoping/ts-for-head-member-wrapped`). The error comes from `toAssignable` of `@sveltejs/acorn-typescript`, which takes the head for the parameters of an arrow function.
- Upstream: reported in sveltejs/acorn-typescript#148 (open). The behavior is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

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

#### State in a `for` initializer or a `switch` case is not transformed on the client {#sec-annex-f-state-for-init}

Violates [[ref:state.placement.valid]], [[ref:state.decl.read]], [[ref:state.decl.write]], [[ref:derived.placement.valid]]. `for (let i = $state(0); ...)` is accepted, but the client output keeps `i` as the source object, so its reads and writes do not see the value; the server output is correct. The same happens to a state variable that is declared directly in a `case` of a `switch` statement, outside a block in it, and to a derived in either place.

Minimal reproduction (test `04-state/placement-for-init-ok`):

```svelte
<script>
	let out = '';
	for (let i = $state(0); i < 2; i++) out += i;
</script>

<p>{out}</p>
```

The second case (test `04-state/placement-switch-case-ok`), in which `f(1)` returns `NaN` on the client instead of 1:

```js
function f(x) {
	switch (x) {
		case 1:
			let s = $state(0);
			s++;
			return s;
	}
}
```

- Expected failures, in the modes client and hydrate: `04-state/placement-for-init-ok`, `04-state/placement-for-init-dev`, `04-state/placement-switch-case-ok`, `05-derived-effects/derived-placement-for-init`, `05-derived-effects/derived-placement-switch-case`.
- Evidence: The analysis accepts the declaration as a variable declaration; the client transform installs the state read and write transformers only for programs, blocks, static blocks and declaration tags, not for the scope of a `for` or `switch` statement.
- Upstream: no issue found. The compiled output of the `for` statement is the same with svelte 5.63.0.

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
- Upstream: corrected in part by sveltejs/svelte#19817, commit 11bdefa22, after svelte 5.61.1: only `04-state/field-computed-literal-after-kept` still fails.

#### An initializer of a class inside a constructor is taken for an assignment of the constructor {#sec-annex-f-state-field-nested-initializer}

Violates [[ref:state.field.invalid-assignment]]. In a class that is itself inside a constructor, an assignment to `this.n` in a field initializer or a static block that precedes `this.n = $state(...)` of the constructor of the class is rejected with `state_field_invalid_assignment`, although it is not in that constructor.

Minimal reproduction (test `04-state/field-invalid-assignment-own-initializer-nested-ok`):

```js
export class A {
	constructor() {
		class B {
			y = (this.x = 1);

			constructor() {
				this.x = $state(0);
			}
		}

		this.b = new B();
	}
}
```

- Expected failures: `04-state/field-invalid-assignment-own-initializer-nested-ok`, `04-state/field-invalid-assignment-own-static-block-nested-ok`.
- Evidence: The same class at the top level (test `04-state/field-invalid-assignment-own-initializer-ok`) or in a function is accepted. `validate_assignment` (`2-analyze/visitors/shared/utils.js`) looks for the nearest enclosing function of the assignment, here the constructor of the outer class, and compares the positions with the state fields of the inner one.
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### An assignment in a computed key of a nested class is not checked {#sec-annex-f-state-field-nested-key}

Violates [[ref:state.field.invalid-assignment]]. An assignment to `this.n` in a computed key of a class nested in a constructor, before the declaration of the state field `n`, is accepted, although `this` is the instance under construction there.

Minimal reproduction (test `04-state/field-invalid-assignment-nested-key`):

```js
export class A {
	constructor() {
		class B {
			[(this.x = 1)]() {}
		}

		new B();
		this.x = $state(0);
	}
}
```

- Expected failures: `04-state/field-invalid-assignment-nested-key`.
- Evidence: The same assignment in the superclass expression of the nested class is rejected (test `04-state/field-invalid-assignment-nested-superclass`). The visitor of `ClassBody` (`2-analyze/visitors/ClassBody.js`) replaces the state fields of the context before the keys are visited.
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A private state field of another instance is not tracked in a constructor {#sec-annex-f-state-field-constructor-receiver}

Violates [[ref:state.field.private-receiver]], [[ref:state.field.reactive]]. In a constructor, a read of a private `$state` or `$state.raw` field of an instance other than `this` is not a dependency of the reaction that runs the constructor.

Minimal reproduction (test `04-state/field-private-other-instance-constructor`):

```svelte
<script>
	class Counter {
		#count = $state(1);
		#raw = $state.raw(1);
		text;

		constructor(other) {
			if (other) this.text = `${other.#count} ${other.#raw}`;
		}

		up() {
			this.#count++;
			this.#raw++;
		}
	}

	const a = new Counter();

	$effect(() => {
		console.log(new Counter(a).text);
	});
</script>

<button onclick={() => a.up()}>up</button>
```

After a click, the effect does not run again.

- Expected failures: `04-state/field-private-other-instance-constructor`, `90-formal-pkg-04-state-10/defect-constructor-receiver`.
- Evidence: The same read in a method is tracked. `MemberExpression` (`3-transform/client/visitors/MemberExpression.js`) compiles every private state field in a constructor to `object.#name.v`; its comment says "rewrite `this.#foo` as `this.#foo.v` inside a constructor", but it does not look at the object. For `this` the result is that of [[ref:sec-get]], because the reaction owns the sources of the instance that it creates; for another object it is not.
- Upstream: no issue found. The condition is the same on main at commit b7d22d3f1 (after svelte 5.61.1); sveltejs/svelte#19537 (open) changes other receivers of private fields.

#### A function in a private state or derived field is called without `this` {#sec-annex-f-private-field-call-receiver}

Violates [[ref:state.field.private-receiver]], [[ref:derived.class-field]]. A call `this.#fn()`, an optional call `this.#fn?.()` or a tagged template with the tag `this.#fn` does not pass the object as `this` when `#fn` is a private `$state` or `$state.raw` field (on the client) or a private `$derived` field (on the client and on the server).

Minimal reproduction (test `04-state/field-private-call-receiver`):

```svelte
<script>
	class A {
		n = 5;
		#fn = $state(function () {
			return this?.n;
		});

		run() {
			return this.#fn();
		}
	}

	const a = new A();
</script>

<p>{a.run()}</p>
```

The client renders `<p></p>`; the server renders `<p>5</p>`.

- Expected failures: `04-state/field-private-call-receiver [client]`, `04-state/field-private-call-receiver [hydrate]`, `04-state/field-private-call-receiver-constructor [client]`, `04-state/field-private-call-receiver-constructor [hydrate]`, `05-derived-effects/derived-class-field-private-call-receiver`.
- Evidence: In ECMAScript the object of the member expression is the `this` value of the call, and the server output of state fields keeps it. A public field also keeps it, because it is an accessor. `MemberExpression` (`3-transform/client/visitors/MemberExpression.js`) replaces the callee `this.#fn` by `$.get(this.#fn)`, so the call has no object; in a constructor it replaces it by `this.#fn.v`, so `this` is the internal source object. The server transform compiles the call of a private derived field to `this.#fn()()`. Found by the Lean model of package 00-front-21.
- Upstream: no issue found. The compiled output is the same with svelte 5.63.0. sveltejs/svelte#19537 (open) changes the receivers of private fields, not their calls.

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

#### Added keys with an inherited name are not enumerated {#sec-annex-f-inherited-own-key}

Violates [[ref:state.proxy.ownkeys-order]] and [[ref:state.proxy.set-inherited-key]]. A key that was added through a state proxy is missing from `Reflect.ownKeys`, `Object.keys` and everything else that enumerates the keys when the target inherits a property with that name, although `in`, the property descriptor and a read give the property.

Minimal reproduction (test `04-state/proxy-ownkeys-inherited-name`):

```js
export function run() {
	const p = $state({ a: 1 });
	Object.defineProperty(p, 'toString', { value: 1 });
	const q = $state({ a: 1 });
	delete q.valueOf;
	q.valueOf = 2;
	return [Reflect.ownKeys(p), p.toString, Object.keys(q), q.valueOf];
}
```

The key lists are `['a']` instead of `['a', 'toString']` and `['a', 'valueOf']`.

- Expected failures: `04-state/proxy-ownkeys-inherited-name [client]` and the generated test `90-formal-pkg-04-state-08/defect-ownkeys-inherited-name [client]`.
- Evidence: The `ownKeys` trap of `proxy.js` appends the keys of the sources for which `key in target` is false. The test is meant to leave out the keys that the list of the target's own keys already has, but `in` is also true for inherited properties. The other traps treat the property as an own property of the proxy, and an ordinary object enumerates it. It is the same confusion as in [[ref:sec-annex-f-inherited-key]], in another trap; a plain assignment, which that defect loses, does not get here, but a definition, or an assignment after a deletion, does.
- Upstream: no issue found. The code has the same test on main at commit b7d22d3f1 (after svelte 5.61.1).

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

#### A compound assignment of a rune is taken for a field declaration {#sec-annex-f-field-compound-operator}

Violates [[ref:state.field.invalid-operator]], [[ref:state.field.duplicate-member]]. In a constructor, `this.x ||= $state(0)` after a class field `x = 1` is rejected with `duplicate_class_field` instead of `state_invalid_placement`.

Minimal reproduction (test `04-state/field-compound-operator-after-field`):

```js
export class A {
	x = 1;

	constructor() {
		this.x ||= $state(0);
	}
}
```

- Expected failures: `04-state/field-compound-operator-after-field`.
- Evidence: The duplicate check in `2-analyze/visitors/ClassBody.js` does not look at the operator. Without the class field the reference reports `state_invalid_placement`.
- Upstream: no issue found.

#### A private name after a rune name is accepted {#sec-annex-f-rune-private-name}

Violates [[ref:state.rune.invalid-name]]. In a class with a private name `#raw`, `$state.#raw(0)` is accepted in runes mode and in Svelte modules, and is left in the output, where `$state` is not defined.

Minimal reproduction (test `04-state/rune-private-name`):

```svelte
<script>
	class A {
		#raw;
		f() {
			return $state.#raw(0);
		}
	}
</script>

<p>{typeof A}</p>
```

- Expected failures: `04-state/rune-private-name`, `04-state/rune-private-name-module`.
- Evidence: `$state.#foo` is rejected with `rune_invalid_name`. The visitor of identifiers (`2-analyze/visitors/Identifier.js`) appends `parent.property.name`, which has no `#`, so it checks the name `$state.raw`; the transform does not take the call for a rune.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### A call of a parameter with a rune name is rejected in legacy mode {#sec-annex-f-invalid-usage-shadowed}

Violates [[ref:state.rune.shadowed]], [[ref:state.rune.invalid-usage]]. In legacy mode, a variable whose initializer calls a parameter named `$state`, `$derived` or `$props` is rejected with `rune_invalid_usage`, although the name refers to the parameter.

Minimal reproduction (test `04-state/rune-invalid-usage-shadowed`):

```svelte
<script>
	function f($state) {
		let x = $state(0);
		return x;
	}
</script>

<p>{f((n) => n)}</p>
```

- Expected failures: `04-state/rune-invalid-usage-shadowed`, `04-state/rune-invalid-usage-shadowed-module-script`.
- Evidence: The same component compiles with `runes: true`, and in legacy mode if the call is not an initializer. Parameters may have such names in both modes ([[ref:scope.dollar.params-exempt]]). `2-analyze/visitors/VariableDeclarator.js` tests only whether the callee is a store subscription, not whether it is another binding.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### An export before the declaration of a derived or state variable is not checked {#sec-annex-f-export-before-declaration}

Violates [[ref:derived.export]], [[ref:state.export.reassigned-specifier]], [[ref:state.export.module-script]]. In a Svelte module and in the module script, an export specifier or `export default` that precedes the declaration of a derived, or of a state variable that is reassigned, is accepted. An export specifier then generates an invalid module (`export { $.get(d) as $.get(d) }`).

Minimal reproduction (test `05-derived-effects/derived-export-specifier-module-first`):

```js
export { d };
const d = $derived(1);
```

- Expected failures: `05-derived-effects/derived-export-specifier-module-first`, `05-derived-effects/derived-export-default-module-first`, `05-derived-effects/derived-export-specifier-module-script-first`, `04-state/export-reassigned-specifier-first`, `04-state/export-reassigned-default-first`, `04-state/export-module-script-specifier-first`.
- Evidence: With the two statements swapped, `derived_invalid_export` or `state_invalid_export` is reported, and the order of an export and a declaration has no meaning in ECMAScript. `validate_export` reads the kind of the binding, which the visitor of the declaration sets later in the same walk; a comment there says that this "should happen during scope creation".
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### An export specifier before an exported state declaration causes an error {#sec-annex-f-export-specifier-reassigns}

Violates [[ref:state.export.instance-script]], [[ref:state.export.not-reassigned]]. In the instance script, `export { x as y }` before `export const x = $state({})` is rejected with `state_invalid_export`, although `x` is never assigned.

Minimal reproduction (test `04-state/export-instance-specifier-first`):

```svelte
<script>
	export { x as y };
	export const x = $state({});
</script>
```

- Expected failures: `04-state/export-instance-specifier-first`.
- Evidence: The other order of the two statements is accepted. `2-analyze/visitors/ExportSpecifier.js` marks the binding as reassigned, and `ExportNamedDeclaration.js` reads that mark later in the same walk.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### `state_referenced_locally` is missing in functions in parameter defaults and expression bodies {#sec-annex-f-parameter-default-depth}

Violates [[ref:state.warn.referenced-locally]], [[ref:derived.referenced-locally]]. A state variable or derived that is declared and read in a function in the default value of a parameter, or in the body of an arrow function whose body is an expression, does not cause `state_referenced_locally`.

Minimal reproduction (test `04-state/warn-referenced-locally-parameter-default`):

```js
export function f(
	a = () => {
		let w = $state(1);
		return w;
	}
) {
	return a;
}
```

The second case (test `04-state/warn-referenced-locally-arrow-expression-body`):

```js
export const f = (g) => g(() => {
	let w = $state(1);
	return w;
});
```

- Expected failures: `04-state/warn-referenced-locally-parameter-default`, `05-derived-effects/derived-referenced-locally-parameter-default`, `04-state/warn-referenced-locally-arrow-expression-body`, `05-derived-effects/derived-referenced-locally-arrow-expression-body`.
- Evidence: The same function as a default value in a destructuring declaration or in a snippet parameter causes the warning, and so does the function of the second case when the outer arrow function has a block body. The walk increases its function depth for the outer function before it visits the parameters and the body, whereas the scope of the parameters has the depth of the surrounding code, and only a block body gets a scope with a greater depth (`visit_function` in `2-analyze/visitors/shared/function.js`, `child(true)` in `scope.js`), so the two depths differ by one inside the inner function. In sveltejs/svelte#20011 (closed as not planned) a maintainer called the warning for a state variable that is declared and read in one function correct.
- Upstream: no issue found. The compiler gives the same result at commit b7d22d3f1 (after svelte 5.61.1).

#### The declaration of a `var` that is declared again is reported as a read {#sec-annex-f-var-redeclared-warning}

Violates [[ref:state.warn.referenced-locally]]. When a state variable is declared with `var` and declared again with `var`, `state_referenced_locally` is emitted at the name in the first declarator, which is a declaration and not a read.

Minimal reproduction (test `04-state/warn-referenced-locally-var-redeclared`):

```svelte
<script>
	var a = $state(0);
	var a = 1;
	a = 2;
</script>
```

- Expected failures: `04-state/warn-referenced-locally-var-redeclared`.
- Evidence: The check excludes the declaration (`node !== binding.node` in `2-analyze/visitors/Identifier.js`), but `Scope.declare` (`scope.js`) makes a new binding for the second declaration, so the name in the first one no longer is that node. [[ref:sec-annex-f-export-var-twice]] has the same cause.
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (svelte 5.61.1).

#### `assignment_value_stale` is emitted for window handlers and `svelte:self` bindings {#sec-annex-f-stale-warning-elements}

Violates [[ref:state.dev.assignment-value-stale-statement]]. In development mode, `onclick={() => (o.x = {})}` on `<svelte:window>`, `<svelte:document>` or `<svelte:body>`, and a binding of `<svelte:self>` to a property of a state proxy, emit `assignment_value_stale`, although no code uses the value of the assignment.

Minimal reproduction (test `04-state/dev-assignment-value-stale-special-elements-ok`):

```svelte
<svelte:options runes />

<script>
	const o = $state({});
</script>

<svelte:window onclick={() => (o.w = {})} />
<svelte:document onclick={() => (o.d = {})} />
<svelte:body onclick={() => (o.b = {})} />
<button>x</button>
```

- Expected failures: `04-state/dev-assignment-value-stale-special-elements-ok`, `04-state/dev-assignment-value-stale-self-binding-ok`.
- Evidence: `AssignmentExpression.js` (`3-transform/client/visitors`) has the comments "ignore `onclick={() => (...)}`" and "ignore `bind:prop={getter, (v) => (...)}` / `bind:value={x.y}`", but its first list names only `RegularElement` and `SvelteElement`, and the second only `Component` and `SvelteComponent`. False warnings of this kind were corrected before (sveltejs/svelte#14643 by sveltejs/svelte#14651, sveltejs/svelte#15550 by sveltejs/svelte#15644).
- Upstream: no issue found for these elements. The result is the same at commit b7d22d3f1 (after svelte 5.61.1).

#### The value of an assignment to a property that reads `null` throws in development mode {#sec-annex-f-stale-check-null}

Violates [[ref:state.dev.assignment-value-stale]]. In development mode, an assignment whose value is used throws a `TypeError` when the property reads `null` after the assignment and the assigned value is not `null`.

Minimal reproduction (test `04-state/dev-assignment-value-null`):

```svelte
<script>
	const holder = {
		get x() {
			return null;
		},
		set x(v) {}
	};
	console.log(typeof (holder.x = {}));
</script>
```

The value is `'object'` in production mode.

- Expected failures: `04-state/dev-assignment-value-null [client]`.
- Evidence: A crash of a check that is only to warn. `compare` (`internal/client/dev/assign.js`, sveltejs/svelte#14273) tests `typeof b === 'object' && STATE_SYMBOL in b` without excluding `null`.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (svelte 5.61.1).

#### Development mode changes the results of `lastIndexOf` and `includes` {#sec-annex-f-array-search-result}

Violates [[ref:state.dev.equality-array-methods]]. In development mode, after the first component has been mounted, `lastIndexOf` with a `fromIndex` of `undefined` or `null` searches the whole array, in any code of the page; ECMAScript converts both to 0. In addition, the check that follows a search without a result reads elements that the search did not read, and an exception of a getter or a Proxy trap leaves the call.

Minimal reproduction (tests `04-state/dev-equality-last-index-of-undefined` and `04-state/dev-equality-scan-throws`):

```svelte
<script>
	console.log([1, 2].lastIndexOf(2, undefined));

	const a = [1, 2];
	Object.defineProperty(a, 0, {
		get() {
			throw new Error('getter');
		}
	});
	console.log(a.includes(3, 1));
</script>
```

The first call returns 1 instead of -1. The second throws instead of returning `false`.

- Expected failures: `04-state/dev-equality-last-index-of-undefined [client]`, `04-state/dev-equality-scan-throws [client]`.
- Evidence: Production mode gives the results of ECMAScript. The replacement of `lastIndexOf` (`internal/client/dev/equality.js`) passes `from_index ?? this.length - 1`; it was added by sveltejs/svelte#11766 for a call without a second argument (issue sveltejs/svelte#11756, where the replacement had changed the result of every such call), and does not distinguish it from an explicit `undefined`. The check for `===` in the same file catches exceptions.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (svelte 5.61.1). sveltejs/svelte#19960 (open) limits the scan to the elements that the search can reach, which removes the second case for `includes`, but not the first.

#### Class warnings in a reactive statement are emitted twice {#sec-annex-f-reactive-class-twice}

Violates [[ref:state.perf.nested-class]], [[ref:state.perf.inline-class]]. In legacy mode, a class declaration or an instantiated class expression in a reactive statement causes `perf_avoid_nested_class` or `perf_avoid_inline_class` twice, at the same position.

Minimal reproduction (test `04-state/perf-nested-class-reactive-statement`):

```svelte
<script>
	$: {
		class A {}
		console.log(A);
	}
</script>
```

- Expected failures: `04-state/perf-nested-class-reactive-statement`, `04-state/perf-inline-class-reactive-statement`.
- Evidence: The same class elsewhere is reported once. `LabeledStatement.js` (`2-analyze/visitors`) calls `context.next(...)` for the reactive statement and again at the end of the visitor, so the content is visited twice (since sveltejs/svelte#12651, commit 71c373d0a).
- Upstream: no issue found (sveltejs/svelte#19728 is about modules). The result is the same at commit b7d22d3f1 (after svelte 5.61.1), which also reports `legacy_mode_deprecated`.

### Derived state and effects {#sec-annex-f-chapter-05-derived-effects}

#### Override equal to the stale value is discarded {#sec-annex-f-override-stale}

Violates [[ref:derived.override]], [[ref:derived.override.stale]], [[ref:props.reassign.local]]. Assigning to a derived whose dependencies have changed compares with the stale value: if they are equal the assignment is lost.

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

It also reaches every prop that is not bound, bindable or not, against [[ref:props.reassign.local]] and [[ref:bindable.unbound.local]]: with `<Child b={s} />` and `s` equal to 1, if the parent sets `s` to 0 and the child then assigns `b = 1`, with no read or flush in between, `b` reads 0 (test `06-props/props-reassign-stale-equal`).

- Expected failures: `05-derived-effects/derived-override-stale-equal`, `19-custom-elements/prop-set-after-attribute-removed [client]`, `06-props/props-reassign-stale-equal [client]`, `06-props/props-reassign-stale-equal [hydrate]`, and the generated tests `90-formal-reactivity-machine/override-stale-00` to `override-stale-02` ([[ref:sec-annex-d-lean-machine-ext]]).
- Evidence: Overrides were added by sveltejs/svelte#15592; the reference signals tests and a sample of sveltejs/svelte#19030 assert that an assignment to a dirty derived is kept.
- Upstream: sveltejs/svelte#19057 (open issue) and sveltejs/svelte#19059 (open pull request).

#### An override is reset by the dependencies of an old evaluation {#sec-annex-f-override-old-dependencies}

Violates [[ref:derived.override.reset]]. An assignment to a derived whose dependency has changed evaluates the derived only if it is marked dirty and holds no assigned value (step 2 of [[ref:sec-assignderived]] always does). A derived that no reaction depends on, or whose change came through another derived, is only marked as possibly dirty, and one that was assigned before is skipped. The assigned value is then reset by the dependencies of the old evaluation, and a change of a dependency that the derived has now is missed.

Minimal reproduction (test `05-derived-effects/derived-override-changed-dependencies`):

```js
let flag = $state(true);
let a = $state(1);
let b = $state(2);
let d = $derived(flag ? a : b);

export function run() {
	const log = [d];
	flag = false;
	d = 99;
	log.push(d);
	b = 5;
	log.push(d);
	return log;
}
```

- Expected failures: `05-derived-effects/derived-override-changed-dependencies`, `05-derived-effects/derived-override-changed-dependencies-reassigned`, `90-formal-pkg-05-derived-effects-02/defect-override-dependencies`, `90-formal-pkg-05-derived-effects-02/defect-override-reassigned`.
- Evidence: The value is reset if an effect reads the derived, or if it is read between the write of `flag` and the assignment. The comment in `internal_set` (`reactivity/sources.js`) says that a dirty derived is evaluated "to track the dependencies" (sveltejs/svelte#15592, commit 966ccfbe7); the condition tests the flag `DIRTY` but not `MAYBE_DIRTY`, and excludes a derived with the flag `ASSIGNED` "because it tracks them", which are those of the run before the change.
- Upstream: no issue found for this case (sveltejs/svelte#19057 reports [[ref:sec-annex-f-override-stale]]). The result is the same at commit b7d22d3f1 (after svelte 5.61.1).

#### A rest element depends on the properties that the pattern names {#sec-annex-f-destructure-rest-excluded}

Violates [[ref:derived.destructure]]. The variable of a rest element of a derived object pattern gets a new object, and the effects that read it run again, when a property of a state proxy is written that the pattern binds to another variable. The values are correct.

Minimal reproduction (reduced from the test `90-formal-pkg-05-derived-effects-05/defect-rest-excluded`):

```js
let o = $state({ a: 1, b: 2 });
let { a, ...others } = $derived(o);
$effect(() => console.log(others.b));
// o.a = 5 runs the effect again
```

- Expected failures: `90-formal-pkg-05-derived-effects-05/defect-rest-excluded [client]`.
- Evidence: `exclude_from_object` (`internal/shared/utils.js`) enumerates the proxy with `for`-`in`, which calls `[[GetOwnProperty]]` for every key and so reads the source of every property. CopyDataProperties of ECMAScript skips the excluded keys before that call.
- Upstream: no issue found for this case. On main at commit b7d22d3f1 (after svelte 5.61.1) the function has the same loop, with an ownership check after the check of the key (sveltejs/svelte#19207).

#### The default value of a nested object pattern is evaluated once per variable {#sec-annex-f-destructure-nested-default}

Violates [[ref:derived.destructure]], [[ref:state.decl.destructuring]], [[ref:state.decl.destructuring-assignment]], [[ref:each.context-pattern.default-once]]. The default value of a nested object pattern is evaluated once for every variable of the nested pattern, so the variables can come from different objects. This concerns `$derived` and `$state` declarations, destructuring assignments to state variables, and the context patterns of each blocks.

Minimal reproduction (test `04-state/destructure-nested-default-once`):

```svelte
<script>
	const make = () => {
		console.log('default');
		return { a: 1, b: 2 };
	};

	let { p: { a, b } = make() } = $state({});
</script>

<p>{a}{b}</p>
```

`default` is logged twice.

- Expected failures: `04-state/destructure-nested-default-once`, `04-state/destructuring-assignment-nested-default-once [client]`, `04-state/destructuring-assignment-nested-default-once [hydrate]`, `09-control-flow/each-context-nested-default-once [client]`, `09-control-flow/each-context-nested-default-once [hydrate]`, `90-formal-pkg-05-derived-effects-05/defect-nested-default [client]`.
- Evidence: `_extract_paths` (`compiler/utils/ast.js`) puts the fallback expression in the path of every variable. For array patterns it creates an intermediate value, so that the value is iterated once (sveltejs/svelte#16015, commit 81a34aa13). The server keeps the pattern for destructuring assignments and each blocks, and is correct there.
- Upstream: no issue found. The compiled output has the same two calls on main at commit b7d22d3f1 (after svelte 5.61.1).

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

- Expected failures: `05-derived-effects/derived-override-undefined [server]`, `05-derived-effects/derived-override-null [server]`, `90-formal-pkg-05-derived-effects-09/defect-override-nullish`.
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
- Upstream: corrected in part: `derived-expression-callee-lazy` and `derived-expression-callee-tdz` pass since sveltejs/svelte#19697, commit 2a6fd9a11, after svelte 5.61.1; `derived-expression-callee-lazy-class-field` still fails.

#### An assignment to a derived is lost when its evaluation throws {#sec-annex-f-derived-override-throws}

Violates [[ref:derived.override]]. When a dependency of a derived with an owner has changed, an assignment first evaluates the derived, so that its dependencies are known. If this evaluation throws, the exception leaves the assignment and the assigned value is lost; later reads throw the exception.

Minimal reproduction (test `05-derived-effects/derived-override-evaluation-throws`):

```svelte
<script>
	let x = $state(0);
	let y = $state(0);
	let d = $derived.by(() => {
		if (x) throw 'error ' + x;
		return y;
	});

	function read() {
		try {
			return d;
		} catch (e) {
			return 'threw ' + e;
		}
	}

	$effect(() => {
		console.log('effect ' + read());
	});

	function assign() {
		x = 1;
		try {
			d = 5;
		} catch (e) {
			console.log('assignment threw ' + e);
		}
		console.log('read ' + read());
	}
</script>

<button onclick={assign}>assign</button>
<button onclick={() => (x = 0)}>recover</button>
```

A click on `assign` logs `assignment threw error 1`, `read threw error 1` and `effect threw error 1`; the document requires `read 5` and `effect 5`.

- Expected failures: `05-derived-effects/derived-override-evaluation-throws [client]`, `05-derived-effects/derived-override-evaluation-throws [hydrate]`.
- Evidence: `internal_set` (`reactivity/sources.js`) calls `execute_derived` only "to track the dependencies" (sveltejs/svelte#15592, commit 966ccfbe74), without handling an exception. The other cases are inconsistent with it: the assignment holds if the derived has no owner (test `05-derived-effects/derived-override-first-evaluation-throws`), if it already holds the exception (the test `writable-derived-assign-after-error` of the reference), and if a derived that it reads throws. With the exception caught at that call, the test passes and no other test of the areas `05-derived-effects` and `07-reactivity` changes. Found by the Lean package 00-front-36.
- Upstream: no issue found. The test fails in the same way on main at commit fc630386f (svelte 5.63.0).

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

#### Update expressions on deriveds concatenate strings on the server {#sec-annex-f-derived-update-server}

Violates [[ref:derived.override.update]]. During server rendering `a++` on a derived whose value is the string `7` gives `71` instead of 8.

Minimal reproduction (test `05-derived-effects/derived-override-update-string`):

```svelte
<script>
	let base = $state('7');
	let a = $derived(base);
	let b = $derived(base);

	const post = a++;
	const pre = --b;
</script>

<p>{typeof post} {post} {typeof a} {a}</p>
<p>{typeof pre} {pre} {typeof b} {b}</p>
```

- Expected failures: `05-derived-effects/derived-override-update-string [server]`, `90-formal-pkg-05-derived-effects-02/server-update-conversion`.
- Evidence: `update_derived` (`internal/server`) adds the number 1 to the value as it is, and returns the old value as it was: `a++` for `undefined` or `true` completes with that value instead of `NaN` or 1. The client converts the value.
- Upstream: no issue found.

#### Update expressions on private derived fields throw on the server {#sec-annex-f-derived-private-update}

Violates [[ref:derived.class-field.override]], [[ref:derived.server.override]], [[ref:derived.override.update]]. The server output for `this.#double++`, where `#double` is a `$derived` field, is `this.#double()++`, which throws a ReferenceError.

Minimal reproduction (test `05-derived-effects/derived-class-field-private-update`):

```svelte
<script>
	class Counter {
		base = $state(1);
		#double = $derived(this.base * 2);

		increment() {
			return this.#double++;
		}

		get double() {
			return this.#double;
		}
	}

	const counter = new Counter();
	const old = counter.increment();
</script>

<p>{old} {counter.double}</p>
```

- Expected failures: `05-derived-effects/derived-class-field-private-update [server]`, `05-derived-effects/derived-class-field-private-update [hydrate]`.
- Evidence: Assignments to such a field are transformed; the update expression is not. sveltejs/svelte#17767 concerns the neighbouring code.
- Upstream: no issue found.

#### An effect created by a pre effect in a flush runs twice in one round {#sec-annex-f-effect-collected-twice}

Violates [[ref:effect.order.rounds]], [[ref:effect.order.siblings]]. A user effect that a re-run of an `$effect.pre` creates is collected twice. If it invalidates itself in its first run, it runs again at once, before the other user effects of the round, instead of in a later round.

Minimal reproduction (test `05-derived-effects/effect-created-in-pre-self-invalidation`):

```svelte
<script>
	let p = $state(0);
	let n = $state(0);

	$effect.pre(() => {
		p;
		$effect(() => {
			console.log('A' + n);
			if (n < p) n += 1;
		});
	});
	$effect(() => {
		p;
		console.log('B' + n);
	});
</script>

<button onclick={() => (p = 1)}>go</button>
```

- Expected failures: `05-derived-effects/effect-created-in-pre-self-invalidation [client]`, `05-derived-effects/effect-created-in-pre-self-invalidation [hydrate]`.
- Evidence: `create_effect` (`reactivity/effects.js`) pushes the effect to `collected_effects` during the traversal, and the traversal (`#traverse` in `batch.js`) pushes it again when it reaches the effect; the second entry is normally skipped because the effect is clean. Introduced with `collected_effects` (sveltejs/svelte#17808, commit 5bd469953), which is described as an optimization. An effect that existed before the flush runs again in a later round. The algorithm of this document had transcribed it. Found by the Lean model of [[ref:sec-annex-d-lean-pkg-05-derived-effects-06]].
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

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
- Upstream: sveltejs/svelte#19524 (issue sveltejs/svelte#15498), commit 6d9f90daa, in svelte 5.60.1, removes an expression tag that is only an `$inspect` call and rejects the other positions with the new code `inspect_invalid_placement` ([[ref:sec-annex-f-later-changes]]), so the tests still fail.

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

#### Committing a fork calls `$inspect` for a state that keeps its value {#sec-annex-f-inspect-fork-same-value}

Violates [[ref:inspect.unchanged]], [[ref:inspect.fork]]. In development mode, when a fork is committed and a state already has the value that the fork wrote, for example because another fork wrote the same value and was committed first, the callback of `$inspect(...).with` is called with `"update"` and the values of the call before.

Minimal reproduction (test `06-props/inspect-fork-same-value`, with `experimental.async` and `dev`):

```svelte
<script>
	import { fork } from 'svelte';

	let x = $state(0);

	$inspect(x).with((type, value) => console.log(type, value));

	function go() {
		const a = fork(() => (x = 1));
		const b = fork(() => (x = 1));
		a.commit();
		b.commit();
	}
</script>

<button onclick={go}>go</button>
<p>{x}</p>
```

A click logs `update 1` twice instead of once. The same happens with one fork that writes `x = 1`, when an update sets `x = 1` before the commit.

- Expected failures: `06-props/inspect-fork-same-value`, `90-formal-pkg-06-props-12/defect-same-value`.
- Evidence: `commit` of `fork` (`reactivity/batch.js`) marks the reactions of every write of the fork and gives the source the version that the write had in the fork, without comparing the values. A write outside a fork that does not change the value is not marked (`internal_set`), and calls no callback.
- Upstream: no issue found. `commit` also marks every write without comparing the values on main at commit b7d22d3f1 (after svelte 5.61.1) (read, not run).

#### The label expression of `$inspect.trace` is not compiled {#sec-annex-f-trace-label}

Violates [[ref:inspect.trace.label]], [[ref:inspect.trace.transparent]]. In development mode on the client, the label expression of `$inspect.trace` is emitted as written. A state variable in it is the internal signal object instead of its value. An assignment to a state variable in the label overwrites the variable that holds the signal; a later assignment then throws `TypeError: source.equals is not a function`.

Minimal reproduction (test `06-props/trace-label-state`):

```svelte
<script>
	let n = $state(0);

	function f() {
		$inspect.trace((console.log(`label ${typeof n} ${n}`), 'f'));
	}

	function go() {
		n++;
		f();
	}
</script>

<button onclick={go}>go</button>
<p>{n}</p>
```

A click logs `label object [object Object]` instead of `label number 1`.

- Expected failures: `06-props/trace-label-state`.
- Evidence: The label of a traced function is an arbitrary expression, and everything else in the function is compiled. The analysis stores the argument as it was parsed (`2-analyze/visitors/CallExpression.js`), and the visitor of block statements of the client (`3-transform/client/visitors/BlockStatement.js`) inserts it without visiting it (both since sveltejs/svelte#14290, commit 5483495c8).
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### `$inspect.trace` loses the argument of a parameter declared again with `var` {#sec-annex-f-trace-var}

Violates [[ref:inspect.trace.transparent]]. In development mode on the client, a traced function whose body declares a parameter again with `var` reads `undefined` instead of the argument.

Minimal reproduction (test `06-props/trace-var-parameter`):

```svelte
<script>
	function f(a) {
		$inspect.trace('f');
		var a;
		return a;
	}
</script>

<button onclick={() => console.log(`result ${f(5)}`)}>go</button>
```

A click logs `result undefined` instead of `result 5`.

- Expected failures: `06-props/trace-var-parameter`.
- Evidence: In ECMAScript a `var` declaration of the name of a parameter keeps the value of the argument, and so does the function without `$inspect.trace` and in production mode. The visitor of block statements of the client (`3-transform/client/visitors/BlockStatement.js`, sveltejs/svelte#14290, commit 5483495c8) moves the body into an arrow function, where the declaration creates a new variable.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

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

#### A computed member with the key `$$slots` is rejected {#sec-annex-f-props-illegal-computed}

Violates [[ref:props.early.illegal-member]]. `rest[$$slots]` is a computed member access, whose key is the value of `$$slots`, but it is a compile error with code `props_illegal_name`.

Minimal reproduction (test `06-props/props-illegal-member-computed-slots`):

```svelte
<script>
	let { ...rest } = $props();
</script>

{String(() => rest[$$slots])}
```

- Expected failures: `06-props/props-illegal-member-computed-slots`.
- Evidence: `MemberExpression.js` (`2-analyze/visitors`) tests that the property is an `Identifier` and does not test `computed` (since sveltejs/svelte#12207, commit c42bb0427). `rest['$$slots']`, which does name such a prop, is accepted.
- Upstream: no issue found. The result is the same at commit b7d22d3f1 (after svelte 5.61.1).

#### Uses before the props declaration are not checked {#sec-annex-f-props-before-declaration}

Violates [[ref:props.early.illegal-member]], [[ref:props.id.early.constant]], [[ref:scope.assign.props-id]]. A function that precedes the props declaration can read `rest.$$slots`, and one that precedes the declaration of `$props.id()` can assign its binding. The output of the second declares the binding with `const`, so the assignment throws a `TypeError` when it is evaluated (read in the output, not run).

Minimal reproduction (test `06-props/props-id-assign-before-declaration`):

```svelte
<script>
	function f() {
		id = 'x';
	}
	let id = $props.id();
</script>

<button onclick={f}>{id}</button>
```

- Expected failures: `06-props/props-illegal-member-before-declaration`, `06-props/props-id-assign-before-declaration`.
- Evidence: With the declaration first, `props_illegal_name` and `constant_assignment` are reported, and the order of a function and a declaration that it uses has no meaning for these rules. The checks read the kind of the binding, which the visitor of the declaration sets later in the same walk, as in [[ref:sec-annex-f-export-before-declaration]].
- Upstream: no issue found. The result is the same at commit b7d22d3f1 (after svelte 5.61.1).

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

#### Server rendering does not render the parent again after a function binding was set {#sec-annex-f-function-binding-rerender}

Violates [[ref:bindable.server.writeback]], [[ref:ssr.bind.rerender]]. When the value of a child is written back through the setter of a function binding during server rendering, the parent is not rendered again, so its content before the component element shows the old value.

Minimal reproduction (test `06-props/bindable-server-function-binding`):

```svelte
<script>
	import Child from './Child.svelte';

	let v = $state();
</script>

<p>{v}</p><Child bind:x={() => v, (n) => (v = n)} /><p>{v}</p>
```

`Child.svelte`:

```svelte
<script>
	let { x = $bindable() } = $props();

	x = 5;
</script>

<i>{x}</i>
```

The output is `<p></p><i>5</i><p>5</p>` instead of `<p>5</p><i>5</i><p>5</p>`.

- Expected failures: `06-props/bindable-server-function-binding [server]`.
- Evidence: With `bind:x={v}` the output is right, and so is the client with either form. The server transform (`3-transform/server/visitors/shared/component.js`) emits `$$settled = false` only in the setter of a binding that is not a function binding; function bindings were added as a separate branch without it (sveltejs/svelte#14307, commit 5771b455c), and the pull request does not mention the difference.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Update expressions on props do not convert the value {#sec-annex-f-prop-update}

Violates [[ref:props.reassign.update-expression]], [[ref:bindable.unbound.local]]. On the client, `prop++` adds the number 1 to the value as it is, so the string `7` becomes `71`, and a BigInt throws a TypeError. Server rendering evaluates the expression as ECMAScript does.

Minimal reproduction (test `06-props/update-expression-non-number`; `Child.svelte` updates `big` and `text`):

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child big={5n} text="7" />
```

- Expected failures: `06-props/update-expression-non-number [client]`, `06-props/update-expression-non-number [hydrate]`.
- Evidence: `update_prop` and `update_pre_prop` (`internal/client/reactivity/props.js`).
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

Violates [[ref:reactivity.derived.memo]], [[ref:reactivity.get.dynamic]], [[ref:reactivity.inv.no-spurious-reruns]]. A reaction keeps edges to signals it no longer reads (while another batch is pending, or when it is a derived that is evaluated while a flush runs its user effects) and a write to one of them evaluates it again, or runs the blocks that read it again, although the versions of its recorded dependencies match. Found by the executable model (Annex D.2), and without another pending batch by the Lean package 00-front-35.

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

No other pending batch is needed (test `07-reactivity/derived-stale-edge-changed-in-flush`): with `const d = $derived(c ? a * 0 : 0)`, a `{#key show(d)}` block, a user effect that sets `c` to `false` and a later user effect that writes `a`, the block calls `show` again after a write of `a`. If an event handler sets `c`, it does not.

- Expected failures: `07-reactivity/derived-stale-edge-no-rerun [client]`, `07-reactivity/derived-stale-edge-changed-in-flush [client]`, `07-reactivity/derived-stale-edge-changed-in-flush [hydrate]`.
- Evidence: A regression of 5.58.1 (sveltejs/svelte#19030), whose design documents allow extra checks but not extra runs; theorem E'' of [[ref:sec-annex-d-lean-violated]] is violated. After an exception leaves a flush (an effect that throws is enough), a batch stays linked and the edges of every derived are retained for good, without another pending batch ([[ref:sec-annex-d-model-history]]); this consequence was reproduced on 5.58.1, 5.59.2 and main, and not reviewed separately.
- Upstream: sveltejs/svelte#19461 (issue sveltejs/svelte#19460), commit bdae50e5b, in svelte 5.60.0, is a partial correction; both tests still fail (`derived-stale-edge-changed-in-flush` was run on main at commit fc630386f, svelte 5.63.0).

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

The test `07-reactivity/flushsync-nested-pre-effect-self-invalidation` shows another form: a pre effect that increments a source it reads until it is 4 logs 1, 2 and 3 when a user effect calls `flushSync()` in the same flush. It passes on 5.53.0.

- Expected failures: `07-reactivity/flushsync-nested-pre-effect-not-lost [client]`, `07-reactivity/flushsync-nested-pre-effect-self-invalidation [client]`.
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
- Upstream: the test still fails without `experimental.async`. In async mode sveltejs/svelte#19532 (commit b2b4550e2, svelte 5.61.0) and sveltejs/svelte#19649 (commit 2767e7b00, svelte 5.61.1) make `flushSync()` in an effect do nothing, with a warning since sveltejs/svelte#19647 (commit 4fd868f3c), so no effect is re-entered there.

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

The same happens when a block has read `d`, and content that the block creates in the same run reads `d` too and throws: the error boundary destroys the content, no other reaction has recorded `d` yet, and `d` is disconnected although the block depends on it (test `07-reactivity/derived-disconnect-by-failed-content`):

```svelte
<script>
	let v = $state(1);
	const d = $derived(v === 1);

	function fail() {
		throw new Error('x');
	}
</script>

<button onclick={() => v++}>v</button>

{#if d}
	<svelte:boundary>
		{#snippet failed()}<b>failed</b>{/snippet}
		{d ? fail() : v}
	</svelte:boundary>
{/if}
```

After a click, `<b>failed</b>` stays in the document. It is removed if the content does not throw or does not read `d`, or if the conditions are `v === 1` instead of `d`.

- Expected failures: `07-reactivity/derived-disconnect-keeps-read-of-enclosing-run [client]`, `07-reactivity/derived-disconnect-by-failed-content [client]`.
- Evidence: Present in every version tried (5.20.0 to main), also in async mode. The check of the innermost run was added by sveltejs/svelte#13292 ("avoid disconnecting deriveds that are still active") for sveltejs/svelte#13284 ("Reactivity breaks on derived if condition"), a loss of the same kind; the `$effect` documentation describes this shape of conditional code as re-running when either signal changes. Step 2 of [[ref:sec-removereaction]] had the same check. The second case passes in a copy of 5.59.2 whose `remove_reaction` looks at the reads of all runs in progress; it was found by the Lean model of package 00-front-26.
- Upstream: no issue found. The second case also fails with svelte 5.63.0.

#### A change made during an effect's run after the read is not seen {#sec-annex-f-inv-read-version}

Violates [[ref:reactivity.inv.no-lost-updates]], [[ref:reactivity.set.self-invalidation]], [[ref:reactivity.abort.listener-writes]], [[ref:lib.reactivity.mediaquery.reactive]], [[ref:lib.motion.reduced.reactive]], [[ref:lib.reactivity.subscriber.update]]. An effect records, for each dependency, the version the dependency has when the run ends (`update_dependencies` in `runtime.js`), not the version the run read. A change made during the run after the read is then lost in seven cases. When the write reaches the running effect through a derived that its previous run read, the effect is marked `maybe-dirty`; the self-invalidation is skipped because the effect is not clean (`(reaction.f & (DERIVED | MAYBE_DIRTY | DIRTY)) === 0`, sveltejs/svelte#14989), and the check finds the end-of-run versions unchanged. When effects run by a `flushSync()` in the first run of the effect write a signal that the run read before the call, nothing marks the effect, since its edges do not exist yet. When the run reads a derived, writes a source of it, and reads the derived again, the self-invalidation marks the effect `maybe-dirty` through the derived, and the check finds the derived at the version that the second read saw. When an event listener that the runtime manages (such as that of a `MediaQuery`) writes the signal, because the first run of the effect dispatches the event after the read, no effect is active during the write and the edges of the run do not exist yet, so nothing marks the effect. For the same reason nothing marks the effect when a listener of an abort signal writes the signal, because the first run of the effect, after the read, reads a derived whose evaluation aborts the signal of its previous run. The same happens when the first run of the effect, after the read, evaluates a derived that writes the signal in `untrack`, or that calls the *update* function of a `createSubscriber`: the active effect is then the owner of the derived, so the write is not recorded for the self-invalidation of the effect. The same happens when the first run of the effect, after the read, creates an effect root in which a `pre` effect writes the signal, or a source of a derived that the run has read: the root effect is created without an active reaction, and `update_reaction` drops the recorded writes of a run that has no outer one. The first two cases were found by the invariant check, the third by a review of [[ref:reactivity.set.self-invalidation]], the fifth by the Lean model of package 07-reactivity-05, the sixth by that of package 20-stdlib-reactivity-06, the seventh by that of package 07-reactivity-13.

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

After the click the effect logs `s 0` and does not run again, although `s` is 1; if the other branch reads `s` instead of `d`, it runs again. The second case is the test `07-reactivity/effect-write-by-nested-flush-after-read`, in which an effect created with a `pre` effect that increments `s` up to 3 reads `s` as 2, calls `flushSync()`, and is not run again although `s` is 3. The third case is the test `07-reactivity/self-invalidation-read-write-read-through-derived`, the EXAMPLE under [[ref:reactivity.set.self-invalidation]]: the effect logs `0 2` and does not run again, although its first read saw `d` as 0 and `d` is 2. The fourth case is the test `20-stdlib-reactivity/mediaquery-change-in-first-run`: an effect reads `current` of a `MediaQuery` and then makes the list fire `change`; it logs `false` and does not run again, although `current` is true. In a later run of the effect the same event runs it again. The fifth case is the test `07-reactivity/abort-listener-write-first-run`: an effect reads `b` and then a derived whose abort listener sets `b` to 5; it logs `effect 0` and does not run again. The sixth case is the test `07-reactivity/derived-untracked-write-after-read`: with `const d = $derived.by(() => { if (once) { once = false; untrack(() => (s += 1)); } return 0; })`, the effect `$effect(() => { console.log(s); d; })` logs 0 and does not run again, although `s` is 1. The test `20-stdlib-reactivity/subscriber-derived-update-nested` has the same with `createSubscriber`. The seventh case are the tests `07-reactivity/effect-source-changed-in-nested-root` and `07-reactivity/effect-derived-changed-in-nested-root`: `$effect(() => { console.log(s); if (s === 0) $effect.root(() => { $effect.pre(() => { s = 1; }); }); })` logs 0 and does not run again, although `s` is 1. Without the `$effect.root` it does.

- Expected failures: `07-reactivity/effect-write-after-read-through-derived [client]`, `07-reactivity/effect-write-by-nested-flush-after-read [client]`, `07-reactivity/self-invalidation-read-write-read-through-derived [client]`, `20-stdlib-reactivity/mediaquery-change-in-first-run [client]`, `07-reactivity/abort-listener-write-first-run [client]`, `90-formal-pkg-07-reactivity-05/defect-listener-write-first-run [client]`, `07-reactivity/derived-untracked-write-after-read`, `20-stdlib-reactivity/subscriber-derived-update-nested`, `07-reactivity/effect-source-changed-in-nested-root [client]`, `07-reactivity/effect-derived-changed-in-nested-root [client]`.
- Evidence: Present in every version tried (the third, fourth and fifth cases were only tried on 5.59.2 and, for the fifth, on main). The `effect_update_depth_exceeded` documentation says that an effect that "updates some state that it also depends on ... will re-run", and the reference's tests `schedules rerun when writing to signal before reading it from derived` and `schedules rerun when writing to signal after reading it from derived` (sveltejs/svelte#14989) require it when no previous edge exists. The first and third cases violate theorem H' of [[ref:sec-annex-d-lean-violated]]: the Lean model with the end-of-run versions (the variant `atCommit`) reaches, for each of them, a completed flush whose state does not satisfy the conclusion of H' (`Examples.lean`). The comment of the fast path of `update_dependencies` ("a write during the run after it read the value marks it dirty") does not hold for a write through a derived. CommitDependencies ([[ref:sec-commitdependencies]]) recorded the end-of-run version too. Step 7 of [[ref:sec-updatereaction]] missed the seventh case for a derived.
- Upstream: no issue found. The tests of the seventh case also fail on main at commit b7d22d3f1 (after svelte 5.61.1).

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

- Expected failures: `07-reactivity/flushsync-in-first-run-of-pre-effect [client]`, `90-formal-pkg-07-reactivity-13/flush-at-creation [client]`.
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

- Expected failures: `07-reactivity/teardown-of-run-destroyed-by-own-flush [client]`, `90-formal-pkg-07-reactivity-12/defect-destroyed-run-teardown [client]`.
- Evidence: Present in every version tried. The `$effect` documentation: teardowns "run when the effect is destroyed". Step 8 of [[ref:sec-runeffect]] stored the teardown too.
- Upstream: no issue found.

#### A pre effect whose teardown writes its dependency runs twice {#sec-annex-f-inv-teardown-write}

Violates [[ref:reactivity.inv.no-spurious-reruns]]. An effect is marked clean before its teardown runs, so a write of the teardown to a dependency of the effect schedules it again, although the run that follows already sees the write; for a `pre` effect the second run sees nothing new. The same happens when the teardown of a child effect, which the new run of its parent destroys, writes a dependency of the parent. Found by the invariant check.

Minimal reproduction (a module, compiled with `compileModule`; the tests use components):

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

- Expected failures: `07-reactivity/pre-effect-teardown-write-runs-once`, `07-reactivity/pre-effect-child-teardown-write-runs-once`. The tests are isolated: when a legacy-mode component was loaded earlier in the same instance of the runtime, the teardown runs while the runes flag is false ([[ref:sec-annex-f-unsafe-mutation]]), the reference skips marking the running effect, as legacy mode does, and the defect does not show.
- Evidence: 5.45.0 to main run twice; 5.20.0 runs once (its teardown sees the current `t`, before the change of teardown values in sveltejs/svelte#15469, so the program differs there). RunEffect ([[ref:sec-runeffect]]) set the status before the teardown too. The generated programs of [[ref:sec-annex-d-model]] that it explains are attributed to `clean-before-teardown`.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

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

#### A suspended owned effect runs in the flush that suspends it {#sec-annex-f-owned-effect-same-flush}

Violates [[ref:effect.owned-derived.disconnect]]. When a batch both makes the last reaction stop reading a derived and changes a value that an owned effect with a teardown reads, `freeze_derived_effects` (`deriveds.js`) calls the teardown and removes the effect from the [[Reactions]] of its dependencies, but leaves it marked as dirty. The effect is already among the effects of the flush, so it runs although its derived is disconnected. Found by the Lean model (test `90-formal-pkg-05-derived-effects-04/defect-disconnect-same-flush`).

Minimal reproduction (reduced from the test `90-formal-pkg-05-derived-effects-04/defect-disconnect-same-flush`):

```js
const root = $effect.root(() => {
	const d = $derived.by(() => {
		$effect(() => {
			console.log('owned ' + b);
			return () => console.log('teardown');
		});
		return 0;
	});
	$effect(() => {
		if (a) d;
	});
});
// a = $state(true), b = $state(0); after a flush:
a = false;
b = 1;
flushSync(); // expected: teardown; actual: teardown, owned 1
```

- Expected failures: `90-formal-pkg-05-derived-effects-04/defect-disconnect-same-flush [client]`.
- Evidence: When the write to `b` comes in a later flush than the write to `a`, the effect does not run (test `05-derived-effects/effect-owned-derived-disconnect-tracking`). [[ref:sec-suspendownedeffects]] had the same omission.
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Connecting a derived runs owned effects that were not suspended {#sec-annex-f-owned-effect-resume-all}

Violates [[ref:effect.owned-derived.reconnect]]. `unfreeze_derived_effects` (`deriveds.js`) runs every owned effect that has a teardown, since it takes the teardown as the mark of a suspended effect. It also runs those that were never suspended: a `$effect.pre` created by the evaluation that the same read performs, which has just run, and the effects of an evaluation made by an event handler while the derived was disconnected. Their teardown is called and their function runs a second time. Found by the Lean model (test `90-formal-pkg-05-derived-effects-04/defect-reconnect-only-suspended`).

Minimal reproduction (reduced from the test `90-formal-pkg-05-derived-effects-04/defect-reconnect-only-suspended`):

```js
$effect.root(() => {
	const d = $derived.by(() => {
		b;
		$effect.pre(() => {
			console.log('pre');
			return () => console.log('teardown');
		});
		return 0;
	});
	$effect(() => {
		if (a) d;
	});
});
// a = $state(true), b = $state(0); after a flush:
a = false; flushSync(); // teardown
b = 1; a = true; flushSync(); // expected: pre; actual: pre, teardown, pre
```

- Expected failures: `90-formal-pkg-05-derived-effects-04/defect-reconnect-only-suspended [client]`.
- Evidence: The comment in `unfreeze_derived_effects` says that the effect "was previously frozen — indicated by the presence of a teardown function", which is not so for an effect that ran after the last suspension. The suspension was introduced by sveltejs/svelte#17682 (commit 4eee2f7c9).
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Effects of an evaluation nested in the destruction of owned effects run twice {#sec-annex-f-owned-effect-nested-evaluation}

Violates [[ref:effect.owned-derived]]. Before an evaluation, `destroy_derived_effects` (`deriveds.js`) takes the list of the owned effects and destroys each. If this disconnects another derived, the teardown functions of the effects of that derived are called, and may read the first derived, which is evaluated then and creates effects. The outer evaluation goes on without destroying them, so its own effects and those of the inner evaluation both run, until the next evaluation. Found by the Lean model (test `90-formal-pkg-05-derived-effects-04/defect-nested-evaluation`).

Minimal reproduction (reduced from the test `90-formal-pkg-05-derived-effects-04/defect-nested-evaluation`):

```js
$effect.root(() => {
	const d = $derived.by(() => {
		n;
		$effect(() => {
			other;
			console.log('owned');
		});
		return 0;
	});
	const other = $derived.by(() => {
		$effect(() => () => d);
		return 0;
	});
	$effect(() => {
		d;
	});
});
// n = $state(0); after a flush:
n = 1;
flushSync(); // expected: owned; actual: owned, owned
```

- Expected failures: `90-formal-pkg-05-derived-effects-04/defect-nested-evaluation [client]`.
- Evidence: `destroy_derived_effects` sets the list of the derived to `null` first, so the effects of the inner evaluation go to a new list, which `execute_derived` does not look at. They are destroyed only before the next evaluation. Step 5 of [[ref:sec-executederived]] had the same omission.
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### The teardown of a suspended owned effect runs inside the derived that disconnects it {#sec-annex-f-suspended-teardown-tracked}

Violates [[ref:reactivity.get.teardown-untracked]], [[ref:reactivity.derived.disconnect-owned-effects]]. When the run of a derived disconnects another derived, the teardown functions of the effects that the other derived owns are called with the running derived as the active reaction. The state that they read becomes a dependency of the running derived, and a write to state throws `state_unsafe_mutation`.

Minimal reproduction (test `07-reactivity/derived-suspended-teardown-untracked`):

```js
let a = $state(0);
let b = $state(0);

export const setA = (v) => (a = v);
export const setB = (v) => (b = v);

export const start = () =>
	$effect.root(() => {
		const inner = $derived.by(() => {
			$effect(() => () => console.log('teardown ' + b));
			return 0;
		});

		const outer = $derived.by(() => {
			console.log('evaluate');
			if (a < 1) inner;
		});

		$effect(() => {
			outer;
		});
	});
```

After `setA(1)` and a flush, `setB(1)` evaluates `outer` again, although its function does not read `b`. In the test `07-reactivity/derived-suspended-teardown-write` the teardown assigns `b`, and the flush throws.

- Expected failures: `07-reactivity/derived-suspended-teardown-untracked [client]`, `07-reactivity/derived-suspended-teardown-write [client]`, `90-formal-pkg-07-reactivity-05/defect-suspended-teardown-tracked [client]`.
- Evidence: `freeze_derived_effects` (`reactivity/deriveds.js`, sveltejs/svelte#17682, commit 4eee2f7c9) calls `e.teardown?.()` directly. `execute_effect_teardown`, which runs the teardown functions of effects that re-run or are destroyed, sets the active reaction to `null`. Found by the Lean model of package 07-reactivity-05.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A second read of a derived that references itself exhausts the call stack {#sec-annex-f-self-reference-second-read}

Violates [[ref:reactivity.derived.error-value]]. In development mode the first read of a derived that reads itself throws `derived_references_self`, which becomes the value of the derived. A second read outside a reaction throws a `RangeError` instead of the same exception.

Minimal reproduction (test `07-reactivity/derived-references-self-reread`, in which `get` is called twice):

```js
let n = $state(1);
const d = $derived.by(() => n + d);

export const get = () => d;
export const set = (v) => (n = v);
```

- Expected failures: `07-reactivity/derived-references-self-reread [client]`.
- Evidence: The derived is recorded as a dependency of itself. It is not connected, so its status is `maybe-dirty`, and `is_dirty` (`runtime.js`) checks it for itself without end.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### An effect re-entered by its own flush throws if the inner run reads less {#sec-annex-f-reentered-effect-throws}

Violates [[ref:batch.flushsync.nested]], [[ref:reactivity.inv.no-lost-updates]]. When an effect calls `flushSync()` and the flush runs the same effect again with fewer reads than the outer run made before the call, the end of the outer run throws a TypeError (`Cannot read properties of undefined (reading 'wv')`).

Minimal reproduction (test `07-reactivity/flushsync-reentered-effect-fewer-reads`):

```svelte
<script>
	import { flushSync } from 'svelte';

	let step = $state(0);
	let a = $state(0);
	let b = $state(0);

	$effect(() => {
		const current = step;
		if (current !== 2) console.log(current, a + b);
		if (current === 1) {
			step = 2;
			flushSync();
		}
	});
</script>

<button onclick={() => (step = 1)}>1</button>
<button onclick={() => (step = 3)}>3</button>
<button onclick={() => (a = 5)}>a</button>
```

- Expected failures: `07-reactivity/flushsync-reentered-effect-fewer-reads`.
- Evidence: A regression of 5.58.1, which contains sveltejs/svelte#19030; the change was not isolated. It is not the code of [[ref:sec-annex-f-model-lost-deps]].
- Upstream: no issue found.

#### A run cannot request its signal after a nested flush has run the effect again {#sec-annex-f-abort-signal-after-nested-run}

Violates [[ref:reactivity.abort.same-run]]. When a `flushSync()` called by an effect runs the same effect again, `getAbortSignal()` later in the outer run throws `get_abort_signal_after_await`, although the run has awaited nothing, instead of returning the signal of the run.

Minimal reproduction (test `07-reactivity/abort-signal-after-nested-own-run`):

```svelte
<script>
	import { flushSync, getAbortSignal } from 'svelte';

	let t = $state(0);

	$effect(() => {
		if (t === 1) {
			const signal = getAbortSignal();
			t = 2;
			flushSync();
			console.log(getAbortSignal() === signal);
			console.log(signal.aborted);
		}
	});
</script>

<button onclick={() => (t = 1)}>t</button>
```

The click throws; it should log `true` and `false`.

- Expected failures: `07-reactivity/abort-signal-after-nested-own-run [client]`, `90-formal-pkg-07-reactivity-12/defect-signal-after-nested-run [client]`.
- Evidence: `update_reaction` (`runtime.js`) sets `REACTION_IS_UPDATING` with `|=` and clears it with `^=`, so the end of the inner run clears the flag of the outer run, which `getAbortSignal` checks. The message of the exception ("cannot be called after an `await`") does not describe this program. The cause is that of [[ref:sec-annex-f-model-lost-deps]]. Found by the Lean model of package 07-reactivity-12.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### A write to a dependency of the previous run runs the effect again {#sec-annex-f-self-invalidation-dropped}

Violates [[ref:reactivity.set.self-invalidation]], [[ref:reactivity.owned.effect-sync]], [[ref:reactivity.inv.no-spurious-reruns]], [[ref:reactivity.effect.no-dependencies]]. While an effect runs, the dependencies of its previous run are still connected. If the run writes a source that only the previous run read, the effect is marked and runs again, although it does not depend on the source any more. The same happens when a child effect that the run creates makes the write, even if the new run of the parent reads nothing at all. If such a run throws and no error boundary handles the exception, the effect runs again after a later change of the source, although it read nothing: with `let step = $state(0), first = true`, the effect `$effect(() => { console.log('run'); if (first) { first = false; return void step; } $effect.pre(() => { step = 10; }); throw new Error(); })` logs `run` after the first `step++`, which throws, and again after the second one; without the inner effect it does not. A `pre` effect that writes a source which it reads in the same run is also marked through its previous edge, during the traversal, so from its second run on it runs again in the next batch, after the user effects, and not in the same batch as after its first run ([[ref:reactivity.effect.invalidated-during-traversal]]). This consequence was reproduced but not reviewed.

For the same reason, a run other than the first runs again after it has written a source that it created, if it (or a child effect) makes the write after it read the source through a derived that the previous run read too. In the first run of the effect the same code does not cause another run. With `let t = $state(0)`, a plain variable `box` and `const d = $derived(t ? box() : 0)`, the effect `$effect(() => { if (t) { let own = $state(1); box = () => own; console.log('run', d); own = 2; } else console.log('run', d); })` logs `run 0`, and after `t = 1` it logs `run 1` and `run 2` instead of `run 1` only.

Minimal reproduction (test `07-reactivity/self-invalidation-dropped-dependency-no-rerun`):

```svelte
<script>
	let first = $state(true);
	let source = $state(0);
	let other = $state(0);

	$effect(() => {
		if (first) {
			console.log('first', source);
		} else {
			console.log('second', other);
			source = 1;
		}
	});
</script>

<button onclick={() => (first = false)}>second</button>
<button onclick={() => other++}>other</button>
```

The click on `second` logs `second 0` twice.

- Expected failures: `07-reactivity/self-invalidation-dropped-dependency-no-rerun`, `07-reactivity/previous-dependency-written-by-child-no-rerun`, `07-reactivity/previous-dependency-written-by-child-other-dependency`, and the generated tests `90-formal-reactivity/pre-effect-self-increment [client]`, `90-formal-reactivity/pre-effect-self-increment [hydrate]`, `90-formal-pkg-07-reactivity-09/effect-owned-rerun-parent-last-write`, `90-formal-pkg-07-reactivity-09/effect-owned-rerun-child-last-write`, `90-formal-pkg-07-reactivity-13/no-dependencies-nested-write [client]`, `90-formal-pkg-07-reactivity-13/no-dependencies-throw [client]`.
- Evidence: MarkReactions ([[ref:sec-reactivity-writes]]) had the same defect and was corrected: the effect that is running is invalidated only by its own reads. The same mistake remained for the writes of nested runs, which step 7.b of [[ref:sec-updatereaction]] ([[ref:sec-weakenpreviousmarks]]) now corrects; it was found by the Lean model of package 07-reactivity-03. Step 8 of UpdateReaction lacked the same correction for a run that throws; found by the Lean model of package 07-reactivity-13. For sources that the run created, `schedule_possible_effect_self_invalidation` (`runtime.js`) is meant to prevent the second run, but the mark comes from the write itself; found by the Lean model of package 07-reactivity-09.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

#### An effect that writes one of its dependencies and throws misses the next change {#sec-annex-f-own-write-then-throw}

Violates [[ref:reactivity.inv.error-containment]], [[ref:reactivity.error.effect-no-boundary-ends-flush]], [[ref:reactivity.inv.no-lost-updates]]. Without an error boundary, an effect that writes a source which its previous run read, and then throws, does not run when another of its dependencies changes in the next flush.

Minimal reproduction (test `07-reactivity/effect-error-after-own-write-keeps-dependencies`):

```svelte
<script>
	let a = $state(0);
	let b = $state(0);

	$effect(() => {
		console.log('run ' + a);
		b;
		if (a === 1) {
			b += 1;
			throw new Error('boom');
		}
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
```

After the first click `flushSync()` throws `boom`. The second click logs nothing instead of `run 2`; after a third change the effect runs again.

- Expected failures: `07-reactivity/effect-error-after-own-write-keeps-dependencies`.
- Evidence: The write marks the running effect dirty through the edge of its previous run ([[ref:sec-annex-f-self-invalidation-dropped]]). The exception ends the flush and drops the batch in which the effect was scheduled, but the effect stays dirty, and `mark` (`reactivity/batch.js`) does not schedule an effect that is dirty already. An effect that throws without such a write runs again after the next change (`07-reactivity/effect-error-without-boundary-ends-flush`). Found by the Lean model of package 07-reactivity-04.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

#### An effect root created in a branch that plays an outro stops running {#sec-annex-f-root-in-outro}

Violates [[ref:reactivity.effect.root-independent]], [[ref:reactivity.inv.no-lost-updates]]. When an effect root was created in a block branch and a dependency of its effects changes while the branch plays its outro, the effects of the root do not run then, nor after any later change, not even when the branch is gone.

Minimal reproduction (test `07-reactivity/effect-root-in-outro-keeps-running`):

```svelte
<script>
	let show = $state(true);
	let count = $state(0);

	function setup() {
		$effect.root(() => {
			$effect(() => {
				console.log(count);
			});
		});
		return '';
	}
	function fade() {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

{#if show}<p out:fade>{setup()}</p>{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => count++}>count</button>
```

A click on `hide` followed, within 100 ms, by a click on `count` logs nothing, and neither do later clicks on `count`.

- Expected failures: `07-reactivity/effect-root-in-outro-keeps-running`, `90-formal-pkg-07-reactivity-13/root-in-outro [client]`.
- Evidence: A comment in `pause_children` (`reactivity/effects.js`) says that a root effect "will become an independent root when its parent is destroyed, it should therefore not become inert". The runtime marks the path from the scheduled effect upwards by clearing the `CLEAN` flag of the root, but the traversal skips the inert branch above it (`#traverse` in `batch.js`), so the flag is never set again and the root is taken for scheduled from then on. The algorithm of this document lost the update too, and was corrected (step 5.c of [[ref:sec-processbatch]]). [[ref:sec-annex-f-nested-root-same-flush]] is the same loss with another cause; its fix (sveltejs/svelte#19646) does not correct this case. Found by the Lean model of package 07-reactivity-03.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

#### An effect root created while its block plays an outro never runs its effects {#sec-annex-f-root-created-in-outro}

Violates [[ref:reactivity.effect.root-independent]], [[ref:reactivity.inv.no-lost-updates]]. When an effect hides the block that contains it, calls `flushSync()` and then creates an effect root while the block plays its outro, the function of the root runs, but its effects never do, neither during the outro nor after it.

Minimal reproduction (test `07-reactivity/effect-root-created-in-outro`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';

	let show = $state(true);
	let count = $state(0);

	const fade = () => ({ duration: 100, css: (t) => `opacity: ${t}` });
</script>

{#if show}<p out:fade><Child {count} hide={() => (show = false)} /></p>{/if}
<button onclick={() => count++}>count</button>
```

`Child.svelte`:

```svelte
<script>
	import { flushSync } from 'svelte';

	let { count, hide } = $props();
	let hidden = $state(false);

	$effect(() => {
		if (!hidden) return;
		hide();
		flushSync();
		$effect.root(() => {
			$effect(() => {
				console.log(count);
			});
		});
	});
</script>

<button onclick={() => (hidden = true)}>hide</button>
```

A click on `hide` logs nothing instead of `0`, and later clicks on `count` log nothing.

- Expected failures: `07-reactivity/effect-root-created-in-outro [client]`, `90-formal-pkg-07-reactivity-13/root-created-in-outro [client]`.
- Evidence: `create_effect` (`reactivity/effects.js`) copies the `INERT` flag of the parent to every new effect, also to a root, and nothing removes it from a root. A comment in `pause_children` in the same file says that a root effect "should therefore not become inert". Step 2 of [[ref:sec-createeffect]] had transcribed this and was corrected. Found by the Lean model of package 07-reactivity-13.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### An effect of an effect root misses a change when a user effect hides the block of the root {#sec-annex-f-root-in-skipped-branch}

Violates [[ref:reactivity.effect.root-independent]], [[ref:reactivity.inv.no-lost-updates]]. When a user effect hides the block in which an effect root was created, in the flush in which a dependency of an effect of the root changed, and that effect comes after the user effect, it does not run in this flush. It runs after the next change.

Minimal reproduction (test `07-reactivity/effect-root-in-branch-hidden-by-effect`):

`main.svelte`:

```svelte
<script>
	import Hider from './Hider.svelte';

	let show = $state(true);
	let count = $state(0);

	function setup() {
		$effect.root(() => {
			$effect(() => {
				console.log(count);
			});
		});
		return '';
	}
</script>

<Hider {count} hide={() => (show = false)} />
{#if show}{setup()}{/if}
<button onclick={() => count++}>count</button>
```

`Hider.svelte`:

```svelte
<script>
	let { count, hide } = $props();

	$effect(() => {
		if (count === 1) hide();
	});
</script>
```

The first click logs nothing instead of `1`; the second one logs `2`.

- Expected failures: `07-reactivity/effect-root-in-branch-hidden-by-effect [client]`, `90-formal-pkg-07-reactivity-13/root-in-skipped-branch [client]`.
- Evidence: `is_skipped` (`reactivity/batch.js`) looks for a skipped branch among all ancestors of the effect, also above a root effect, although the root is not destroyed with the branch. The definition of "skipped by" in [[ref:sec-reactivity-batches]] had transcribed this and was corrected. Found by the Lean model of package 07-reactivity-13.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### An effect that destroys its effect root ends the traversal of the siblings {#sec-annex-f-root-destroyed-in-traversal}

Violates [[ref:reactivity.inv.no-lost-updates]], [[ref:reactivity.effect.order-update]], [[ref:reactivity.error.effect-destroyed]]. When a `$effect.pre` destroys the effect root that contains it during a flush, the effects that come after the root among the children of its parent are not visited: they miss the change, and run only after a later one. This also happens when the effect throws after it destroyed the root.

Minimal reproduction (test `07-reactivity/pre-effect-destroys-own-root-later-siblings-run`):

```svelte
<script>
	let s = $state(0);

	const stop = $effect.root(() => {
		$effect.pre(() => {
			console.log('inner ' + s);
			if (s === 1) stop();
		});
	});
	$effect.pre(() => {
		console.log('pre ' + s);
	});
	$effect(() => {
		console.log('user ' + s);
	});
</script>

<button onclick={() => s++}>{s}</button>
```

The click logs `inner 1`, but neither `pre 1` nor `user 1`.

- Expected failures: `07-reactivity/pre-effect-destroys-own-root-later-siblings-run`, `07-reactivity/pre-effect-destroys-own-root-and-throws-siblings-run`.
- Evidence: `#traverse` (`reactivity/batch.js`) finds the next effect with `effect.next` and `effect.parent` after the effect has run, and `destroy_effect` (`reactivity/effects.js`) has set `next` of the effect and of its root to null, so the traversal goes on with the sibling of the parent. Without the root that destroys itself, the same effects run. Found by the Lean model of package 07-reactivity-04.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

#### An exception of a teardown makes a boundary lose the exception that it handles {#sec-annex-f-teardown-throw-in-handling}

Violates [[ref:reactivity.error.teardown]], [[ref:svelte-boundary.onerror]]. When an error boundary destroys its content to handle an exception and a teardown of the content throws, the new exception is not passed to this boundary but to the next one, or out of the flush. The first exception is then reported nowhere: `onerror` is not called and the `failed` snippet is not rendered, although the content is gone.

Minimal reproduction (test `07-reactivity/teardown-error-while-boundary-destroys-content`):

```svelte
<script>
	let s = $state(0);
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{(() => {
		$effect(() => () => {
			console.log('teardown');
			throw new Error('teardown failed');
		});
		$effect(() => {
			if (s === 1) throw new Error('effect failed');
		});
		return '';
	})()}
	<p>content</p>
</svelte:boundary>
<button onclick={() => s++}>inc</button>
```

`flushSync()` throws `teardown failed`, and `onerror` is never called.

The second exception can also be lost instead of the first. When a block removes `<p {@attach a} {@attach b}></p>` and the cleanups of both attachments throw, the boundary handles the exception of `a` and destroys its content, which runs the cleanup of `b`; the exception of `b` is then reported nowhere: `onerror` is called once and nothing is thrown.

- Expected failures: `07-reactivity/teardown-error-while-boundary-destroys-content`, `14-element-directives/attach-teardown-errors-boundary [client]`, `14-element-directives/attach-teardown-errors-boundary [hydrate]`.
- Evidence: `invoke_error_boundary` (`error-handling.js`) skips a boundary that is being destroyed, because it "cannot meaningfully handle the error" (sveltejs/svelte#18486, issue sveltejs/svelte#18485, which asks that such exceptions be contained by the enclosing boundary). In 5.59.2 the flag that marks a boundary is on the branch of its content (`boundary.js`), which the boundary destroys when it handles an exception, so the check takes the boundary itself for destroyed. The same exception goes to the boundary when the content is not being destroyed as a whole (`07-reactivity/teardown-error-to-boundary-continues`). Found by the Lean model of package 07-reactivity-04.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

#### The abort signal of a `pre` effect without dependencies is never aborted {#sec-annex-f-abort-signal-pre}

Violates [[ref:reactivity.abort.destroy]]. When an `$effect.pre` calls `getAbortSignal()`, reads no signal, returns no teardown and has at most one child effect, its signal is not aborted when the effect is destroyed.

Minimal reproduction (test `07-reactivity/abort-signal-pre-without-dependencies-root`):

```svelte
<script>
	import { getAbortSignal } from 'svelte';

	const stop = $effect.root(() => {
		$effect.pre(() => {
			getAbortSignal().addEventListener('abort', () => console.log('aborted'));
		});
	});
</script>

<button onclick={stop}>stop</button>
```

- Expected failures: `07-reactivity/abort-signal-pre-without-dependencies`, `07-reactivity/abort-signal-pre-without-dependencies-root`.
- Evidence: The same case was corrected for `$effect` by sveltejs/svelte#16430, commit c2da1ebb8 ("keep effect in the graph if it has an abort controller"). An effect that runs when it is created takes another path: `create_effect` (`reactivity/effects.js`) leaves it out of the tree without testing `e.ac`. With that test added, both tests pass. Found by the Lean model of package 07-reactivity-03.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

#### A derived that is disconnected during its own run is not evaluated again {#sec-annex-f-abort-disconnect-own-run}

Violates [[ref:reactivity.abort.disconnect]]. When the function of a derived calls `getAbortSignal()` and then destroys the last reaction that reads the derived, the signal of the run is aborted, but the next read returns the value of that run instead of evaluating the derived again.

Minimal reproduction (test `07-reactivity/abort-signal-derived-disconnected-by-own-run`):

```js
import { getAbortSignal } from 'svelte';

let a = $state(0);
let read;

export const set = (v) => (a = v);
export const get = () => read();

export const start = () =>
	$effect.root(() => {
		const stop = $effect.root(() => {
			$effect(() => {
				value;
			});
		});

		const value = $derived.by(() => {
			console.log('evaluate ' + a);
			getAbortSignal().onabort = () => console.log('abort');
			if (a > 0) stop();
			return a;
		});

		read = () => value;
	});
```

After `set(1)` and a flush, which log `evaluate 1` and `abort`, `get()` logs nothing.

- Expected failures: `07-reactivity/abort-signal-derived-disconnected-by-own-run [client]`, `90-formal-pkg-07-reactivity-05/defect-disconnect-by-own-run-reread [client]`.
- Evidence: `remove_reaction` (`runtime.js`, sveltejs/svelte#18551, commit 22e0adb75) marks the derived `dirty` "to ensure it reruns right away next time instead of potentially returning a rejected promise as its value". This happens during the run, and `update_derived_status` replaces the status when the value is stored. Found by the Lean model of package 07-reactivity-05.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### `flushSync()` in an effect that hides its own block crashes {#sec-annex-f-flushsync-own-branch}

Violates [[ref:batch.flushsync.nested]], [[ref:reactivity.effect.eager-block]]. When a user effect writes a state that removes the block containing the effect, and then calls `flushSync()`, the block is removed, but after the effect the flush throws `TypeError: Cannot read properties of null (reading 'oncommit')`.

Minimal reproduction (test `07-reactivity/flushsync-in-effect-removes-own-branch`):

```svelte
<script>
	import { flushSync } from 'svelte';

	let show = $state(true);
	let go = $state(false);

	function setup() {
		$effect(() => {
			if (!go) return;
			show = false;
			flushSync();
			console.log(document.querySelector('p') === null);
		});
		return '';
	}
</script>

{#if show}<p>{setup()}</p>{/if}
<button onclick={() => (go = true)}>go</button>
```

- Expected failures: `07-reactivity/flushsync-in-effect-removes-own-branch`.
- Evidence: The write registers the block in `eager_block_effects`, so that it runs right after the effect (sveltejs/svelte#16631, commit 2b85d2a54). A comment in `flush_queued_effects` (`reactivity/batch.js`) expects that a nested `flushSync()` has already done this and has reset the set, but the function returns early when the nested flush has no user effect. The block then runs again while there is no current batch, and `ensure` (`dom/blocks/branches.js`) reads it. With the set reset before the early return, the test passes.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

#### A flush that creates its error boundary again never ends {#sec-annex-f-update-depth-boundary}

Violates [[ref:effect.update-depth]], [[ref:batch.depth-exceeded]], [[ref:reactivity.inv.termination]]. When every round of a flush creates an error boundary again, and the effect scheduled last is in it, each `effect_update_depth_exceeded` is handled by the new boundary and the flush goes on without end.

Minimal reproduction (test `07-reactivity/update-depth-exceeded-boundary-recreated`):

`main.svelte`:

```svelte
<script>
	import Loop from './Loop.svelte';

	let go = $state(false);
	let k = $state(0);
	let runs = 0;

	$effect(() => {
		if (!go) return;
		if (++runs > 50000) {
			if (runs === 50001) console.log('gave up');
			return;
		}
		k += 1;
	});
</script>

<button onclick={() => (go = true)}>go</button>
{#if go}
	{#key k}
		<svelte:boundary onerror={() => {}}>
			<Loop />
			{#snippet failed()}<p>failed</p>{/snippet}
		</svelte:boundary>
	{/key}
{/if}
```

`Loop.svelte`:

```svelte
<script>
	let n = $state(0);
	$effect(() => {
		n += 1;
	});
</script>
```

- Expected failures: `07-reactivity/update-depth-exceeded-boundary-recreated [client]`.
- Evidence: `infinite_loop_guard` (`batch.js`) passes the error to the boundary nearest to the last scheduled effect, with the comment "Best effort: invoke the boundary nearest the most recent effect and hope that it's relevant to the infinite loop"; nothing stops the flush when it is not. The guard exists to end such flushes (sveltejs/svelte#9721). The test stops the loop after 50000 runs. The algorithm of this document had transcribed it. Found by the Lean model of [[ref:sec-annex-d-lean-pkg-05-derived-effects-06]].
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### An effect that waited when the update depth was exceeded does not run again {#sec-annex-f-update-depth-waiting}

Violates [[ref:reactivity.error.effect-no-boundary-ends-flush]]. When `effect_update_depth_exceeded` ends a flush, the effects that are scheduled at that moment, such as the effect that loops, keep the status dirty. A later write that affects only them schedules nothing, so they do not run in the next flush.

Minimal reproduction (test `07-reactivity/update-depth-exceeded-looping-effect-reruns`):

```svelte
<script>
	let on = $state(false);
	let n = $state(0);

	$effect(() => {
		if (on) n = n + 1;
		else console.log('off');
	});
</script>

<button onclick={() => (on = !on)}>on</button>
```

The first click makes the flush throw. After the second click and `flushSync()`, `off` is logged once in total instead of twice. If the template also shows `on`, the second click schedules the effect of the text, the traversal reaches the user effect, and `off` is logged again.

- Expected failures: `07-reactivity/update-depth-exceeded-looping-effect-reruns`.
- Evidence: `#process_step` (`reactivity/batch.js`) calls `infinite_loop_guard()` without a reset of the scheduled effects; a comment there says "TODO try to reset the tree here?". `mark` does not schedule an effect that is dirty already. In a copy of 5.59.2 that marks the scheduled effects maybe-dirty before the call (step 3.b.ii of [[ref:sec-flushbatch]]), the test passes. An exception in the traversal leaves the effects of other roots in the same state ([[ref:sec-annex-f-root-error-siblings]]); the correction of that defect does not cover this one. Found by the Lean model of package 00-front-24.
- Upstream: no issue found. The test also fails with svelte 5.63.0. sveltejs/svelte#20044 (open) is about the counter after a boundary has handled the error, not about these effects.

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

#### Batches share one dependency list of a derived {#sec-annex-f-async-derived-dependencies}

Violates [[ref:async.batch.view]], [[ref:async.batch.wait]]. A derived has one list of dependencies for all batches. If its evaluation in the view of a pending batch does not read a source, a second batch that changes this source does not see that the derived changes in its own view, so it is committed without waiting for the async expression that reads the derived, and the DOM shows the new state next to the old result.

Minimal reproduction (test `08-async/batch-independent-derived-other-dependency`):

```svelte
<script>
	let a = $state(0);
	let b = $state(0);
	const d = $derived(a ? a : b);

	const pending = new Map();

	function load(value) {
		return new Promise((resolve) => pending.set(value, () => resolve(value * 10)));
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}
	export function settle(value) {
		pending.get(value)();
	}
</script>

<p>{a} {b} {await load(d)}</p>
```

After `set_a(1)` and `set_b(2)`, both with pending work, the paragraph shows `0 2 0` instead of `0 0 0`.

- Expected failures: `08-async/batch-independent-derived-other-dependency`.
- Evidence: Found by the Lean model of [[ref:sec-annex-d-async-full]].
- Upstream: no issue found.

#### An updated chain of async deriveds is first shown with a stale result {#sec-annex-f-async-initial-chain}

Violates [[ref:async.derived.rerun]], [[ref:async.derived.value]], [[ref:async.batch.atomic]], [[ref:async.initial.root-waits]]. When state changes before the content of the root is shown, and the content reads a chain of async deriveds whose first one calls `getAbortSignal()`, the last expression is evaluated only with the old value of the async derived it reads, and the content keeps showing that result although no work is pending.

Minimal reproduction (test `08-async/initial-async-derived-chain-updated-before-shown`):

```svelte
<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];

	function load(key, value, signal) {
		return new Promise((resolve) => pending.push({ key: `${key}${value}`, settle: () => resolve(value) }));
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}
	export function settle(key) {
		const settled = pending.filter((p) => key === undefined || p.key === key);
		pending = pending.filter((p) => !settled.includes(p));
		for (const p of settled) p.settle();
		return settled.length;
	}
	export function settle_first() {
		return settle(pending[0]?.key);
	}

	let x = $derived(await load('x', b, getAbortSignal()));
	let y = $derived(await load('y', a + x));
</script>

<p>{a} {b} {await load('z', y)}</p>
```

- Expected failures: `08-async/initial-async-derived-chain-updated-before-shown`.
- Evidence: Reduced from the generated program `gen-07-148` of [[ref:sec-annex-d-async-full]].
- Upstream: no issue found.

#### A settled run is started again and its batch is not committed {#sec-annex-f-async-restart-settled}

Violates [[ref:async.batch.commit]], [[ref:async.batch.overlap]]. When the last pending run of a batch settles while a later batch that overlaps it is pending, the reference starts the settled run again instead of committing the batch, and its state is never shown.

Minimal reproduction (test `08-async/batch-later-update-does-not-restart-settled-run`):

```svelte
<script>
	let a = $state(0);
	let b = $state(0);
	const sum = $derived(a + b);

	let pending = [];
	export const calls = [];

	function load(value) {
		calls.push(value);
		return new Promise((resolve) => pending.push({ value, resolve }));
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}
	export function settle(value) {
		const settled = pending.filter((p) => p.value === value);
		pending = pending.filter((p) => p.value !== value);
		for (const p of settled) p.resolve(value);
	}
</script>

<p>{a} {b} {await load(sum)}</p>
```

The function `load` is called with 3 a second time, and `b = 2` is never shown.

- Expected failures: `08-async/batch-later-update-does-not-restart-settled-run`.
- Evidence: The test passes on 5.58.0. Reduced from the programs of [[ref:sec-annex-d-async-row08-findings]].
- Upstream: no issue found.

#### A batch that creates content is not committed before a later batch that updates the content {#sec-annex-f-async-new-content-merged}

Violates [[ref:async.batch.overlap]], [[ref:async.batch.commit]]. When a batch creates content that contains an async expression, and a later batch changes state that the expression reads, the later batch does not count the new run of the expression as its own work. It is merged into the first batch at once, the run of the first batch becomes obsolete, and the state of the first batch is never shown, although its run settles first.

Minimal reproduction (test `08-async/batch-new-content-commits-before-later`):

```svelte
<script>
	let show = $state(false);
	let n = $state(0);

	let pending = [];
	export const calls = [];

	function load(name, value) {
		const key = `${name}(${value})`;
		calls.push(key);
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	export function open(value) {
		show = true;
		n = value;
	}
	export function set_n(value) {
		n = value;
	}

	export function settle(key, value) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.resolve(value);
	}
</script>

<b>{n}</b>
{#if show}<u>{await load('x', n)}</u>{/if}
```

After `open(2)` and `set_n(3)`, the settlement of `load('x', 2)` changes nothing: `n = 2` is never shown. The content appears only when `load('x', 3)` settles.

- Expected failures: `08-async/batch-new-content-commits-before-later [client]`.
- Evidence: When the content is already shown, the same updates are shown one after the other (test `08-async/batch-resolve-in-order`). `#skips` (`reactivity/batch.js`) treats a branch that is not in the DOM yet as absent from every batch that did not select it itself, also from a later batch whose view includes the batch that selected it, so the later batch finds nothing to wait for. sveltejs/svelte#19574 (svelte 5.61.1) corrected the opposite case, a branch that the included batch removes ([[ref:sec-annex-f-outgoing-branch]]), but not this one. Fails on 5.55.0 and every later version that was tried. Found by the Lean model of package 08-async-07.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Independent batches are combined when their runs settle in one task {#sec-annex-f-async-settled-one-task}

Violates [[ref:async.batch.view]], [[ref:async.batch.independent]]. When runs of two batches that write different state settle in one task, a derived is evaluated with the writes of both, and both are committed together, although neither was ready alone.

Minimal reproduction (test `08-async/batch-independent-settled-in-one-task`):

```svelte
<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];
	export const calls = [];

	function load(key, value) {
		calls.push(key + value);
		return new Promise((resolve) => pending.push({ key: key + value, settle: () => resolve(value) }));
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}
	// settles every pending call with this key, in one task
	export function settle(key) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.settle();
	}

	const sum = $derived(await load('sum', (getAbortSignal(), a + b)));
</script>

<p>{a} {b} {await load('total', 2 * a + b + sum)}</p>
```

- Expected failures: `08-async/batch-independent-settled-in-one-task`.
- Evidence: The test passes on 5.58.0 and fails from 5.58.1 on. Reduced from the programs of [[ref:sec-annex-d-async-row08-findings]].
- Upstream: no issue found.

#### An await block shows the result of an operand for old state {#sec-annex-f-await-block-operand-batches}

Violates [[ref:async.expr.await-block-latest]], [[ref:async.expr.await-block]]. When two open batches have each evaluated the operand of an `{#await}` block that contains a suspending await, and the later one is committed first, the block keeps the promise of the evaluation of that batch after the other batch is committed too. It then shows a result for state that is no longer current, although nothing is pending.

Minimal reproduction (test `08-async/await-block-operand-overlapping-batches`):

```svelte
<script>
	let a = $state(0);
	let b = $state(0);
	let c = $state(0);

	let pending = [];
	export const calls = [];

	function load(name, value) {
		const key = `${name}(${value})`;
		calls.push(key);
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	export function set_a_c(value) {
		a = value;
		c = value;
	}
	export function set_b(value) {
		b = value;
	}

	export function settle(key, value) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.resolve(value);
	}
</script>

<output>{#await await load('x', a ? 9 : b)}pending{:then v}{v}{/await}</output>
<p>{await load('y', c)}</p>
```

After `set_a_c(1)`, a result `x9` for `load('x', 9)`, `set_b(1)`, a result `x1` for `load('x', 1)` and the settlement of `load('y', 1)`, `a` is 1 and no work is pending, but the block shows `x1`, the result for `a = 0`.

- Expected failures: `08-async/await-block-operand-overlapping-batches [client]`.
- Evidence: The batches write different state, so each evaluates the operand in its own view and is committed on its own. The commit of the earlier batch does not make the block use the evaluation of that batch again. A regression of 5.58.1: the test passes on 5.58.0. Found by the Lean model of package 08-async-07.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A batch sees an old value after a fork is committed over a newer commit {#sec-annex-f-fork-commit-previous}

Violates [[ref:async.batch.view]]. When a fork that writes a state is committed after another batch or fork changed the same state, and the fork still has pending work, a later independent batch evaluates its expressions with the value of the state from before both, and shows the result.

Minimal reproduction (test `08-async/fork-commit-after-other-batch-keeps-value`):

```svelte
<script>
	import { fork } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];
	export const calls = [];

	function load(value) {
		calls.push(value);
		return new Promise((resolve) => pending.push({ value, resolve }));
	}

	export function set(values) {
		if ('a' in values) a = values.a;
		if ('b' in values) b = values.b;
	}
	export function start_fork(values) {
		return fork(() => set(values));
	}
	export function settle(value) {
		const settled = pending.filter((p) => p.value === value);
		pending = pending.filter((p) => p.value !== value);
		for (const p of settled) p.resolve(value);
	}
</script>

<p>{a} {b} {await load(a + b)}</p>
```

With `experimental.async`: two forks set `a` to 10 and to 20; the first is committed and shown, the second is committed while `load(20)` is pending. Then `b = 1` calls `load(1)` instead of `load(11)`.

- Expected failures: `08-async/fork-commit-after-other-batch-keeps-value`.
- Evidence: The value was committed and is on the screen, so no batch may read an older one. A fork records the previous value of a source when it writes it, and `commit` of `fork` (`reactivity/batch.js`) does not renew that record; other batches read it while the fork is pending. With the record renewed at the commit, the test passes. Found by the Lean model of package 08-async-03.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

#### A committed fork overwrites a later write that was merged into an earlier batch {#sec-annex-f-fork-commit-merged}

Violates [[ref:async.fork.commit-order]]. When a write that is later than a fork was merged into a batch that is earlier than the fork and still pending, committing the fork replaces the later value by its own.

Minimal reproduction (test `08-async/fork-commit-order-merged-later-write`):

```svelte
<script>
	import { fork } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];
	export const calls = [];

	function load(value) {
		calls.push(value);
		return new Promise((resolve) => pending.push({ value, resolve }));
	}

	export function set(values) {
		if ('a' in values) a = values.a;
		if ('b' in values) b = values.b;
	}
	export function start_fork(values) {
		return fork(() => set(values));
	}
	export function settle(value) {
		const settled = pending.filter((p) => p.value === value);
		pending = pending.filter((p) => p.value !== value);
		for (const p of settled) p.resolve(value);
	}
</script>

<p>{a} {b} {await load(a)}</p>
```

With `experimental.async`: `a = 1, b = 1` (pending on `load(1)`), a fork with `b = 2`, `b = 3`, which is merged into the pending batch, and the commit of the fork. When `load(1)` settles, `b` is 2 instead of 3.

- Expected failures: `08-async/fork-commit-order-merged-later-write`.
- Evidence: `commit` of `fork` (`reactivity/batch.js`) keeps a later write if it finds a later batch with it (`later_writer`), as its comment says: "in order, the fork's write comes before the later batch's, which replaces it". After the merge the later batch does not exist any more, so the fork is taken for the latest writer. When the versions of the two writes are compared instead, the test passes. Found by the Lean model of package 08-async-03.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

#### Committing one of several forks aborts the signals of the wrong evaluations {#sec-annex-f-fork-commit-abort}

Violates [[ref:async.abort.fork-commit]], [[ref:async.abort.effect]]. Two open forks have evaluated the same synchronous derived. When one of them is committed, the signal of the evaluation that it replaces is not aborted, and the signal of the evaluation of the committed fork, whose value is now shown, is.

Minimal reproduction (test `08-async/abort-signal-fork-commit-other-fork`):

```svelte
<script>
	import { fork, getAbortSignal } from 'svelte';

	let a = $state(0);
	const d = $derived.by(() => {
		const n = a;
		getAbortSignal().onabort = () => console.log('abort ' + n);
		return n;
	});

	let two;
</script>

<button onclick={() => {
	fork(() => (a = 1));
	two = fork(() => (a = 2));
}}>fork</button>
<button onclick={() => two.commit()}>commit</button>

<p>{await d}</p>
```

After `fork` and `commit`, the component shows `2` and has logged `abort 1` and `abort 2`, but not `abort 0`.

- Expected failures: `08-async/abort-signal-fork-commit-other-fork [client]`.
- Evidence: The controller of the last evaluation in the real world is moved to the record of another batch when a fork evaluates the derived (`keep_global_run`), so with a second fork the records no longer belong to the evaluations. With one fork the signals are aborted as specified. Found by the review of package 08-async-06.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### An each block is not updated when an outgoing teardown writes its collection {#sec-annex-f-each-outgoing-teardown}

Violates [[ref:each.render]], [[ref:async.batch.commit]]. In async mode, when one update replaces a branch and changes a keyed collection, and a teardown of the outgoing branch writes state that the collection depends on, the each block keeps showing the old items.

Minimal reproduction (test `08-async/each-collection-written-by-outgoing-teardown`; `View.svelte` assigns `view` in an effect and resets it in the teardown):

```svelte
<script>
	import View from './View.svelte';
	let page = $state(0);
	let view = $state();
	const items = $derived([view === undefined ? 'none' : 'some', `x${page}`]);
</script>

<button onclick={() => (page += 1)}>next</button>

{#if page % 2}
	<View bind:view label="odd" />
{:else}
	<View bind:view label="even" />
{/if}

<ul>{#each items as item (item)}<li>{item}</li>{/each}</ul>
```

- Expected failures: `08-async/each-collection-written-by-outgoing-teardown`.
- Evidence: The DOM and the collection differ after the update; the cause was not traced.
- Upstream: reported in sveltejs/svelte#19907 (open); sveltejs/svelte#19908 (open) corrects it.

#### Effects in blocks run after those of the parent when the content waited {#sec-annex-f-async-block-effect-order}

Violates [[ref:effect.order.component]]. When the content of the root, or of a boundary with a `pending` snippet, is shown after it has waited for an `await`, the `$effect`s of a component inside a block run after the `$effect`s of the component that renders the block.

Minimal reproduction (test `08-async/effect-order-child-in-block-root-waits`):

```svelte
<script>
	import Child from './Child.svelte';

	$effect(() => {
		console.log('parent');
	});
</script>

{#if true}<Child />{/if}
<p>{await Promise.resolve(1)}</p>
```

`Child.svelte`:

```svelte
<script>
	$effect(() => {
		console.log('child');
	});
</script>
```

The component logs `parent` and then `child`. Without the block or without the `await` it logs `child` first.

- Expected failures: `08-async/effect-order-child-in-block-root-waits [client]`.
- Evidence: The same happens with key and each blocks. `#process` (`reactivity/batch.js`) collects the effects of the shown content again, with the comment "so they are flushed in tree order", but the effects of blocks that were created while the content waited are run in a second step. The documentation says that effects of children run before those of their parents. Found by the review of package 08-async-06.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### An event attribute with an `await` compiles to invalid code {#sec-annex-f-event-attribute-await}

Violates [[ref:async.suspending.positions]]. An `await` in the value of an event attribute of an element, `svelte:window`, `svelte:document` or `svelte:body` is accepted, but the generated client module does not parse.

Minimal reproduction (compiled with `experimental.async`; `h` returns a function):

```svelte
<button onclick={h(await p)}></button>
```

Loading the module throws `SyntaxError: Unexpected reserved word`. The test `90-formal-pkg-08-async-12/event-attributes` has the attribute on all four kinds of element.

- Expected failures: `90-formal-pkg-08-async-12/event-attributes [client]`.
- Evidence: `build_event_handler` in `3-transform/client/visitors/shared/events.js` puts an expression that has a call into `$.derived(() => ...)`, a function that is not async, and one without a call into the listener, which is not async either. Attributes that are not events are memoized with an async function. The documentation allows `await` "inside your markup" in this mode, without an exception for events. Found by the Lean model of package 08-async-12.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### An attribute of a boundary with an `await` compiles to invalid code {#sec-annex-f-boundary-attribute-await}

Violates [[ref:async.suspending.positions]]. An `await` in the value of an attribute of a `svelte:boundary` is accepted, but the generated client module does not parse.

Minimal reproduction (compiled with `experimental.async`; `h` returns a function; test `90-formal-pkg-08-async-12/boundary-attribute`):

```svelte
<svelte:boundary onerror={h(await p)}>content</svelte:boundary>
```

Loading the module throws `SyntaxError: Unexpected reserved word`.

- Expected failures: `90-formal-pkg-08-async-12/boundary-attribute [client]`.
- Evidence: `3-transform/client/visitors/SvelteBoundary.js` puts the expression into a getter, `get onerror() { return h(await p); }`, which cannot be async. The props of a component have the same form in the source and are awaited before the component is created. Found by the Lean model of package 08-async-12.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### An async expression waits for a constant that only its neighbor reads {#sec-annex-f-async-expression-blocked}

Violates [[ref:async.expr.concurrent]]. When an expression of a template reads an async `{@const}` tag, or a binding of the instance script that is declared after an `await`, the other async expressions of the same part of the template start only when the constant, or the step of the script, has settled, although they do not depend on it.

Minimal reproduction (test `08-async/expr-concurrent-next-to-const`):

```svelte
<script>
	let show = $state(true);

	const requests = new Map();

	function q(key, value) {
		console.log(`${key}(${value})`);
		return new Promise((fulfil) => requests.set(`${key}(${value})`, fulfil));
	}

	export function settle(key, value) {
		requests.get(key)(value);
	}
</script>

{#if show}
	{@const x = await q('const', 1)}
	<b>{x}</b>
	<b>{await q('other', 2)}</b>
{/if}
```

Only `const(1)` is logged until its promise is settled; `other(2)` should be logged at once too. The test `08-async/expr-concurrent-next-to-script-binding` has the same with a top-level `await` of the script.

- Expected failures: `08-async/expr-concurrent-next-to-const [client]`, `08-async/expr-concurrent-next-to-script-binding [client]`.
- Evidence: the client transform puts both expressions into one `$.template_effect` and passes it the promises on which any of its expressions depends, so the runtime starts none of them before. If the second `<b>` is put inside `{#if true}`, its request starts at once. The documentation says that "Svelte will do as much asynchronous work as it can in parallel", with two expressions of the markup as the example. Found by the Lean model of package 08-async-12.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### A derived evaluated for an independent batch aborts its signal in an earlier batch {#sec-annex-f-abort-derived-independent-batch}

Violates [[ref:async.abort.effect]], [[ref:async.abort.rerun]], [[ref:async.batch.independent]]. When two open batches write different sources of a synchronous derived that calls `getAbortSignal()`, its evaluation for the later batch aborts the signal of its evaluation for the earlier one, and the two batches are combined, although they do not overlap.

Minimal reproduction (test `08-async/abort-signal-derived-independent-batch`):

```svelte
<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	const requests = new Map();

	function q(key, value) {
		console.log(`${key}(${value})`);
		return new Promise((fulfil) => requests.set(`${key}(${value})`, fulfil));
	}

	export function settle(key, value) {
		requests.get(key)(value);
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}

	const d = $derived.by(() => {
		const value = a + b;
		getAbortSignal().addEventListener('abort', () => console.log(`abort d(${value})`));
		return value;
	});
</script>

<p>{a} {b} {await q('q', d)}</p>
```

With the first request settled, `set_a(1)` starts `q(1)`. While it is pending, `set_b(10)` logs `abort d(1)`, `q(10)`, `abort d(10)` and `q(11)`. It should log `q(10)` only, and the page should show `0 10` with the result of `q(10)` when that settles.

- Expected failures: `08-async/abort-signal-derived-independent-batch [client]`.
- Evidence: when the async expression calls `getAbortSignal()` itself, instead of the derived, the reference aborts nothing and commits the later batch on its own. The comment of `supersedes` (`runtime.js`) says that the runs of other earlier batches "read their writes, which this run didn't see, so they still apply in their views". But the evaluation of a derived for the earlier batch has become its global run, and `abort_replaced` aborts the signal of the global run when it is outdated in the real world. Found by the review of package 08-async-11.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### A commit aborts the signal of a current evaluation of a derived {#sec-annex-f-abort-derived-commit}

Violates [[ref:async.abort.effect]], [[ref:reactivity.abort.same-run]]. When a batch is committed while a later open batch has written the same source, the signal of an evaluation that takes place at the commit is aborted at once, although nothing has replaced the evaluation. This concerns expressions of the template that have a call, which the compiler turns into deriveds, and synchronous deriveds that only an effect reads.

Minimal reproduction (test `08-async/abort-signal-memoized-expression-commit`):

```svelte
<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);

	const requests = new Map();

	function q(key, value) {
		console.log(`${key}(${value})`);
		return new Promise((fulfil) => requests.set(`${key}(${value})`, fulfil));
	}

	export function settle(key, value) {
		requests.get(key)(value);
	}

	export function set_a(value) {
		a = value;
	}

	function note(signal, value) {
		signal.addEventListener('abort', () => console.log(`abort ${value}`));
		return value;
	}
</script>

<p>{note(getAbortSignal(), a)} {await q('q', a)}</p>
```

With the first request settled, after `set_a(1)`, a flush, `set_a(2)` and a flush, the settlement of `q(1)` logs `abort 0` and `abort 1`. The page shows `1 1`, so the evaluation with 1 is current until `q(2)` settles, and only `abort 0` should be logged. The test `08-async/abort-signal-derived-of-effect-commit` has a derived that an `$effect` reads.

- Expected failures: `08-async/abort-signal-memoized-expression-commit [client]`, `08-async/abort-signal-derived-of-effect-commit [client]`.
- Evidence: a `$effect` or `$effect.pre` that calls `getAbortSignal()` itself behaves correctly in the same situation (test `90-formal-pkg-08-async-11/effects-batches`). By reading of `runtime.js` and `batch.js`: since the later batch has written the source, the evaluation is recorded in the view of the batch that is being committed, and the end of the batch drops this record and aborts its signal. Found by the review of package 08-async-11.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### Entries that a pending batch writes to a `SvelteMap` are shown {#sec-annex-f-batch-svelte-map}

Violates [[ref:async.batch.view]], [[ref:async.batch.wait]]. A `SvelteMap` keeps its values in one map outside the batches. If a later independent batch evaluates a reader of the map while the batch that changed it is pending, the reader sees the new entries.

Minimal reproduction (test `08-async/batch-svelte-map-entries-held`):

```svelte
<script>
	import { SvelteMap } from 'svelte/reactivity';
	const map = new SvelteMap([['a', 'A']]);
	let slow = $state(0);
	let other = $state(0);
	let resolve;

	function load(n) {
		return n === 0 ? 0 : new Promise((fulfil) => (resolve = () => fulfil(n)));
	}

	const shown = $derived(`${other}: ${[...map].map((e) => e.join('=')).join(' ')} ${map.size}`);

	function add() {
		slow += 1;
		map.set('a', 'A2');
		map.set('b', 'B');
	}
</script>

<i>{await load(slow)}</i>
<p>{shown}</p>
<button onclick={add}>add</button>
<button onclick={() => (other += 1)}>other</button>
<button onclick={() => resolve()}>resolve</button>
```

- Expected failures: `08-async/batch-svelte-map-entries-held`.
- Evidence: The version sources of the map are held back like other state, the entries are not.
- Upstream: reported in sveltejs/svelte#19557 (open); sveltejs/svelte#17908 (open) corrects it.

#### A pending const tag is counted several times {#sec-annex-f-effect-pending-const}

Violates [[ref:async.effect-pending.count]]. While a const tag with an `await` is pending and the content reads the constant, `$effect.pending()` returns 3 instead of 1.

Minimal reproduction (test `08-async/effect-pending-counts-async-const-once`):

```svelte
<script>
	let value = $state(0);
	let resolve;

	function load(n) {
		return n === 0 ? 0 : new Promise((fulfil) => (resolve = () => fulfil(n)));
	}
</script>

<button onclick={() => (value += 1)}>change</button>
<button onclick={() => resolve()}>resolve</button>

<svelte:boundary>
	{#key value}
		{@const title = await load(value)}
		<h2>{title}</h2>
	{/key}
	<span>{$effect.pending()}</span>
	{#snippet pending()}loading{/snippet}
</svelte:boundary>
```

- Expected failures: `08-async/effect-pending-counts-async-const-once`.
- Evidence: [[ref:async.effect-pending.count]] counts evaluations of async expressions, of which there is one. The count depends on whether the content reads the constant.
- Upstream: reported in sveltejs/svelte#19498 (open), where a maintainer questions whether the numeric value is meaningful.

#### An element inserted into text breaks hydration after an await {#sec-annex-f-hydrate-async-element-in-text}

Violates [[ref:api.hydrate.mismatch-async]]. When something inserts an element into the text of a branch of the server output, as browsers do for telephone numbers, and the branch is hydrated after an await, hydration fails without recovering.

Minimal reproduction (test `08-async/hydrate-element-inserted-in-text-recovers`; the text `123` of the server output is replaced by `<a href="tel:123">123</a>`):

`List.svelte`:

```svelte
<script>
	import Row from './Row.svelte';
	const items = await Promise.resolve([{ title: 'Call 123 today', important: false }]);
</script>

<ul>{#each items as item}<Row {item} />{/each}</ul>
```

`Row.svelte`:

```svelte
<script>
	let { item } = $props();
</script>

<li>{#if item.first}<b>first</b>{:else}{item.title}{/if} {#if item.important}<i>!</i>{/if}</li>
```

- Expected failures: `08-async/hydrate-element-inserted-in-text-recovers`.
- Evidence: The correction of [[ref:sec-annex-f-hydrate-async-mismatch]] does not cover this case.
- Upstream: reported in sveltejs/svelte#19705 (open).

#### A pending async derived of a script is counted several times {#sec-annex-f-effect-pending-script-derived}

Violates [[ref:async.effect-pending.count]]. While one async derived in the script of a component created by an update is pending, `$effect.pending()` returns 3 if the template reads the derived, and 2 if it does not, instead of 1.

Minimal reproduction (test `08-async/effect-pending-counts-script-derived-once`):

`main.svelte`:

```svelte
<script>
	import One from './One.svelte';

	let show = $state(false);
	let release;
	const q = () => new Promise((fulfil) => (release = () => fulfil('a')));
</script>

<button onclick={() => (show = true)}>show</button>
<button onclick={() => release()}>resolve</button>

<svelte:boundary>
	<u>{$effect.pending()}</u>
	{#if show}<One {q} />{/if}
	{#snippet pending()}loading{/snippet}
</svelte:boundary>
```

`One.svelte`:

```svelte
<script>
	let { q } = $props();
	let a = $derived(await q());
</script>

<b>{a}</b>
```

- Expected failures: `08-async/effect-pending-counts-script-derived-once [client]`.
- Evidence: There is one evaluation, and the count depends on whether the template reads the derived. The same kind of defect as [[ref:sec-annex-f-effect-pending-const]], which is about const tags.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### An exported constant declared after a top-level await stays undefined {#sec-annex-f-exports-const-after-await}

Violates [[ref:async.script.exports]]. In production mode, a constant that the instance script exports and that is declared in a script step is undefined on the component instance, also after the step has run.

Minimal reproduction (test `08-async/script-export-const-after-await-production`):

```svelte
<script>
	export const before = 1;
	export const value = await Promise.resolve(5);
</script>
```

After the promise has settled, `mount(Component, { target }).value` is undefined; in development mode it is 5.

- Expected failures: `08-async/script-export-const-after-await-production`, `90-formal-pkg-08-async-08/defect-exports-const`.
- Evidence: `client_component` (`3-transform/client/transform-client.js`) emits a getter for an export in development mode, and in production mode for a variable declared with `let` or `var`, but a plain property initialized with the current value for a constant. This is an optimization that is right only when the script is not suspended. Found by the Lean model of package 08-async-08.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A `svelte:element` whose tag must be awaited cannot be rendered on the server in development mode {#sec-annex-f-dynamic-element-dev-await}

Violates [[ref:async.suspending.positions]], [[ref:async.ssr.await-render]], [[ref:async.ssr.script]], [[ref:svelte-element.server]]. In development mode, the server output for a `svelte:element` whose `this` expression contains an await expression does not parse, so the component cannot be loaded. If the expression reads an async derived, rendering throws a `TypeError`, because the derived is read before it exists. In production mode, and on the client, both work.

Minimal reproduction (test `08-async/ssr-svelte-element-await-tag-dev`, compiled with `dev: true` and `experimental.async`):

```svelte
<p>before</p>
<svelte:element this={await Promise.resolve('b')}>content</svelte:element>
```

Loading the module throws `SyntaxError: Unexpected reserved word`. The test `08-async/ssr-svelte-element-derived-tag-dev` has `const tag = $derived(await Promise.resolve('b'))` and `this={tag}`.

- Expected failures: `08-async/ssr-svelte-element-await-tag-dev`, `08-async/ssr-svelte-element-derived-tag-dev`.
- Evidence: `SvelteElement.js` of the server transform stores the tag in a variable in development mode and adds its declaration to `context.state.init`, which runs in the synchronous function of the component, before the asynchronous block that `create_child_block` makes for the element. The production output of the same component is correct (`08-async/ssr-svelte-element-await-tag`, `08-async/ssr-svelte-element-derived-tag`). [[ref:sec-annex-f-dynamic-element-dev-order]] has the same cause.
- Upstream: no issue found (searched for `svelte:element` with `await` and for "reserved word"). Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### `await` in the key of an each block is accepted {#sec-annex-f-each-key-await}

Violates [[ref:async.enable.required-template]], [[ref:async.enable.runes-only]]. An `await` in the key expression of an each block is accepted without `experimental.async`, and in legacy mode with the option. The client code has the `await` in a function that is not async, so the generated module does not parse.

Minimal reproduction (test `08-async/ce-template-each-key-requires-option`):

```svelte
<script>
	let p = $state(1);
</script>

{#each [1] as x (await p)}
	<p>{x}</p>
{/each}
```

- Expected failures: `08-async/ce-legacy-mode-each-key`, `08-async/ce-template-each-key-requires-option`.
- Evidence: The messages of `experimental_async` and `legacy_await_invalid` (sveltejs/svelte#15844, commit 0672e4822) speak of template expressions without an exception, and an `await` in the collection expression of the same block is rejected. `EachBlock.js` (`2-analyze/visitors`) visits the key without the expression metadata that `AwaitExpression.js` tests; when the metadata of the block was passed in an experiment, both programs were rejected with the required codes. With the option in runes mode the generated code is invalid too; [[ref:sec-async-suspending-positions]] leaves that case undefined.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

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

#### Server-rendered head content of a branch that hydration does not select stays {#sec-annex-f-mismatch-hydrate-head}

Violates [[ref:if.hydrate.mismatch]], [[ref:each.hydrate.mismatch]], [[ref:await.hydrate.mismatch]], [[ref:svelte-head.hydrate]]. When a block selects another branch during hydration than the server did, the server-rendered nodes of the branch are removed from the target, but the nodes that a `svelte:head` of a component in it rendered stay in `document.head`, and are not removed later either. If the selected branch contains the same component, its head content is in the document twice. The head content of the items that the server rendered and the client list does not have stays as well ([[ref:each.hydrate.count]]).

Minimal reproduction (test `16-special-elements/head-hydrate-branch-mismatch`; `$effect.tracking()` is false on the server and true on the client):

`main.svelte`:

```svelte
<script>
	import Head from './Head.svelte';
</script>

{#if $effect.tracking()}<b>client</b><Head />{:else}<i>server</i><Head />{/if}
```

`Head.svelte`:

```svelte
<svelte:head><meta name="spec-head" content="x" /></svelte:head>
```

After hydration `document.head` contains the `meta` element twice.

- Expected failures: `16-special-elements/head-hydrate-branch-mismatch [hydrate]`, `09-control-flow/if-hydration-mismatch-head [hydrate]`, `09-control-flow/each-hydration-mismatch-head [hydrate]`, `09-control-flow/await-hydration-mismatch-head [hydrate]`.
- Evidence: The blocks remove the nodes between their markers (`skip_nodes`, `dom/hydration.js`), which are in the body. `head` (`dom/blocks/svelte-head.js`) claims the nodes in `document.head` only when a `svelte:head` is instantiated, so nothing owns those of the other branch. That head content must not be there twice is asserted by the test `head-meta-hydrate-duplicate` of the reference and was the subject of sveltejs/svelte#12475. No source was found that speaks of this case. [[ref:sec-annex-f-boundary-hydrate-head]] is the same omission for a boundary that fails. Found by the Lean package 00-front-37.
- Upstream: no issue found. The tests fail in the same way on main at commit fc630386f (svelte 5.63.0).

#### Effects of a pending fragment that contains another await block never run {#sec-annex-f-await-nested-effects}

Violates [[ref:await.pending]], [[ref:attach.call]], [[ref:effect.timing.mount]], [[ref:lifecycle.onmount.timing]]. When the pending fragment of an `{#await}` block is created while a `flushSync()` runs, and it contains another `{#await}` block whose promise has not settled, the DOM is correct, but the effects, attachments, `bind:this` updates and `onMount` callbacks that are created with the fragment never run. The runtime itself performs a `flushSync()` when a promise settles, so an application does not have to call it.

Minimal reproduction (test `09-control-flow/await-pending-effects-before-nested-await`):

```svelte
<script>
	const never = new Promise(() => {});
	const settled = Promise.resolve(1);
	let element = $state();

	$effect(() => {
		if (element) console.log('bind ' + element.id);
	});
</script>

{#await settled then value}
	{#await never}
		<p id="outer" bind:this={element} {@attach (node) => console.log('attach ' + node.id)}>{value}</p>
		{#await never}<i>wait</i>{/await}
	{/await}
{/await}
```

Nothing is logged. Without the inner `{#await never}` both lines are logged. The second case (test `09-control-flow/await-pending-flush-after-mount-nested-await`) has two blocks and a `flushSync()` right after `mount`; `Child` has an `$effect` and an `onMount` callback, which do not run:

```svelte
<script>
	import Child from './Child.svelte';

	const never = new Promise(() => {});
</script>

{#await never}
	<Child />
	{#await never}<i>wait</i>{/await}
{/await}
```

- Expected failures: `09-control-flow/await-pending-effects-before-nested-await`, `09-control-flow/await-pending-flush-after-mount-nested-await [client]`.
- Evidence: In `resolve` (`dom/blocks/await.js`) the task of the outer block calls `Batch.ensure()`, which queues no flush of the new batch, because the `flushSync()` in progress is to flush it. Before it does, it runs the task of the inner block, which was created in that batch: `resolve` finds `current_batch === batch`, deactivates the batch and creates another one. The first batch, which holds the effects, is never flushed. In a copy of 5.59.2 that does not deactivate the batch while a `flushSync()` runs, both tests pass. The second test passes in hydrate mode, where the pending fragment is created without a task. Found by the Lean model of package 00-front-26.
- Upstream: no issue found. Both tests also fail with svelte 5.63.0.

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

#### A mutation of an element is not seen through an array pattern in legacy mode {#sec-annex-f-each-array-pattern-mutation}

Violates [[ref:each.item.reactive]], [[ref:legacy.state.mutation]]. In legacy mode, an each block that takes its elements apart with an array pattern is not updated by a mutation of an element. With an object pattern it is.

Minimal reproduction (test `09-control-flow/each-array-pattern-mutation-legacy`):

```svelte
<script>
	let items = [[1], [2]];
</script>

<button onclick={() => (items[0][0] = 7)}>mutate</button>
<p>{#each items as [value]}<i>{value}</i>{/each}</p>
<p>{#each items as { 0: value }}<i>{value}</i>{/each}</p>
```

After a click the first paragraph still shows `1`, the second shows `7`.

- Expected failures: `09-control-flow/each-array-pattern-mutation-legacy [client]`, `09-control-flow/each-array-pattern-mutation-legacy [hydrate]`.
- Evidence: `EachBlock.js` puts `$.to_array(...)` in a `$.derived` instead of a `$.derived_safe_equal`. `to_array` returns the same array, so the derived does not change. Since sveltejs/svelte#16015 (commit 81a34aa13).
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Default values of each patterns read internal objects for later identifiers {#sec-annex-f-each-default-later}

Violates [[ref:each.context-pattern]], [[ref:each.context-pattern.tdz]]. On the client, a default value in the context pattern of an each block that refers to its own identifier or to a later one reads an internal function instead of the value. A function in the default value therefore cannot use these identifiers, also when it is called after they have been initialized, and development mode throws no `ReferenceError`. A default value that is a plain identifier is evaluated although it is not needed, which throws in development mode.

Minimal reproduction (test `09-control-flow/each-destructuring-default-closure`):

```svelte
<p>{#each [{ c: 2 }] as { get = () => c, c }}{get()}{/each}</p>
```

The server renders `2`, the client does not. The test `09-control-flow/each-destructuring-default-recursive` has a function that calls itself. In development mode, `{#each items as { a, b = c, c }}` throws a `ReferenceError` for elements that have a `b` (`09-control-flow/each-destructuring-default-forward-unevaluated-dev`), and `{ a = a }` and `{ a, b = String(c), c }` do not throw one when the default value is evaluated (`09-control-flow/each-destructuring-default-self-dev`, `09-control-flow/each-destructuring-default-tdz-update-dev`).

- Expected failures: `09-control-flow/each-destructuring-default-closure [client]`, `09-control-flow/each-destructuring-default-closure [hydrate]`, `09-control-flow/each-destructuring-default-recursive [client]`, `09-control-flow/each-destructuring-default-recursive [hydrate]`, `09-control-flow/each-destructuring-default-forward-unevaluated-dev [client]`, `09-control-flow/each-destructuring-default-forward-unevaluated-dev [hydrate]`, `09-control-flow/each-destructuring-default-self-dev [client]`, `09-control-flow/each-destructuring-default-tdz-update-dev [client]`.
- Evidence: `EachBlock.js` registers how an identifier is read only after it has visited the default values before it, so references to it are emitted unchanged. `build_fallback` (`compiler/utils/ast.js`) passes simple default values as ordinary arguments of `$.fallback`, which are always evaluated. The reference checks the temporal dead zone in development mode on purpose (sveltejs/svelte#10714, sveltejs/svelte#15369). [[ref:sec-annex-f-const-closure]] and [[ref:sec-annex-f-snippet-default-self]] are the same defect for const tags and snippet parameters.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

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

#### An each block in a replaced key block throws {#sec-annex-f-each-in-replaced-key}

Violates [[ref:key.change]], [[ref:each.render]]. When one effect changes the collection of an each block and a later effect of the same flush changes the key of the key block around it, which the collection reads too, the commit throws a TypeError (`Cannot read properties of undefined (reading 'e')`).

Minimal reproduction (test `09-control-flow/each-in-replaced-key-same-flush`):

```svelte
<script>
	let text = $state('a');
	let suffix = $state('a');
	let key = $state('a');

	$effect(() => {
		suffix = text;
	});
	$effect(() => {
		key = text;
	});
</script>

<button onclick={() => (text += 'b')}>add</button>

{#key key}
	{#each [...key, suffix.length] as entry}
		<p>{entry}</p>
	{/each}
{/key}
```

- Expected failures: `09-control-flow/each-in-replaced-key-same-flush`.
- Evidence: The exception is thrown by `reconcile` (`dom/blocks/each.js`); its cause was not traced.
- Upstream: reported in sveltejs/svelte#19371 (open); sveltejs/svelte#19708 (open) corrects it.

#### Key blocks use the legacy comparison without a component context {#sec-annex-f-key-legacy-flag}

Violates [[ref:key.same]]. In production mode, when any legacy component was loaded, a runes component that has no component context creates the content of a key block again although the key is the same object.

Minimal reproduction (test `09-control-flow/key-same-object-legacy-loaded`; `Legacy.svelte` has `<svelte:options runes={false} />`):

```svelte
<script>
	// importing a legacy-mode component loads the legacy runtime; this component has no component
	// context of its own (no effect, no props), and is still in runes mode
	import Legacy from './Legacy.svelte';

	const object = {};
	let count = $state(0);
</script>

<button onclick={() => count++}>{count}</button>

{#key (count, object)}
	<p>content</p>
{/key}
```

- Expected failures: `09-control-flow/key-same-object-legacy-loaded`.
- Evidence: `key.js` chooses the comparison with `!is_runes()`, which is wrong for a component without a context, as in [[ref:sec-annex-f-unsafe-mutation]].
- Upstream: no issue found.

#### An outroing else fragment is removed when the list changes again {#sec-annex-f-each-else-outro-again}

Violates [[ref:each.remove-transition]], [[ref:each.fallback]] and step 3.i of [[ref:sec-createeachblock]]. When the list of an each block changes from one non-empty list to another while the content of its else fragment is outroing, that content is removed at once instead of when its outro has finished.

Minimal reproduction (test `09-control-flow/each-fallback-outro-list-changes`):

```svelte
<script>
	let items = $state([]);
	const slow = () => ({ duration: 100 });
</script>

<button onclick={() => (items = ['a'])}>one</button>
<button onclick={() => (items = ['a', 'b'])}>two</button>
<div>{#each items as item (item)}<p>{item}</p>{:else}<p id="empty" out:slow>empty</p>{/each}<hr /></div>
```

After a click on "one", `#empty` stays for its outro; after a click on "two" within the 100 milliseconds it is gone.

- Expected failures: `09-control-flow/each-fallback-outro-list-changes [client]`, `09-control-flow/each-fallback-outro-list-changes [hydrate]`.
- Evidence: `commit` in `each.js` calls `pause_effect` for the fallback on every commit with a non-empty list, also when it is already paused. `pause_children` returns early for an inert effect, so no transition is found, and `pause_effect` destroys the effect as if it had none. Items that are already outroing are skipped by the same block, and the fallback is kept for its outro when the list changes only once (test `09-control-flow/each-fallback-outro`, which passes). `commit` has this form since sveltejs/svelte#17150 (commit c02ad03bf); versions before it were not tested. The cause differs from that of [[ref:sec-annex-f-each-controlled]]: this each block is not the only child of its element.
- Upstream: no issue found. The test also fails on main at commit b7d22d3f1.

#### Items stay when an outroing item is selected again {#sec-annex-f-each-reselect-outroing}

Violates [[ref:each.keyed.remove]], [[ref:each.remove-transition]]. When a flush selects an outroing item of a keyed each block again, while an item that was removed with it has finished its outro already, and the same flush removes other items, the items after the finished one are not removed: they play no outro and stay in the document.

Minimal reproduction (test `09-control-flow/each-keyed-reselect-outroing-remove-rest`):

```svelte
<script>
	const t = (node, duration) => ({ duration });
	let items = $state.raw([1, 2, 3]);
</script>

<button onclick={() => (items = [3])}>first</button>
<button onclick={() => (items = [1])}>second</button>
<div>{#each items as k (k)}<p data-key={k} out:t={k === 2 ? 50 : 100}></p>{/each}</div>
```

Click `first`, wait 60 ms (the outro of 2 has finished, that of 1 has not) and click `second`. The item 3 stays next to 1 for good.

- Expected failures: `09-control-flow/each-keyed-reselect-outroing-remove-rest`.
- Evidence: Items that are removed together leave the document together, when all their outros have finished. Selecting 1 again leaves only finished items in the group, so `reconcile` (`dom/blocks/each.js`) destroys them (`destroy_effects(state, array_from(group.done))`) before it collects the items to remove. The collection starts at the item after the last one of the new list (`current`), which is the destroyed item 2, whose `next` is null, so it ends there and does not reach 3 (from reading). Found by the Lean model of package 21-stdlib-motion-06.
- Upstream: not looked up. The code is the same on main at commit b7d22d3f1 (from reading).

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

#### Snippets of `svelte:boundary` without the declarations of the content {#sec-annex-f-boundary-snippet-declarations}

Violates [[ref:snippet.props.boundary-const-reference]]. On the client, a `failed` snippet that reads a declaration tag of the boundary content throws a `ReferenceError`, unless the value is known at compile time; const tags work. On the server, a `failed` or `pending` snippet can read neither const tags nor declaration tags of the content.

Minimal reproduction (test `10-template-tags/snippet-boundary-const-reference-server-pending`):

```svelte
<script>
	let { n = 1 } = $props();
</script>

<svelte:boundary>
	{@const x = n + 1}
	<p>{x}</p>
	{#snippet pending()}<i>{x}</i>{/snippet}
</svelte:boundary>
<svelte:boundary>
	{const y = n + 2}
	<p>{y}</p>
	{#snippet pending()}<i>{y}</i>{/snippet}
</svelte:boundary>
```

The server throws `ReferenceError: x is not defined`.

- Expected failures: `10-template-tags/snippet-boundary-const-reference-server-pending`, `10-template-tags/snippet-boundary-const-reference-server-failed`, `10-template-tags/snippet-boundary-declaration-reference [client]`, `10-template-tags/snippet-boundary-declaration-reference [hydrate]`, `90-formal-pkg-10-template-tags-11/boundary-pending-server [server]`, `90-formal-pkg-10-template-tags-11/boundary-pending-declarations [server]`, `90-formal-pkg-10-template-tags-11/boundary-failed-server [server]`, `90-formal-pkg-10-template-tags-11/boundary-failed-declarations [client]`.
- Evidence: The compiler accepts the reference and rejects it only with `experimental.async` (sveltejs/svelte#16643). The client visitor `SvelteBoundary.js` duplicates the const tags in the snippets on purpose ("to resolve this we cheat"; the comment calls it a mistake to have allowed this, to be reverted in the future) and leaves out declaration tags, which were added later (sveltejs/svelte#18282). The server visitor duplicates nothing, so a component that works on the client fails in server rendering; the sample of the reference (`const-tag-boundary-deprecated-usage`) runs only on the client. The test `10-template-tags/snippet-boundary-const-reference` passes because its declaration tag is a constant that the compiler inlines. Found by the Lean model of package 10-template-tags-11.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Const tags of `svelte:boundary` run before its declaration tags on the client {#sec-annex-f-boundary-const-before-declaration}

Violates [[ref:decl.const-order]], [[ref:const.value]]. On the client, a const tag in the content of `svelte:boundary` that reads a preceding declaration tag with `$derived`, or with a `$state` that is assigned somewhere, reads an internal object. In development mode it throws a `ReferenceError` for every declaration tag whose value is not known at compile time. The same content in an if block works, and so does server rendering.

Minimal reproduction (test `10-template-tags/const-boundary-reads-declaration`):

```svelte
<script>
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
<svelte:boundary>
	{const d = $derived(n * 2)}
	{@const e = d + 1}
	<p>{e}</p>
</svelte:boundary>
```

The paragraph shows `[object Object]1` instead of `3`.

- Expected failures: `10-template-tags/const-boundary-reads-declaration [client]`, `10-template-tags/const-boundary-reads-declaration [hydrate]`, `10-template-tags/const-boundary-reads-declaration-dev [client]`, `10-template-tags/const-boundary-reads-declaration-dev [hydrate]`, `90-formal-pkg-10-template-tags-11/boundary-const-derived [client]`, `90-formal-pkg-10-template-tags-11/boundary-const-derived [hydrate]`, `90-formal-pkg-10-template-tags-11/boundary-declarations-dev [client]`, `90-formal-pkg-10-template-tags-11/boundary-declarations-dev [hydrate]`.
- Evidence: The client visitor `SvelteBoundary.js` visits the const tags before the rest of the content and puts them at its start (`block.body.unshift(...const_tags)`). The reads of the names of declaration tags are not registered yet, and the declarations stand after the const tags. In production the deriveds of the const tags run later, which hides the order for bindings without a rune. [[ref:sec-annex-f-const-boundary]] has the same cause. Found by the Lean model of package 10-template-tags-11.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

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

#### A later const tag with a pattern does not shadow an outer binding {#sec-annex-f-const-forward-pattern}

Violates [[ref:const.forward-reference-runes]]. On the client in development mode, when the initializer of a const tag reads a name that the pattern of a later const tag declares, and an enclosing scope declares the same name, it reads the outer binding instead of throwing a `ReferenceError`.

Minimal reproduction (test `10-template-tags/const-forward-reference-pattern-dev`):

```svelte
<script>
	let { b } = $props();
</script>

{#each [1] as x}
	{@const a = b}
	{@const [b] = [x]}
	<p>{a}{b}</p>
{/each}
```

With `b` equal to 2 the paragraph shows `21`.

- Expected failures: `10-template-tags/const-forward-reference-pattern-dev [client]`, `90-formal-pkg-10-template-tags-11/forward-pattern-outer-dev [client]`.
- Evidence: Development mode reads const tags eagerly "in order to hit any 'Cannot access x before initialization' errors". `ConstTag.js` (`3-transform/client/visitors`) declares a variable `computed_const` for a tag with a pattern, not its names, so the name in the earlier initializer is that of the enclosing scope. With an identifier in place of the pattern, or without the outer binding, the read throws. The server throws. Found by the Lean model of package 10-template-tags-11.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A snippet in an element copies the declarations around the element {#sec-annex-f-element-snippet-declarations}

Violates [[ref:snippet.scope.closure]], [[ref:decl.state]], [[ref:decl.evaluate-once]], [[ref:const.lazy]]. When a snippet block is a child of a regular element that has no declaration tag of its own, the client evaluates the declaration tags and const tags of the fragment around the element a second time in the element. The content of the element has its own copy of the state, and the side effects of the initializers happen twice.

Minimal reproduction (test `10-template-tags/snippet-in-element-shares-state`):

```svelte
{#if true}
	{let n = $state(0)}
	<div>{#snippet s()}<i>{n}</i>{/snippet}{@render s()}</div>
	<button onclick={() => (n += 1)}>{n}</button>
{/if}
```

After a click the button shows 1 and the snippet still shows 0. In the tests `10-template-tags/snippet-in-element-declarations-once` and `10-template-tags/snippet-in-element-const-once` the function called by the initializer is called twice.

- Expected failures: `10-template-tags/snippet-in-element-shares-state [client]`, `10-template-tags/snippet-in-element-shares-state [hydrate]`, `10-template-tags/snippet-in-element-declarations-once [client]`, `10-template-tags/snippet-in-element-declarations-once [hydrate]`, `10-template-tags/snippet-in-element-const-once [client]`, `10-template-tags/snippet-in-element-const-once [hydrate]`, `90-formal-pkg-10-template-tags-06/closure-element [client]`, `90-formal-pkg-10-template-tags-06/closure-element [hydrate]`.
- Evidence: `RegularElement.js` (`3-transform/client/visitors`) lets the children of the element share the `consts` of the parent fragment when the element has no declarations, and emits this list again in the block that it creates for an element with a snippet block. The server output has the declarations once. A regression of sveltejs/svelte#18282 (commit 59d3a36f8), which added declaration tags: the test with a const tag passes on 5.53.0. Found by the Lean model of package 10-template-tags-06.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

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

- Expected failures: `10-template-tags/debug-legacy-rerun`, `90-formal-pkg-10-template-tags-14/legacy-rerun`.
- Evidence: The untrack was added by sveltejs/svelte#13690 (commit ad578a5da, svelte 5.0.5) so that the tag would not log for every deep change; it also untracks the argument itself. The documentation says the values are logged whenever they change. Decided by a Svelte maintainer: a defect; the untrack was meant only for deep changes.
- Upstream: no issue found.

#### A debug tag argument named `__proto__` is not logged {#sec-annex-f-debug-proto}

Violates [[ref:debug.log]], [[ref:debug.server]]. The object that a debug tag logs has no property for an argument named `__proto__`, on the client and on the server; an object value becomes the prototype of the logged object instead.

Minimal reproduction (test `90-formal-pkg-10-template-tags-14/argument-proto`):

```svelte
<script>
	const __proto__ = { v: 1 };
	const a = 1;
</script>

{@debug a, __proto__}
```

The logged object has the own property `a` only; the expected object has `a` and `__proto__`.

- Expected failures: `90-formal-pkg-10-template-tags-14/argument-proto`.
- Evidence: Both `DebugTag.js` visitors (client and server transform) write `__proto__: value` in an object literal, which sets the prototype of the object ([ECMA-262](https://tc39.es/ecma262/#sec-__proto__-property-names-in-object-initializers)). The same confusion in `$state.snapshot` was corrected as a bug (sveltejs/svelte#19739, [[ref:sec-annex-f-snapshot-proto]]); props and `class:` directives have it too ([[ref:sec-annex-f-proto-name]]). Found by the Lean model of package 10-template-tags-14.
- Upstream: not searched for debug tags; sveltejs/svelte#19302 (open) is about such keys in generated object literals. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the test was run.

#### A debug tag without arguments in a static element is dropped {#sec-annex-f-debug-empty-static}

Violates [[ref:debug.log]]. On the client, a debug tag without arguments that is inside an element does nothing when the rest of the content of the element is static: it does not log and does not execute its `debugger` statement. At the top level of a fragment, in an element with dynamic content, and on the server it logs an empty object.

Minimal reproduction (test `10-template-tags/debug-no-arguments-static-element`):

```svelte
<p>{@debug}text</p>
```

Nothing is logged; the expected log is one empty object.

- Expected failures: `10-template-tags/debug-no-arguments-static-element [client]`, `10-template-tags/debug-no-arguments-static-element [hydrate]`.
- Evidence: Since sveltejs/svelte#12849 (commit 0a06a3f2b), which skips static subtrees, `RegularElement.js` of the client transform discards the statements of the children if no visitor of the analysis has marked the fragment as dynamic. For a debug tag only the visitor of its identifiers does this (`Identifier.js`), so a tag with an argument works, also with a constant one, and a tag without arguments is lost with the static content.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the test was run.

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

#### An html tag whose value contains an empty comment does not hydrate {#sec-annex-f-html-hydrate-empty-comment}

Violates [[ref:html-tag.hydrate.adopt]], [[ref:api.hydrate.adopt]]. When the value of an `{@html}` tag contains an empty comment at its top level, hydration over the server output for the same value emits `hydration_mismatch` and mounts the component anew. With `recover: false`, `hydrate` throws `hydration_failed`.

Minimal reproduction (test `10-template-tags/html-tag-hydrate-empty-comment`; the prop `s` is `<b>a</b><!----><i>b</i>` on both sides):

```svelte
<script>
	let { s } = $props();
	let value = $state(s);
	export const server = [...(globalThis.document?.querySelectorAll('main *') ?? [])];
	export function change() {
		value = '<u>new</u>';
	}
</script>

<div>{@html value}.</div>
```

The same happens when the tag is the only child of the element (test `10-template-tags/html-tag-hydrate-empty-comment-sole`).

- Expected failures: `10-template-tags/html-tag-hydrate-empty-comment [hydrate]`, `10-template-tags/html-tag-hydrate-empty-comment-sole [hydrate]`.
- Evidence: `html` (`dom/blocks/html.js`, since sveltejs/svelte#12335) takes the first comment without data after the start as the end of the tag, and the server writes the value as it is between its markers (`server/blocks/html.js`). An implementation must be able to hydrate its own server output ([[ref:sec-hydration-markers]]). Such strings are not only written by hand: the `body` of a `render` result that contains an `{@html}` tag has empty comments. In a copy of 5.59.2 with another text in the end marker, both tests pass. Found by the Lean model of package 00-front-31.
- Upstream: no issue found. The tests fail in the same way on main at commit 3e8a77309 (svelte 5.63.0), whose change of the same function (sveltejs/svelte#19266) is about empty values ([[ref:sec-annex-f-html-hydrate]]).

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

#### `setup` in an added each item runs before the insertion {#sec-annex-f-raw-snippet-item}

Violates [[ref:snippet.raw.setup]]. When an update adds an item to an each block, and the only content of the item is a render tag of a raw snippet, `setup` is called with an element that has not been inserted anywhere: it has no parent and no siblings. The items of the first render, and items with other content around the render tag, are not affected.

Minimal reproduction (test `10-template-tags/raw-snippet-setup-each-item-added`):

```svelte
<script>
	import { createRawSnippet } from 'svelte';

	let xs = $state([1]);

	const raw = createRawSnippet((x) => ({
		render: () => `<i>${x()}</i>`,
		setup(el) {
			console.log(`${x()} ${el.nextSibling !== null}`);
		}
	}));
</script>

<p>{#each xs as x}{@render raw(x)}{/each}</p>
<button onclick={() => (xs = [1, 2])}>add</button>
```

The callback logs `1 true`, and `2 false` after the click.

- Expected failures: `10-template-tags/raw-snippet-setup-each-item-added [client]`, `10-template-tags/raw-snippet-setup-each-item-added [hydrate]`, `90-formal-pkg-10-template-tags-10/setup-item [client]`, `90-formal-pkg-10-template-tags-10/setup-item [hydrate]`.
- Evidence: `get_offscreen_anchor` (`client/dom/blocks/each.js`) returns a cached text node without a parent, unless a custom renderer is active, and the render tag passes this anchor on to the raw snippet. The insertion before it does nothing; `reconcile` moves the element to its place after `setup` has run. Before commit 190e64acd (sveltejs/svelte#17258, first released in 5.45.5), which is about the time at which items are destroyed, the anchor of an added item was in a document fragment, so the element was inserted (from reading). Found by the Lean model of package 10-template-tags-10.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Hydrated content that starts with a render tag outlives its block {#sec-annex-f-render-tag-hydrate-start}

Violates [[ref:render.callee-change]], [[ref:if.update.switch]], [[ref:key.change]], [[ref:api.hydrate.interactive]]. When the content of an `{#if}` or `{#key}` block starts with a render tag, and after hydration the render tag changes to another snippet or to none, the content is no longer removed with the block: it stays in the document when an `{#if}` leaves the branch, and next to the new content when the key of a `{#key}` changes.

Minimal reproduction (test `10-template-tags/render-callee-change-hydrated-if`, which also has a branch with an element after the render tag; `10-template-tags/render-callee-change-hydrated-key` has a `{#key}` block):

```svelte
<script>
	let show = $state(true);
	let flag = $state(true);
</script>

{#snippet a()}<i>a</i>{/snippet}
{#snippet b()}<b>b</b>{/snippet}

<button onclick={() => (flag = !flag)}>flag</button>
<button onclick={() => (show = !show)}>show</button>

<section>{#if show}{@render (flag ? a : b)()}{/if}</section>
```

After hydration, a click on `flag` and one on `show`, the section still contains `<b>b</b>`; after `mount` it is empty.

- Expected failures: `10-template-tags/render-callee-change-hydrated-if [hydrate]`, `10-template-tags/render-callee-change-hydrated-key [hydrate]`.
- Evidence: The server writes a marker after the content of a render tag, but none before it (`RenderTag.js`, server `visitors`). So the branch takes the first node of the snippet as the start of its own nodes (`comment` and `from_html` in `dom/template.js`), and this node is detached when the snippet changes; `remove_effect_dom` then starts at a detached node. Text or an element before the render tag, or an `{#if}`, `{@html}`, `svelte:element`, `svelte:boundary` or dynamic component in its place, avoids the defect. A component or snippet that starts with such a render tag has it too. In a copy of 5.59.2 that inserts a comment before the content during hydration and makes it the start, the tests pass. sveltejs/svelte#18960 corrected the same confusion of the start of a branch for async content ([[ref:sec-annex-f-async-hydrate-ownership]]). Found by the Lean model of package 00-front-25.
- Upstream: no issue found. The tests also fail with svelte 5.63.0, which has that correction.

#### An empty raw snippet throws in development mode {#sec-annex-f-raw-snippet-empty}

Violates [[ref:snippet.raw.single-element]]. When the trimmed HTML of a raw snippet is empty, the client in development mode throws a `TypeError` instead of emitting `invalid_raw_snippet_render`.

Minimal reproduction (test `10-template-tags/raw-snippet-empty-dev`, with `dev: true`):

```svelte
<script>
	import { createRawSnippet } from 'svelte';
	const empty = createRawSnippet(() => ({ render: () => ' ' }));
</script>

<div>{@render empty()}</div>
```

- Expected failures: `10-template-tags/raw-snippet-empty-dev [client]`.
- Evidence: `createRawSnippet` (`client/dom/blocks/snippet.js`) takes the first child of the fragment, which is `null`, and calls `get_next_sibling(element)` in the condition of the warning. The condition exists to report HTML that is not a single element (sveltejs/svelte#12535, commit 518d9854f), and it fails for the shortest such HTML.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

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

#### A direct call of the implicit `children` snippet is not checked {#sec-annex-f-children-direct-call}

Violates [[ref:snippet.value.direct-call]]. In development mode, a direct call of the `children` snippet that is made from the content of a component element, as in `{children()}`, throws a `TypeError` of the generated code and not `invalid_snippet_arguments`, on the client and on the server. A snippet block, also one named `children`, is checked.

Minimal reproduction (test `90-formal-pkg-10-template-tags-08/direct-call-children`; compiled with `dev: true`):

`main.svelte`:

```svelte
<script>
	import C from './C.svelte';
</script>

<C>x</C>
```

`C.svelte`:

```svelte
<script>
	let { children } = $props();
</script>

<p>{children()}</p>
```

- Expected failures: `90-formal-pkg-10-template-tags-08/direct-call-children`.
- Evidence: The check was added for this case: sveltejs/svelte#15517 reports the unhelpful `TypeError` of `{@html children()}` with the content of a component element, and sveltejs/svelte#15521 (commit ec1d85c89) closed it. But `validate_snippet_args` is emitted only by the `SnippetBlock.js` visitors. The component visitors (`shared/component.js`) make the snippet of the content without it, although they give it the other check of development mode, the one for conversions to a string (sveltejs/svelte#15766). Found by the Lean model of package 10-template-tags-08.
- Upstream: no other issue found. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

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

#### Attributes of a component see the snippets in its content {#sec-annex-f-snippet-component-attribute}

Violates [[ref:snippet.scope.not-outside]], [[ref:scope.expr.scope]], [[ref:scope.shadowing]]. An attribute in the start tag of a component that names an outer binding gets the snippet in the content of the component instead, if there is one with this name, in the output for the client and for the server.

Minimal reproduction (test `10-template-tags/snippet-prop-not-visible-in-start-tag`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';

	const header = 'Title';
</script>

<Child title={header}>
	{#snippet header()}<b>snippet</b>{/snippet}
</Child>
```

`Child.svelte`:

```svelte
<script>
	let { title, header } = $props();
</script>

<p title={typeof title}>{@render header()}</p>
```

The child gets a function as `title` instead of the String `Title`.

- Expected failures: `10-template-tags/snippet-prop-not-visible-in-start-tag`.
- Evidence: The analysis resolves the name to the outer binding, but the generated code declares the snippets in a block that also contains the call of the component with its props (`const header = ($$anchor) => {...}; Child($$anchor, { title: header, header, ... })`). A declaration tag in the content is not seen by the attributes. [[ref:sec-annex-f-element-attribute-scope]] is the same mistake for the attributes of an element and a declaration tag. Found by the Lean model of package 10-template-tags-04.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

#### A closure in a snippet default that refers to its own parameter reads an internal object {#sec-annex-f-snippet-default-self}

Violates [[ref:snippet.params.defaults]]. On the client, a closure in the default value of a snippet parameter that refers to the parameter itself yields the internal object that holds the parameter when it is called.

Minimal reproduction (test `10-template-tags/snippet-params-default-self-closure`):

```svelte
{#snippet f(a = () => typeof a)}
	<p>{a()}</p>
{/snippet}

{@render f()}
```

The client renders `object` instead of `function`.

- Expected failures: `10-template-tags/snippet-params-default-self-closure [client]`, `10-template-tags/snippet-params-default-self-closure [hydrate]`.
- Evidence: The same kind of error as in [[ref:sec-annex-f-const-closure]], where the reference is to a later parameter.
- Upstream: no issue found.

#### Array patterns of snippet parameters read internal objects {#sec-annex-f-snippet-nested-array}

Violates [[ref:snippet.params.destructuring]], [[ref:snippet.params.defaults]]. On the client, the default value of an array pattern in a snippet parameter reads an internal function instead of the value of an earlier parameter. An array pattern inside an array pattern throws a `TypeError` for every argument, because the inner pattern is applied to an internal object. The server is correct.

Minimal reproduction (tests `90-formal-pkg-10-template-tags-09/defaults-array-pattern` and `90-formal-pkg-10-template-tags-09/destructuring-nested-array`):

```svelte
{#snippet f(a, [b] = [a])}{a}{b}{/snippet}
{@render f(1)}

{#snippet g([a, [b]])}{a}{b}{/snippet}
{@render g([1, [2]])}
```

The first render tag shows the text of a function for `b` instead of `1`. The second one throws.

- Expected failures: `90-formal-pkg-10-template-tags-09/defaults-array-pattern [client]`, `90-formal-pkg-10-template-tags-09/defaults-array-pattern [hydrate]`, `90-formal-pkg-10-template-tags-09/destructuring-nested-array [client]`, `90-formal-pkg-10-template-tags-09/destructuring-nested-array [hydrate]`.
- Evidence: `SnippetBlock.js` of the client transform registers in `child_state` how the parameters and the intermediate arrays are read, but visits the values of the intermediate arrays with the outer state, so the names in them are emitted unchanged (`$.fallback($$arg1?.(), () => [a], true)`, `$.to_array($$array[1], 1)`). The expressions of the names are visited with `child_state`. Found by the Lean model of package 10-template-tags-09.
- Upstream: no issue found. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### Development mode checks the temporal dead zone of snippet parameters only in part {#sec-annex-f-snippet-default-later}

Violates [[ref:snippet.params.defaults-tdz]], [[ref:snippet.params.defaults]]. On the client in development mode, a default value reads an internal value and throws no `ReferenceError` if it reads a later parameter that is an identifier without a default value, or its own parameter, or if it is evaluated for the first time in an update. A default value that is only the name of a later parameter throws although the argument is not `undefined`. The server is correct.

Minimal reproduction (compiled with `dev: true`; tests `90-formal-pkg-10-template-tags-09/tdz-dev-identifier`, `90-formal-pkg-10-template-tags-09/tdz-dev-not-evaluated` and, for updates, `90-formal-pkg-10-template-tags-09/tdz-dev-update`):

```svelte
{#snippet f(a = b, b)}{a}{b}{/snippet}
{@render f()}

{#snippet g(a = b, b = 1)}{a}{b}{/snippet}
{@render g(5)}
```

The first render tag shows the text of a function instead of throwing. The second one throws a `ReferenceError` instead of showing `51`.

- Expected failures: `90-formal-pkg-10-template-tags-09/tdz-dev-identifier [client]`, `90-formal-pkg-10-template-tags-09/tdz-dev-not-evaluated [client]`, `90-formal-pkg-10-template-tags-09/tdz-dev-update [client]`.
- Evidence: Development mode reads every parameter when the snippet is rendered "in order to hit any 'Cannot access x before initialization' errors" (`SnippetBlock.js`). An identifier becomes a parameter of the generated function (`b = $.noop`), which is initialized before the other parameters are read; how a name is read is registered only after the default values before it have been visited, so later the internal object is read; and `build_fallback` (`compiler/utils/ast.js`) passes simple default values as ordinary arguments of `$.fallback`, which are always evaluated. [[ref:sec-annex-f-each-default-later]] is the same defect for each blocks. Found by the Lean model of package 10-template-tags-09.
- Upstream: no issue found. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### `$inspect` in the template warns about bindings of declaration tags {#sec-annex-f-inspect-referenced-locally}

Violates [[ref:decl.warn.referenced-locally]], [[ref:state.warn.referenced-locally-inspect]]. A read inside the arguments of `$inspect` in an expression tag, an attribute or a const tag causes `state_referenced_locally` when the binding is declared by a declaration tag, although `$inspect` reads it again when it changes. In a script, and in the declarator of a declaration tag, it does not.

Minimal reproduction (test `10-template-tags/decl-warn-referenced-locally-inspect-expression`):

```svelte
{let v = $state.raw(1)}
{$inspect(v)}
<p title={$inspect(v)}></p>
{#if v}{$inspect(v)}{/if}
<button onclick={() => (v = 2)}>{v}</button>
```

The compiler emits three warnings.

- Expected failures: `10-template-tags/decl-warn-referenced-locally-inspect-expression [compile]`, `10-template-tags/decl-warn-referenced-locally-inspect-const-tag [compile]`.
- Evidence: To avoid the warning, `CallExpression.js` visits the arguments of `$inspect` with a function depth that is one higher (sveltejs/svelte#12651). The template is analyzed at a lower depth than the script, so in the template the higher depth equals that of the declaration.
- Upstream: no issue found. On main at commit b7d22d3f1 (after svelte 5.61.1) `{$inspect(v)}` still warns; `$inspect` in an attribute or a const tag is rejected there (sveltejs/svelte#19524, commit 6d9f90daa).

#### TypeScript assertions around a render tag expression or a debug tag argument are rejected {#sec-annex-f-tag-typescript-wrapper}

Violates [[ref:render.invalid-expression]], [[ref:debug.invalid-arguments]], [[ref:ts.erase.expressions]]. With `lang="ts"`, `{@render s(1) as any}`, `{@render s(1)!}` and `{@render (s(1) satisfies any)}` are rejected with `render_tag_invalid_expression`, and `{@debug y as any}` and `{@debug y!}` with `debug_tag_invalid_arguments`, although the tags are valid without the TypeScript syntax.

Minimal reproduction (test `10-template-tags/render-expression-typescript-wrapper`):

```svelte
<script lang="ts">
	let y = 1;
</script>

{#snippet s(x)}<p>{x}</p>{/snippet}

{@render s(y) as any}
{@render s(y)!}
{@render (s(y) satisfies any)}
```

- Expected failures: `10-template-tags/render-expression-typescript-wrapper`, `10-template-tags/debug-argument-typescript-wrapper`.
- Evidence: The documentation shows an `as` expression in the markup and says that all type-only features are supported. The same syntax is accepted around the callee (`{@render (s as any)(1)}`) and in other tags. The parser checks the type of the expression node (`1-parse/state/tag.js`) before `remove_typescript_nodes` runs (`compiler/index.js`), so it sees the node of the assertion; the checks of the analysis, for example the one of `render_tag_invalid_call_expression`, see the expression without it.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

#### Default values of snippet parameters and each patterns are not transformed on the server {#sec-annex-f-server-pattern-defaults}

Violates [[ref:snippet.params.defaults]], [[ref:store.sub.server]], [[ref:derived.server]], [[ref:state.snapshot.anywhere]], [[ref:state.eager.anywhere]]. On the server, the default values in the parameters of a snippet block and in the context pattern of an each block stay in the output as they are written. A store subscription there throws a `ReferenceError`, a derived gives the internal function instead of its value, and `$state.snapshot(...)` and `$state.eager(...)` in a snippet parameter throw a `ReferenceError` (for each patterns see [[ref:sec-annex-f-block-pattern-unchecked]]). The client is correct.

Minimal reproduction (test `03-scoping/store-sub-snippet-default`):

```svelte
<script>
	import { readable } from 'svelte/store';

	const h = readable('H');
</script>

{#snippet s(y = $h)}<p>{y}</p>{/snippet}
{@render s()}
{@render s('a')}
```

- Expected failures: `03-scoping/store-sub-snippet-default [server]`, `03-scoping/store-sub-snippet-default [hydrate]`, `03-scoping/store-sub-each-pattern-default [server]`, `03-scoping/store-sub-each-pattern-default [hydrate]`, `05-derived-effects/derived-read-snippet-default [server]`, `05-derived-effects/derived-read-each-pattern-default [server]`, `04-state/snapshot-snippet-default [server]`, `04-state/snapshot-snippet-default [hydrate]`, `04-state/eager-snippet-default [server]`, `04-state/eager-snippet-default [hydrate]`.
- Evidence: The server transform passes `node.parameters` (`3-transform/server/visitors/SnippetBlock.js`) and `node.context` (`EachBlock.js`) to the output without visiting them. It visits the patterns of `{:then}` clauses and const tags, where the same default values work (test `03-scoping/store-sub-const-pattern-default`). The two derived tests pass when hydrating, because the client replaces the text.
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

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

#### `bind:group` in a keyed each block mixes the groups of items {#sec-annex-f-group-keyed-items}

Violates [[ref:bind.group.each]]. The binding group of an item of a keyed each block is chosen by the index that the item has when the group binding is set up. When items are inserted before others, or removed before others are appended, a new item gets the index that an older item had at its setup, and the two items share a binding group: a click in one item assigns the values that are checked in both.

Minimal reproduction (test `90-formal-pkg-11-bindings-07/defect-keyed-items`):

```svelte
<script>
	let items = $state([{ id: 1, sel: [] }, { id: 2, sel: [] }]);
</script>

<button onclick={() => items.unshift({ id: 3, sel: [] })}>add</button>
{#each items as x (x.id)}
	<input type="checkbox" bind:group={x.sel} value="a" />
	<input type="checkbox" bind:group={x.sel} value="b" />
{/each}
```

After `add`, a click on the first checkbox (item 3) assigns `['a']`, and a click on the fourth (item 1) then assigns `['a', 'b']` instead of `['b']`.

- Expected failures: `90-formal-pkg-11-bindings-07/defect-keyed-items`.
- Evidence: `BindDirective` of the client transform passes `each.metadata.index` to `$.bind_group`, which reads it once and keeps the array `binding_group[index]` (`dom/elements/bindings/input.js`). The selection of the members was introduced by sveltejs/svelte#10368 (commit bd0ebf3b8). Found by the Lean model of package 11-bindings-07.
- Upstream: sveltejs/svelte#19300 (open) proposes a correction for the same program. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A shadowed each context splits a `bind:group` {#sec-annex-f-group-shadowed-each}

Violates [[ref:bind.group.each]], [[ref:bind.group.identity]]. Whether an each block contributes to a binding group is decided by the names of its bindings, not by the bindings. When a declaration tag in a block between the each block and the input declares the name again, the binding expression does not reference the each block, but each item gets its own binding group.

Minimal reproduction (test `90-formal-pkg-11-bindings-07/defect-shadowed-item`):

```svelte
<script>
	let g = $state({ sel: [] });
</script>

{#each ['a', 'b'] as x}
	{#if true}
		{@const v = x}
		{#if true}
			{@const x = g}
			<input type="checkbox" bind:group={x.sel} value={v} />
		{/if}
	{/if}
{/each}
```

A click on both checkboxes assigns `['b']` instead of `['a', 'b']`.

- Expected failures: `90-formal-pkg-11-bindings-07/defect-shadowed-item`.
- Evidence: `BindDirective` of the analysis (`phases/2-analyze/visitors/BindDirective.js`) tests `parent.metadata.declarations.has(id.name)`. The selection of the members was introduced by sveltejs/svelte#10368 (commit bd0ebf3b8). Found by the Lean model of package 11-bindings-07.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Different String keys give one key path of `bind:group` {#sec-annex-f-group-key-path}

Violates [[ref:bind.group.identity]]. The key path of a binding expression is serialized without escaping, so that a String key with the characters of the separators can give the key path of another expression, and the inputs share a binding group.

Minimal reproduction (test `90-formal-pkg-11-bindings-07/defect-key-path-strings`):

```svelte
<script>
	let a = $state({ x: { y: [] }, 'x"].["y': [] });
</script>

<input type="checkbox" bind:group={a['x']['y']} value="a" />
<input type="checkbox" bind:group={a['x"].["y']} value="b" />
```

After a click on the first checkbox, a click on the second assigns `['a', 'b']` instead of `['b']`.

- Expected failures: `90-formal-pkg-11-bindings-07/defect-key-path-strings`.
- Evidence: `extract_all_identifiers_from_expression` (`compiler/utils/ast.js`) pushes `["${node.value}"]` and joins the parts with `.`. The selection of the members was introduced by sveltejs/svelte#10368 (commit bd0ebf3b8). Found by the Lean model of package 11-bindings-07.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### `bind:group` in the else branch of an each block throws {#sec-annex-f-group-each-else}

Violates [[ref:bind.group.each]]. An input in the else branch of an each block, whose binding expression uses a name that is the context of this block and of an outer one, is taken for a member of an item of the block. The generated program reads the index of that item, which is not declared in the else branch, and throws a ReferenceError.

Minimal reproduction (test `90-formal-pkg-11-bindings-07/defect-each-else`):

```svelte
<script>
	let gs = $state([{ parts: [], sel: [] }]);
</script>

{#each gs as x}
	{#each x.parts as x}
		{x}
	{:else}
		<input type="checkbox" bind:group={x.sel} value="a" />
	{/each}
{/each}
```

Mounting throws `ReferenceError: $$index is not defined`.

- Expected failures: `90-formal-pkg-11-bindings-07/defect-each-else`.
- Evidence: The loop over `context.path` in `phases/2-analyze/visitors/BindDirective.js` does not tell the body of an each block from its fallback, and compares names only. The selection of the members was introduced by sveltejs/svelte#10368 (commit bd0ebf3b8). Found by the Lean model of package 11-bindings-07.
- Upstream: no issue found (sveltejs/svelte#10017, closed, reported the same exception for another program). The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Hydration of a checkbox group does not remove an unchecked member {#sec-annex-f-group-hydrate-unchecked}

Violates [[ref:bind.hydrate.group]]. When the user unchecked a checkbox with `bind:group` before hydration, the assigned array is not the one that a `change` event would assign: the group value of the unchecked member is not left out if another checked member has it, and the group value `undefined` always is.

Minimal reproduction (test `11-bindings/hydrate-group-checkbox-unchecked`), where the first and the third checkbox are unchecked before hydration:

```svelte
<script>
	let one = $state.raw(['a']);
	let two = $state.raw(['b', undefined]);
</script>

<input type="checkbox" value="a" bind:group={one} />
<input type="checkbox" value="a" bind:group={one} />
<input type="checkbox" value="b" bind:group={two} />
<input type="checkbox" bind:group={two} />
```

Hydration assigns `['a']` and `[]`, so that the first checkbox is checked again. A `change` event assigns `[]` and `[undefined]`.

- Expected failures: `11-bindings/hydrate-group-checkbox-unchecked [hydrate]`, `90-formal-pkg-11-bindings-05/defect-hydrate-group`.
- Evidence: The microtask of `bind_group` (`dom/elements/bindings/input.js`, sveltejs/svelte#11986, commit 0d51dbae3) calls `get_binding_group_value(binding_group, value, input.checked)` with its own variable `value`, which is still `undefined`; the `change` listener passes `input.__value`. Found by the Lean model of package 11-bindings-05.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### `bind:this` without a value generates an invalid program {#sec-annex-f-bind-this-shorthand}

Violates [[ref:bind.early.expression]]. `bind:this` without a value is accepted on elements and components, and compiled for the client to a setter with the assignment `this = $$value`. This is a syntax error, so the generated module cannot be loaded.

Minimal reproduction (test `11-bindings/this-shorthand-element`):

```svelte
<div bind:this></div>
```

- Expected failures: `11-bindings/this-shorthand-component`, `11-bindings/this-shorthand-element`.
- Evidence: No JavaScript engine accepts the output, and `bind:this={this}` is rejected with `bind_invalid_expression`. The parser makes an identifier with the name of the directive as the expression of a directive without a value (`1-parse/state/element.js`), and the analysis exempts the name `this` from the check that the identifier resolves (`2-analyze/visitors/BindDirective.js`). That the code is `bind_invalid_expression` is inferred.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

#### Binding names of `Object.prototype` are not rejected {#sec-annex-f-bind-prototype-name}

Violates [[ref:bind.target.unknown-name]]. `bind:toString`, `bind:constructor`, `bind:valueOf` and `bind:__proto__` on an element are not rejected with `bind_invalid_name`. When compiling for the client the compiler throws an internal error without a code (`unknown binding toString`), and when compiling for the server it accepts the component.

Minimal reproduction (test `11-bindings/target-unknown-name-prototype`):

```svelte
<script>
	let v = $state();
</script>

<div bind:toString={v}></div>
```

- Expected failures: `11-bindings/target-unknown-name-prototype`.
- Evidence: `BindDirective.js` (`2-analyze/visitors`) tests `node.name in binding_properties`, which is true for inherited properties. An internal error is not a diagnostic, and the two targets disagree. Found by the Lean model of package 11-bindings-03.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

#### An assignment to an exported `const` in a legacy template gets the wrong error {#sec-annex-f-exported-const-legacy}

Violates [[ref:bind.early.assignment]], [[ref:scope.assign.binding-const]], [[ref:scope.assign.const]]. In legacy mode, when the template assigns or binds a constant that the instance script exports, the compiler reports `state_invalid_export` for the declaration instead of `constant_binding` or `constant_assignment`, although the component has no state.

Minimal reproduction (test `11-bindings/constant-binding-exported-legacy`):

```svelte
<script>
	export const value = 1;
</script>

<input bind:value />
```

- Expected failures: `11-bindings/constant-binding-exported-legacy`, `03-scoping/assign-const-exported-template-legacy`.
- Evidence: The message ("Cannot export state from a module if it is reassigned") speaks of state, in a component that is not a module. Without `export`, in runes mode, and for an assignment in the script the right code is reported. `2-analyze/index.js` turns every variable that the template assigns into legacy state without looking at the kind of its declaration, and the visitor of the export declaration tests this first.
- Upstream: no issue found. A checkout of main at 5.61.1 behaves in the same way.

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

#### A spread attribute after a function binding of a component overrides it {#sec-annex-f-function-binding-spread}

Violates [[ref:bind.component.precedence]]. A prop of a component element that is bound with two functions gets the value of a spread attribute that follows the directive, on the client and on the server.

Minimal reproduction (test `11-bindings/component-function-binding-over-spread`):

```svelte
<script>
	import Child from './Child.svelte';

	let a = $state('bound');
	let b = $state('bound');
	const props = { x: 'spread' };
</script>

<Child bind:x={() => a, (v) => (a = v)} {...props} /><Child {...props} bind:x={() => b, (v) => (b = v)} />
```

`Child.svelte`:

```svelte
<script>
	let { x = $bindable() } = $props();
</script>

<i>{x}</i>
```

The first component shows `spread` instead of `bound`.

- Expected failures: `11-bindings/component-function-binding-over-spread`.
- Evidence: With `bind:x={a}` the binding wins: sveltejs/svelte#14575 (commit ca67aa1b3, "ensure bindings always take precedence over spreads") adds the props of a binding after all others, on both sides. sveltejs/svelte#14307 (commit 5771b455c), merged three days later, added the branch for function bindings to both `shared/component.js` visitors without that delay.
- Upstream: no issue found. The code of both transforms is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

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

#### Content bindings of `svelte:element` are not rendered on the server {#sec-annex-f-content-element-server}

Violates [[ref:bind.server.content]]. On a `svelte:element`, the server renders the children instead of the value of `bind:textContent`, `bind:innerText` or `bind:innerHTML`; the client shows the value.

Minimal reproduction (test `11-bindings/content-server-svelte-element`):

```svelte
<script>
	let text = $state('a & b');
	let html = $state('<b>bold</b>');
	let tag = $state('section');
</script>

<svelte:element this={tag} contenteditable="true" bind:textContent={text}>child</svelte:element>
<svelte:element this={tag} contenteditable="true" bind:innerHTML={html}></svelte:element>
```

- Expected failures: `11-bindings/content-server-svelte-element [server]`, `90-formal-pkg-11-bindings-04/defect-content-element`.
- Evidence: `build_element_attributes` (`3-transform/server/visitors/shared/element.js`) returns the content that such a binding gives; `RegularElement.js` uses the result, and `SvelteElement.js` ignores it. When the element has children, hydration also emits `hydration_mismatch`; this was reproduced but not reviewed. Found by the Lean model of package 11-bindings-04.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

#### An option rendered by `svelte:element` is not selected on the server {#sec-annex-f-select-element-server}

Violates [[ref:bind.server.select]]. In a `select` with `bind:value`, an option that a `svelte:element` renders does not get the `selected` attribute on the server when its value is the bound value; a client mount and hydration select it.

Minimal reproduction (test `11-bindings/select-server-option-svelte-element`):

```svelte
<script>
	let v = $state('b');
	let tag = $state('option');
</script>

<select bind:value={v}><option>a</option><svelte:element this={tag} value="b">B</svelte:element></select>
```

- Expected failures: `11-bindings/select-server-option-svelte-element [server]`, `90-formal-pkg-11-bindings-04/defect-select-element`.
- Evidence: The server transform of an `option` element (`RegularElement.js`) calls `renderer.option`, which compares the value; that of `svelte:element` (`SvelteElement.js`) does not know the name of the element and compares nothing. The client looks at the options in the DOM. Found by the Lean model of package 11-bindings-04.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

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

- Expected failures: `11-bindings/textarea-children-initial-hydrate`, `90-formal-pkg-11-bindings-05/defect-hydrate-textarea`.
- Evidence: Hydration loses content that both the server and a client mount show, and differs from the rule for `defaultValue` (sveltejs/svelte#14289).
- Upstream: no issue found.

#### A textarea whose children contain an expression ignores its binding on the server {#sec-annex-f-textarea-children-server}

Violates [[ref:bind.server.textarea]], [[ref:bind.value.textarea]]. When the children of a `textarea` contain an expression tag, the server renders them although the bound value is a String that is not empty. A client mount shows the bound value. Hydration keeps the children and assigns them to the bound variable, so its state is lost.

Minimal reproduction (test `11-bindings/textarea-children-expression-server`):

```svelte
<script>
	let v = $state('bound');
	let x = $state('c');
</script>

<textarea bind:value={v}>child {x}</textarea>
<output>{v}</output>
```

- Expected failures: `11-bindings/textarea-children-expression-server [server]`, `11-bindings/textarea-children-expression-server [hydrate]`, `90-formal-pkg-11-bindings-04/defect-textarea-children`.
- Evidence: The visitor `RegularElement.js` of the analysis moves such children into a `value` attribute after the directive, and the server takes the last of both as the content. With static children the bound value is rendered. Found by the Lean model of package 11-bindings-04.
- Upstream: no issue found. A checkout of main at 5.61.1 (commit b7d22d3f1) behaves in the same way.

#### `bind:this` becomes null after the outro of a replaced element {#sec-annex-f-bind-this-outro}

Violates [[ref:bind.this.destroy]], [[ref:component.bind.this.dynamic]]. When a switch replaces an element or component that has an outro, the binding holds the new one until the outro of the old one finishes. The teardown of the old binding then reads the bound value as it was before the switch, concludes that it still holds the old element, and assigns null.

Minimal reproduction (test `11-bindings/this-replaced-element-outro`):

```svelte
<script>
	import { fade } from 'svelte/transition';

	let first = $state(true);
	let element = $state();
</script>

<button onclick={() => (first = !first)}>toggle</button>

{#if first}
	<p bind:this={element} out:fade={{ duration: 100 }}>first</p>
{:else}
	<p bind:this={element}>second</p>
{/if}

<output>{element?.textContent}</output>
```

- Expected failures: `11-bindings/this-replaced-element-outro`, `15-components/bind-this-dynamic-outro`, and the generated tests `90-formal-render-integration/dynamic-001 [client]`, `90-formal-render-integration/dynamic-003 [client]`, `90-formal-render-integration/dynamic-005 [client]`, `90-formal-render-integration/dynamic-007 [client]`, `90-formal-render-integration/dynamic-009 [client]`.
- Evidence: A regression of 5.58.1, which contains sveltejs/svelte#19030; the change was not isolated. sveltejs/svelte#8891 reported the same symptom for Svelte 4 ("incorrectly nulling the bound value, in situations where the variable has since been bound to another element") and was closed as fixed in Svelte 5.
- Upstream: no issue found.

#### `bind:this` in an each block assigns null to the place of the element {#sec-annex-f-bind-this-same-place}

Violates [[ref:bind.this.each]]. When the variables of an each item change but denote the same place, and the program has assigned another value to that place, the binding assigns the element and then null, so the element is lost.

Minimal reproduction (test `11-bindings/this-each-same-place`):

```svelte
<script>
	let items = $state([{ id: 'a' }, { id: 'b' }]);
	let els = $state({});
</script>

{#each items as item (item.id)}
	<p bind:this={els[item.id]}>{item.id}</p>
{/each}
<button
	onclick={() => {
		els = {};
		items = [{ id: 'a' }, { id: 'b' }];
	}}>reload</button
>
<output>{els.a?.textContent} {els.b?.textContent}</output>
```

After the click, `els.a` and `els.b` are null, although the elements are still in the document.

- Expected failures: `11-bindings/this-each-same-place [client]`, `11-bindings/this-each-same-place [hydrate]`, `90-formal-pkg-11-bindings-08/each-same-place [client]`, `90-formal-pkg-11-bindings-08/each-same-place [hydrate]`.
- Evidence: `bind_this` (`dom/elements/bindings/this.js`, sveltejs/svelte#10598, commit a2164ff9f) assigns the element and then "nullif[ies] the binding at the previous position if it isn't already taken over by a different effect"; it finds there the element that it has just assigned. That pull request was made to align the bindings with Svelte 4, which assigns null first and the element afterwards, so that "references are nulled out before they're created". The same symptom was reported as a bug for component instances (sveltejs/svelte#15698, sveltejs/svelte#18145). sveltejs/svelte#18147 (commit ada307696) fixed it for a place that holds a state proxy of the instance; its author asks why the null is assigned last. Found by the Lean model of package 11-bindings-08.
- Upstream: no issue found for this case. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### `bind:this` in snippet content is null in the teardowns of its component {#sec-annex-f-bind-this-snippet-owner}

Violates [[ref:bind.this.destroy-timing]]. When a `bind:this` directive is in snippet content that a component in an inner block renders, null is assigned in the teardown of the branch that contains the rendering component, not in that of the component that contains the directive. The `onDestroy` callbacks and `$effect` teardowns of the latter then read null.

Minimal reproduction (test `90-formal-pkg-11-bindings-08/defect-snippet-owner`), with the component below destroyed by its parent:

```svelte
<script>
	import { onDestroy } from 'svelte';
	import Wrapper from './Wrapper.svelte';

	let el = $state();
	onDestroy(() => console.log(el));
</script>

{#if true}
	<Wrapper><p bind:this={el}></p></Wrapper>
{/if}
```

`Wrapper.svelte`:

```svelte
<script>
	let { children } = $props();
	$effect(() => {});
</script>

{@render children()}
```

It logs null instead of the element. Without the `{#if}` it logs the element, and also if `Wrapper` needs no component context (without the `$effect`).

- Expected failures: `90-formal-pkg-11-bindings-08/defect-snippet-owner`.
- Evidence: `bind_this` (`dom/elements/bindings/this.js`, sveltejs/svelte#17885, commit be36c934c) stops at the effect of `component_context`, which is the context of the component that renders the snippet. Its comment names "the effect containing the component bind:this is in", and the pull request wants to keep "the binding around as long as needed" for "components wanting to access the bound property on teardown". Found by the Lean model of package 11-bindings-08.
- Upstream: no issue found. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### An element with a size binding stays observed when it is destroyed before its effects run {#sec-annex-f-size-binding-early-destroy}

Violates [[ref:bind.dimensions.unobserve]]. `bind:clientWidth`, `bind:clientHeight`, `bind:offsetWidth` and `bind:offsetHeight` observe the element when they are set up, but stop observing it only if their effect has run. When the content is destroyed before that, for example because later content of an error boundary throws, the element stays observed, and a report still calls the setter. `bind:contentRect` and the other resize observer bindings are not affected.

Minimal reproduction (test `90-formal-pkg-11-bindings-09/defect-destroyed-before-effects`):

```svelte
<svelte:boundary>
	{#if true}<div bind:clientWidth={w}></div>{/if}
	<Throws />
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
```

`Throws` is a component whose template throws. After the mount the `div` is not in the document, and the observer with `{ box: 'border-box' }` still observes it.

- Expected failures: `90-formal-pkg-11-bindings-09/defect-destroyed-before-effects`.
- Evidence: `bind_element_size` (`dom/elements/bindings/size.js`) calls `observe` directly and returns `unsub` from the function of an `effect`, which never runs when the branch is destroyed first; `bind_resize_observer` in the same file registers `teardown(unsub)` at once. Found by the Lean model of package 11-bindings-09.
- Upstream: no issue found. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### `bind:playbackRate` calls its setter again when a signal that the setter read changes {#sec-annex-f-playback-rate-setter-tracked}

Violates [[ref:bind.media.playback-rate]], which allows one assignment after the insertion and then one after each `ratechange` event. The effect that makes the first assignment tracks the signals that the setter reads, so it runs again when one of them changes.

Minimal reproduction (test `90-formal-pkg-11-bindings-09/defect-playback-rate-setter-tracked`):

```svelte
<script>
	let rate = $state(2);
</script>

<video bind:playbackRate={() => rate, (v) => { console.log(rate, v); rate = v; }}></video>
<button onclick={() => (rate = 3)}>3</button>
```

The click calls the setter in the flush, before any `ratechange` event.

- Expected failures: `90-formal-pkg-11-bindings-09/defect-playback-rate-setter-tracked`.
- Evidence: `bind_playback_rate` (`dom/elements/bindings/media.js`) calls `listen` in an `effect`, which calls the setter at once and tracked. sveltejs/svelte#12206 (commit d959d4afb) moved the listener to an effect of its own because it was "reinitialized on each binding change", which it called a bug. `bind_element_size` (`dom/elements/bindings/size.js`) wraps the same call in `untrack`, because "the update could contain reads which should be ignored" (sveltejs/svelte#12091, commit 2ca2979a4). Found by the Lean model of package 11-bindings-09.
- Upstream: no issue found. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

#### The bound option is not selected on the server when a component is rendered again {#sec-annex-f-select-server-rerender}

Violates [[ref:bind.server.select]]. When a component between the options of a `select` with `bind:value` has a component binding, its content is rendered again on the server, and the options after it are not compared with the bound value.

Minimal reproduction (test `11-bindings/select-server-option-in-rerendered-component`; `Option.svelte` renders an `option` and declares `value` with `$bindable()`):

`main.svelte`:

```svelte
<script>
	import Row from './Row.svelte';
	let selected = $state('b');
</script>

<select bind:value={selected}><option value="a">a</option><Row /><option value="b">b</option></select>
```

`Row.svelte`:

```svelte
<script>
	import Option from './Option.svelte';
	let value = $state('c');
</script>

<Option bind:value />
```

- Expected failures: `11-bindings/select-server-option-in-rerendered-component`.
- Evidence: `Renderer.copy` (`internal/server/renderer.js`) does not copy the `local` data that holds the value of the `select`.
- Upstream: reported in sveltejs/svelte#18845 (open); sveltejs/svelte#18846 (open) corrects it.

#### User input before hydration is lost on an input with an action {#sec-annex-f-hydrate-input-action}

Violates [[ref:bind.hydrate.user-input]]. What the user entered before hydration is kept in a bound input, but not if the input also has a `use:` directive: the bound value replaces it.

Minimal reproduction (test `11-bindings/hydrate-user-input-with-action`; `Typist.svelte` changes the server-rendered inputs):

```svelte
<script>
	import Typist from './Typist.svelte';
	let value = $state('');
	let checked = $state(false);
	const noop = () => {};
</script>

<Typist />
<input bind:value use:noop />
<input type="checkbox" bind:checked use:noop />
<output>{value} {checked}</output>
```

- Expected failures: `11-bindings/hydrate-user-input-with-action`.
- Evidence: With an action the binding is initialized in an effect that runs after hydration.
- Upstream: reported in sveltejs/svelte#19096 (open).

#### A write in an event handler does not update a focused input while its binding is pending {#sec-annex-f-focused-merged}

Violates [[ref:bind.value.focused-deferred]], [[ref:bind.value.focused-programmatic]]. In async mode, while the update started by typing into a bound input is pending, an event handler that assigns another value does not change the text of the focused input, because its write joins the batch that the binding created, and the runtime keeps the typed text for changes of that batch.

Minimal reproduction (test `11-bindings/value-focused-cleared-while-pending`):

```svelte
<script>
	let query = $state('');
	const pending = [];

	function find(q) {
		if (q === '') return q;
		return new Promise((resolve) => pending.push(() => resolve(q)));
	}
</script>

<svelte:boundary>
	<p>{await find(query)}</p>
	<input bind:value={query} />
	<button onclick={() => (query = '')}>clear</button>

	{#snippet pending()}
		<p>loading...</p>
	{/snippet}
</svelte:boundary>
```

- Expected failures: `11-bindings/value-focused-cleared-while-pending`, `90-formal-pkg-11-bindings-11/defect-focused-text-other-code`.
- Evidence: The requirements named the batch of the binding and were restated in terms of the write.
- Upstream: reported in sveltejs/svelte#19819 (open); sveltejs/svelte#19820 and sveltejs/svelte#19828 (open) are two proposals.

#### Other code does not change a focused select after the user did in the same batch {#sec-annex-f-focused-select-merged}

Violates [[ref:bind.select.focused-deferred]]. When a handler assigns the bound value of a focused `select` after the `change` listener of the binding did, in the same batch, the selection stays as the user left it. This does not need async mode. It is the defect of [[ref:sec-annex-f-focused-merged]]; an input is corrected after a tick ([[ref:bind.value.resync]]) if both writes are made in one task, a `select` is not.

Minimal reproduction (test `11-bindings/select-focused-written-by-handler`):

```svelte
<script>
	let v = $state('a');
</script>

<select bind:value={v} onchange={() => (v = 'a')}>
	<option>a</option>
	<option>b</option>
</select>
<output>{v}</output>
```

When the user selects `b` with the keyboard, the `select` keeps showing `b`, while `v` is `a`.

- Expected failures: `11-bindings/select-focused-written-by-handler`, `90-formal-pkg-11-bindings-11/defect-focused-select-other-code`.
- Evidence: `bind_select_value` (`dom/elements/bindings/select.js`) skips the update for every change of a batch in which its listener assigned the value. The comment of the condition speaks only of updates that asynchronous work defers. Without the focus the select shows the value of the handler. Found by the Lean model of package 11-bindings-11.
- Upstream: sveltejs/svelte#19819 (open) reports the defect for inputs; no issue found for `select`. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### A binding is set up before the attributes when only these wait for an async step {#sec-annex-f-binding-before-blocked-attributes}

Violates [[ref:bind.runtime.after-attributes]], [[ref:bind.runtime.spread]]. In async mode, when a spread attribute reads a variable that a step of the instance script declares, or contains an `await`, and the binding of the same element does not, the binding is set up first. The spread attribute is then applied over the bound value.

Minimal reproduction (test `11-bindings/after-attributes-of-async-step`):

```svelte
<script>
	let v = $state('bound');
	const s = await Promise.resolve({ value: 'spread', title: 't' });
</script>

<input {...s} bind:value={v} />
```

The input shows `spread`, while `v` is `bound`.

- Expected failures: `11-bindings/after-attributes-of-async-step`, `90-formal-pkg-11-bindings-11/defect-attributes-after-step`.
- Evidence: Without the `await` the input shows `bound`, in any order of the spread attribute and the directive. The effect of the attributes waits for the step, and the binding, which reads nothing of the step, does not wait for that effect. Found by the Lean model of package 11-bindings-11.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

#### Setters of some bindings are called inside the reaction that dispatches the event {#sec-annex-f-binding-setter-tracked}

Violates [[ref:bind.runtime.set-untracked]]. When an effect dispatches an event, the setters of `bind:open`, `bind:indeterminate`, `bind:textContent`, `bind:innerHTML`, `bind:volume` and `bind:muted` run with the effect as active reaction. `$effect.tracking()` is true, and the signals that the setter reads become dependencies of the effect. `bind:value`, `bind:checked`, `bind:group` and `bind:files` are not affected.

Minimal reproduction (test `11-bindings/set-untracked-open`):

```svelte
<script>
	let el;
	let count = $state(0);

	$effect(() => {
		console.log('effect');
		el.dispatchEvent(new window.Event('toggle'));
	});

	const set = () => console.log($effect.tracking(), count);
</script>

<details bind:this={el} bind:open={() => true, set}></details>
<button onclick={() => count++}>count</button>
```

The setter logs `true`, and each click runs the effect again.

- Expected failures: `11-bindings/set-untracked-open`, `11-bindings/set-untracked-content`, `11-bindings/set-untracked-media`, `90-formal-pkg-11-bindings-11/defect-setter-tracked`.
- Evidence: `bind_property` and `bind_content_editable` (`dom/elements/bindings/universal.js`) and `listen` (`dom/elements/bindings/shared.js`) add the handler as it is, so the other bindings that use them (`bind:focused`, the other bindings of media elements and those of the natural size of images) are affected too (from reading). `listen_to_event_and_reset_event` calls it in `without_reactive_context`, and sveltejs/svelte#18921 did the same for `bind:activeElement`. Found by the Lean model of package 11-bindings-11.
- Upstream: no issue found. The tests fail in the same way on main at commit b7d22d3f1 (after svelte 5.61.1).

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

- Expected failures: `12-events/attach-after-bindings-non-delegated`, `11-bindings/handler-order-non-delegated`, `11-bindings/handler-order-non-delegated-spread`, `90-formal-pkg-11-bindings-11/defect-handler-order`.
- Evidence: The documentation says that event attributes fire after events from bindings. sveltejs/svelte#11230 was to make this hold by attaching the listeners in an effect; the review of sveltejs/svelte#14387 accepted the limitation for non-delegated events without spread, to be revisited if it causes problems. In 5.59.2 the handler also runs first when the element has a spread attribute, and when the handler comes from the spread object.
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

#### Falsy exceptions of handler expressions are dropped in development mode {#sec-annex-f-handler-expression-falsy}

Violates [[ref:event.handler.dev-warning]]. In development mode, a falsy value thrown by the evaluation of a handler expression is not rethrown. The warning `event_handler_invalid` is emitted only if the expression is a call or has another side effect. In production the value is reported.

Minimal reproduction (test `12-events/dev-warning-falsy-exception`):

```svelte
<script>
	const fail = (x) => {
		throw x;
	};
	const o = {
		get h() {
			throw 0;
		}
	};
</script>

<p onping={fail(0)}></p>
<i onping={o.h}></i>
```

- Expected failures: `12-events/dev-warning-falsy-exception`.
- Evidence: `apply` (`dom/elements/events.js`) keeps the exception in a variable and tests its truthiness, both for the warning and before it throws. It was introduced for the warning by sveltejs/svelte#12818 (commit c51dfcfc0), which was to rethrow the exception. [[ref:sec-annex-f-delegate-falsy]] is the same mistake in another function. The code is unchanged in svelte 5.61.1.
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

#### Arrow functions nested in a handler expression get the element as `this` {#sec-annex-f-nested-arrow-this}

Violates [[ref:event.handler.arrow-lexical]]. When the handler expression is neither a function nor an expression with a call, an arrow function in it sees the element as `this`, in production and in development mode, instead of the lexical `this` of the component.

Minimal reproduction (test `12-events/handler-arrow-lexical-nested-prod`):

```svelte
<p onping={true ? () => console.log(this === undefined) : null}></p>
```

- Expected failures: `12-events/handler-arrow-lexical-nested-prod [client]`, `12-events/handler-arrow-lexical-nested-prod [hydrate]`, `12-events/handler-arrow-lexical-nested-dev [client]`, `12-events/handler-arrow-lexical-nested-dev [hydrate]`.
- Evidence: The compiler puts the expression in a generated `function (...$$args) { expression?.apply(this, $$args) }` (`build_event_handler`, `visitors/shared/events.js`), in dev mode in `() => expression` inside such a function, so the arrow function is created where `this` is the element. The reference is not consistent with itself: an arrow function that is the handler expression keeps the lexical `this` in production, and an expression with a call (`onping={id(() => ...)}`) is evaluated in a derived outside the wrapper and gives `undefined`. [[ref:sec-annex-f-arrow-this]] is another cause. The code is unchanged in svelte 5.61.1.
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

#### The listeners of a media element with spread attributes are not removed {#sec-annex-f-teardown-media-spread}

Violates [[ref:event.attach.teardown-media]]. When a media element has spread attributes, or is created by `svelte:element`, the managed listeners of its event attributes stay when the element is destroyed. An event dispatched on the element afterwards calls the handlers.

Minimal reproduction (test `12-events/teardown-media-spread`):

```svelte
<script>
	let show = $state(true);
	let late = $state({ onplay: null });
	export function update() {
		late = { onplay: () => console.log('late') };
	}
	export function hide() {
		show = false;
	}
</script>

{#if show}
	<video onplay={() => console.log('plain')}></video>
	<video {...{ onplay: () => console.log('spread') }}></video>
	<video {...late}></video>
	<svelte:element this={'video'} onplay={() => console.log('dynamic')}></svelte:element>
{/if}
```

- Expected failures: `12-events/teardown-media-spread`, and the generated tests `90-formal-pkg-12-events-08/defect-spread-teardown` and `90-formal-pkg-12-events-08/defect-dynamic-teardown`.
- Evidence: sveltejs/svelte#16005 (commit 94a2bca0e) removes the listeners of media elements because a browser can still dispatch events such as `canplay` on a removed element, which does not depend on how the attribute is written. `event` (`dom/elements/events.js`) registers the teardown function, but `set_attributes` (`dom/elements/attributes.js`) calls `create_event` directly, which does not.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### Delayed listeners are lost after a `flushSync` callback that throws {#sec-annex-f-pointer-flush-sync-throws}

Violates [[ref:event.managed.pointer-timing]]. A managed listener for a `pointer`, `touch` or `wheel` event type that is requested in the callback of `flushSync` is not added at the next microtask checkpoint when the callback throws. Listeners of these types that are requested afterwards are not added either, until a later Flush.

Minimal reproduction (test `12-events/pointer-listener-after-failed-flush-sync`):

```svelte
<script>
	import { flushSync } from 'svelte';
	import { on } from 'svelte/events';

	const node = document.createElement('div');
	export const get = () => node;

	export function first() {
		flushSync(() => {
			on(node, 'wheel', () => console.log('first'));
			throw new Error('expected');
		});
	}
	export function second() {
		on(node, 'wheel', () => console.log('second'));
	}
</script>
```

- Expected failures: `12-events/pointer-listener-after-failed-flush-sync`.
- Evidence: `queue_micro_task` (`dom/task.js`) schedules no microtask while `is_flushing_sync` is true, and schedules one later only when its queue is empty. An exception in the callback of `flushSync` skips `flush_tasks`, so the queue stays non-empty and nothing is scheduled. The related defect [[ref:sec-annex-f-flushsync-throws]] is about the batch and needs a write in the callback.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### Handler expressions of `select` and `option` elements are evaluated on the server {#sec-annex-f-event-select-server}

Violates [[ref:event.server.omitted]]. Server rendering evaluates the handler expressions of the event attributes of every `option` element, and of a `select` element with a `value` or `defaultValue` attribute, `bind:value` or a spread attribute. The values are not serialized, but an expression with side effects runs, and one that throws makes `render` fail.

Minimal reproduction (test `12-events/server-omits-event-attributes-select-option`):

```svelte
<script>
	let value = $state('a');
	function make(name) {
		console.log('evaluated', name);
		return () => {};
	}
</script>

<select value="a" onchange={make('select value')}><option value="a" onclick={make('option')}>A</option></select>
<select bind:value onchange={make('select bind:value')} onping={make('ping')}><option>a</option></select>
<select {...{ title: 't' }} onchange={make('select spread')}><option {...{ title: 'o' }} onclick={make('option spread')}>a</option></select>
```

- Expected failures: `12-events/server-omits-event-attributes-select-option`, `90-formal-pkg-12-events-07/defect-select`, `90-formal-pkg-12-events-07/defect-option`.
- Evidence: `prepare_element_spread_object` (server `visitors/shared/element.js`, sveltejs/svelte#16821, commit ac7e16002) passes every attribute of these elements on to the object that `$$renderer.select` and `$$renderer.option` get. `build_element_attributes`, which serves all other elements, leaves event attributes out ("omit event handlers except for special cases"). [[ref:sec-annex-f-select-omitted]] is the same omission for bindings. With event attributes skipped in `prepare_element_spread_object`, the tests pass and no other hand-written test of chapters 12 to 14, 16 and 17 changes. Found by the Lean model of package 12-events-07.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

### Transitions {#sec-annex-f-chapter-13-transitions}

#### `svelte:element` enables intros during mount, hydration and the replacement of an element {#sec-annex-f-intro}

Violates [[ref:transition.intro.mount-option]], [[ref:transition.intro.hydrate-option]], [[ref:transition.svelte-element.replace]]. After a `svelte:element`, intros of the template play although `intro` is false. For the same reason, when a `svelte:element` replaces its element and its content has another `svelte:element`, the intros of the elements directly in the content play.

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

- Expected failures: `13-transitions/intro-svelte-element-hydrate`, `13-transitions/intro-svelte-element-mount-false [client]`, `13-transitions/intro-svelte-element-mount-false [hydrate]`, `13-transitions/svelte-element-replace-nested [client]`, `13-transitions/svelte-element-replace-nested [hydrate]`.
- Evidence: `intro: false` is documented for mount and hydrate (sveltejs/svelte#10798, sveltejs/svelte#11280, sveltejs/svelte#12351); sveltejs/svelte#16977 is related. The block of `svelte:element` (`dom/blocks/svelte-element.js`) disables intros when it re-runs ("if we're re-running the effect, disable intros"), but it sets `should_intro` to true after it has created its content instead of restoring the previous value, so the inner element enables the intros of the outer one. With `<b></b>` in place of the inner `svelte:element`, no intro plays. Unchanged in svelte 5.61.1.
- Upstream: sveltejs/svelte#15887 (open).

#### Errors of outro functions are not passed to the boundary {#sec-annex-f-outro-error}

Violates [[ref:transition.fn.error]]. An exception thrown by the function of an outro is not handled by the error boundary around the block when the block is updated in async mode, or by the write of an effect.

Minimal reproduction (test `08-async/outro-error-handled-by-boundary`):

```svelte
<script>
	let show = $state(true);

	function broken() {
		throw new Error('outro failed');
	}
</script>

<button onclick={() => (show = false)}>hide</button>

<svelte:boundary>
	{#if show}<p out:broken>content</p>{/if}
	{#snippet failed(error)}<i>{error.message}</i>{/snippet}
</svelte:boundary>
```

- Expected failures: `08-async/outro-error-handled-by-boundary`, `13-transitions/outro-error-after-effect-write`.
- Evidence: The outros start in the commit of the branch (`#commit` in `dom/blocks/branches.js`), outside the update of the block.
- Upstream: reported in sveltejs/svelte#19779 (open); sveltejs/svelte#19784 (open) corrects it.

#### Local intros of a nested static block play when the content is selected again {#sec-annex-f-resume-static-block}

Violates [[ref:transition.outro.resume]], [[ref:transition.intro.local]]. When content is selected again during its outro, the local intros of the elements in a nested block whose expression never changes play, although these elements are not directly in the content. With a nested block whose expression depends on state they do not play.

Minimal reproduction (test `13-transitions/resume-local-nested-if-static`):

```svelte
<script>
	let show = $state(true);
	let on = true;
	let changing = $state(true);

	const long = () => ({ duration: 100 });

	function log(node, name) {
		console.log(name);
		return { duration: 100 };
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>
<button onclick={() => (changing = !changing)}>nested</button>

{#if show}
	<p out:long in:log={'direct'}>a</p>
	{#if on}
		<i in:log={'static'}>b</i>
	{/if}
	{#if changing}
		<b in:log={'changing'}>c</b>
	{/if}
{/if}
```

After two clicks on the first button, `static` is logged as well as `direct`.

- Expected failures: `13-transitions/resume-local-nested-if-static [client]`, `13-transitions/resume-local-nested-if-static [hydrate]`.
- Evidence: A block effect without dependencies is removed from the effect tree, which leaves its branch. sveltejs/svelte#17018 (commit cd3a11edf, issue sveltejs/svelte#16826) corrected `pause_children` (`reactivity/effects.js`) for this case, so that the outros of such elements do not play, but `resume_children` still treats every branch as transparent. The test in `resume_children` is unchanged in svelte 5.61.1.
- Upstream: no issue found.

#### Blocks that wait for a promise ignore the intro option {#sec-annex-f-intro-async-block}

Violates [[ref:transition.intro.async]]. When the expression of a block waits for a promise (`{#if await p}`, `{#key await p}`, `{#each await p as x}`, or a block whose expression depends on a top-level `await` of the script), the global intros of its initial content play although the option of `mount` or `hydrate` is false.

Minimal reproduction (reduced from the test `90-formal-pkg-13-transitions-08/defect-async-if`), compiled with `experimental.async` and mounted with `intro: false`:

```svelte
<script>
	let { p } = $props();
	function t() {
		console.log('intro');
		return { duration: 50 };
	}
</script>

{#if await p}<p in:t|global>x</p>{/if}
```

`intro` is logged when `p` has settled.

- Expected failures: `90-formal-pkg-13-transitions-08/defect-async-each [client]`, `90-formal-pkg-13-transitions-08/defect-async-each [hydrate]`, `90-formal-pkg-13-transitions-08/defect-async-if [client]`, `90-formal-pkg-13-transitions-08/defect-async-if [hydrate]`, `90-formal-pkg-13-transitions-08/defect-async-key [client]`, `90-formal-pkg-13-transitions-08/defect-async-key [hydrate]`.
- Evidence: Elements next to the block, whose component waits for the same promise, play no intro, and neither does the content of blocks whose expressions do not wait (`13-transitions/intro-async-mount-option`, `90-formal-pkg-13-transitions-08/async-template`). The block is created when the promise has settled; `should_intro` (`internal/client/render.js`) is false only until `mount` returns, and the comment on it says that it is false during hydration. That the option is meant to apply here is inferred from the documentation of `mount` and `hydrate`. Found by the Lean model of package 13-transitions-08.
- Upstream: no issue searched for; the assignment of `should_intro` in `render.js` is the same on main at commit b7d22d3f1.

#### A run that a waiting reversal replaces is not stopped {#sec-annex-f-stop-waiting-reversal}

Violates [[ref:transition.stop]]. When a transition is reversed twice within its delay, the first run still plays, and the manager of the element holds only the two runs that wait. When the content is then destroyed without waiting, the first run goes on: its styles stay on the element, `tick` is called on every frame, and once more at its end.

Minimal reproduction (test `13-transitions/stop-waiting-reversals`):

```svelte
<script>
	let outer = $state(true);
	let inner = $state(false);

	function t() {
		return { delay: 100, duration: 1000, css: (t) => `opacity: ${t}`, tick: (t) => console.log('tick', t) };
	}
</script>

<button onclick={() => (outer = !outer)}>outer</button>
<button onclick={() => (inner = !inner)}>inner</button>

{#if outer}
	{#if inner}
		<p transition:t onintroend={() => console.log('introend')} onoutroend={() => console.log('outroend')}></p>
	{/if}
{/if}
```

Click `inner` at 0, `inner` again at 200 and at 210, and `outer` at 220. The paragraph is removed, but `tick` is called on the next frames, and with 1 at 1100.

- Expected failures: `13-transitions/stop-waiting-reversals [client]`, `13-transitions/stop-waiting-reversals [hydrate]`, `13-transitions/stop-waiting-reversals-several [client]`, `13-transitions/stop-waiting-reversals-several [hydrate]`, `90-formal-pkg-13-transitions-11/defect-replaced [client]`, `90-formal-pkg-13-transitions-11/defect-replaced-outro [client]`, `90-formal-pkg-13-transitions-11/defect-unmount [client]`.
- Evidence: `stop` in `dom/elements/transitions.js` aborts `intro` and `outro`. An animation aborts its counterpart only when it starts, so the counterpart of a waiting animation that is aborted is never aborted, and nothing refers to it any more. When `stop` aborts every animation that the manager has created, the tests pass and no other hand-written test of chapters 12 to 14, 16 and 17 changes. Found by the Lean model of package 13-transitions-07.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

### Element directives {#sec-annex-f-chapter-14-element-directives}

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
- Upstream: strings are corrected by sveltejs/svelte#19791 (issue sveltejs/svelte#19790), commit 3edb6cec5, after svelte 5.61.1; `style-comment-in-url` and `14-element-directives/style-precedence-comment-in-string` still fail.

#### A custom property is removed when its directive changes to an empty object {#sec-annex-f-style-empty-object}

Violates [[ref:style.set]], [[ref:style.update]]. When the value of a `style:` directive for a custom property changes to an object whose String is empty, such as an empty array, the property is removed. On mount and in server rendering the same value sets the property to the empty value.

Minimal reproduction (test `14-element-directives/style-empty-object-update`):

```svelte
<script>
	let v = $state.raw(['q']);
	let w = $state.raw([]);
</script>

<button onclick={() => { v = []; w = ''; }}>empty</button>
<p style:--x={v}></p>
<p style:--x={w}></p>
```

- Expected failures: `14-element-directives/style-empty-object-update [client]`, `14-element-directives/style-empty-object-update [hydrate]`.
- Evidence: `update_styles` (`dom/elements/style.js`) calls `setProperty` with the value, which removes the property when its String is empty ([CSSOM](https://drafts.csswg.org/cssom/#dom-cssstyledeclaration-setproperty)), while `append_styles` (`shared/attributes.js`) skips only `undefined`, `null` and the empty String. Both are from sveltejs/svelte#15418. Reproduced in jsdom, not in a browser.
- Upstream: no issue found.

#### Directive and component names are resolved before a later binding is declared {#sec-annex-f-directive-name-scope}

Violates [[ref:use.name.scope]], [[ref:style.shorthand]], [[ref:state.warn.non-reactive-update]], [[ref:legacy.props.unused]]. The name of a `use:` or transition directive, of a `style:` shorthand or of a component element is credited to an outer binding when the binding that shadows it is declared later in the scope analysis: the value of a `{:then}` or `{:catch}` branch, or a `{@const}` tag or a snippet that follows the element in its fragment. The compiler then emits `non_reactive_update` for an outer variable that the template does not use, and omits `export_let_unused` for a shadowed prop. Only wrong warnings were observed; the generated code uses the right binding.

Minimal reproduction (test `14-element-directives/use-name-scope-await-value-legacy`):

```svelte
<script>
	export let act;
	const p = Promise.resolve((node) => console.log(node.nodeName));
</script>

{#await p then act}<p use:act></p>{/await}
```

No warning is emitted; the expected warning is `export_let_unused`, which is emitted when the paragraph contains `{act}` instead, and for `{#each list as act}<p use:act></p>{/each}` (test `14-element-directives/use-name-scope-each-legacy`, which passes).

- Expected failures: `13-transitions/name-scope-await-value`, `14-element-directives/style-shorthand-scope-await-value`, `14-element-directives/use-name-scope-await-value`, `14-element-directives/use-name-scope-await-value-legacy`, `14-element-directives/use-name-scope-const-tag-after`, `15-components/name-scope-await-value`.
- Evidence: `create_scopes` (`phases/scope.js`) collects the references of `Identifier` nodes and resolves them after the walk, but `SvelteDirective`, `StyleDirective` and `Component` call `scope.reference` during the walk, and `AwaitBlock` declares its value after it has visited the branch. An each block context, which is declared before its content is visited, works, and so do a `class:` shorthand and an expression at the same place. References of directives were added in sveltejs/svelte#10481 (commit 3f75ea64c, store names) and sveltejs/svelte#10576 (commit d6e0fbd8b), those of the `style:` shorthand in sveltejs/svelte#12392 (commit 1d76ccf28); the order in `AwaitBlock` from the first version, kept by sveltejs/svelte#10849 (commit 86c57f96d), which corrected references credited to the wrong scope in await blocks. A wrong `export_let_unused` for the prop in `<svelte:component this={Component} />`, also caused by the collection of references, was reported as a bug and closed (sveltejs/svelte#13148).
- Upstream: no issue found. The warnings are the same on main at commit b7d22d3f1.

#### A falsy `class` value of a merged object is dropped {#sec-annex-f-class-falsy}

Violates [[ref:class.spread]], [[ref:class.svelte-element]], [[ref:attr.class.falsy-primitive]]. On an element with spread attributes, and on a `svelte:element`, a `class` value such as `0` or `false` disappears on the client when the element has a `class:` directive or a scoping class.

Minimal reproduction (test `14-element-directives/class-spread-falsy-primitive`):

```svelte
<p class={0} class:x={true}></p>
<p {...{ class: 0 }}></p>
<p {...{ class: 0 }} class:x={true}></p>
<p {...{ class: false }} class:x={false}></p>
```

The last two elements have the class `x` and no class; the expected classes are `0 x` and `false`.

- Expected failures: `14-element-directives/class-spread-falsy-primitive [client]`, `14-element-directives/class-spread-falsy-primitive [hydrate]`, `14-element-directives/class-spread-falsy-scoped [client]`, `14-element-directives/class-spread-falsy-scoped [hydrate]`, `14-element-directives/class-svelte-element-falsy-primitive [client]`, `14-element-directives/class-svelte-element-falsy-primitive [hydrate]`.
- Evidence: `set_attributes` (`dom/elements/attributes.js`) sets a falsy `class` to null when there is a scoping class or a directive. The comment says "force call to set_class()": the assignment (sveltejs/svelte#15352, commit d4360af75) is meant for a missing `class`. The value is kept in server rendering, without a spread attribute, and without a directive and a scoping class; the documentation says that falsy values other than `undefined` and `null` are stringified. Unchanged in svelte 5.61.1.
- Upstream: no issue found.

#### A quoted `class` object of a `svelte:element` differs between server and client {#sec-annex-f-class-quoted-dynamic}

Violates [[ref:attr.class.server]], [[ref:class.svelte-element]], [[ref:class.server]]. For an array or object in a quoted `class` value of a `svelte:element`, server rendering outputs the value converted to a String, while the client, also during hydration, applies the converted class names.

Minimal reproduction (test `14-element-directives/class-quoted-svelte-element`):

```svelte
<script>
	const list = ['a', 'b'];
</script>

<svelte:element this={'p'} class="{list}" class:x={true}></svelte:element>
<svelte:element this={'p'} class="{list}"></svelte:element>
```

The server gives the classes `a,b x` and `a,b`; the client gives `a b x` and `a b`.

- Expected failures: `14-element-directives/class-quoted-svelte-element [server]`.
- Evidence: The client applies the attributes of a `svelte:element` as with a spread attribute (`SvelteElement.js`), and `set_attributes` converts every `class` object. Server rendering treats the element as a regular element without a spread attribute, where only an unquoted value is converted (`needs_clsx`, sveltejs/svelte#14714, commit 015210a1a). With a spread attribute both sides convert the value. Unchanged in svelte 5.61.1. That the two sides differ is the defect; which of the two results is intended is not documented.
- Upstream: no issue found.

#### A new attachment is called after the cleanup of the previous one destroyed the element {#sec-annex-f-attach-after-cleanup-throw}

Violates [[ref:attach.change]], [[ref:attach.cleanup]], [[ref:attach.key.update]]. When the attachment expression changes and the cleanup of the previous attachment throws, an error boundary handles the exception and destroys the element. The new attachment is still called, with an element that is not in the document, and the function that it returns is never called. If the new value is not callable, the resulting `TypeError` propagates out of the flush, and the boundary loses the exception that it was handling: `onerror` is not called and the `failed` snippet is not rendered.

Minimal reproduction (test `14-element-directives/attach-change-cleanup-throws`):

```svelte
<script>
	let n = $state(0);

	const first = () => {
		console.log('first');
		return () => {
			console.log('cleanup first');
			throw new Error('boom');
		};
	};
	const second = (node) => {
		console.log('second', node.isConnected);
		return () => console.log('cleanup second');
	};
</script>

<button onclick={() => n++}>change</button>
<svelte:boundary onerror={(e) => console.log('onerror', e.message)}>
	<p {@attach n === 0 ? first : second}>content</p>
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
```

After a click, `second false` is logged between `cleanup first` and `onerror boom`.

- Expected failures: `14-element-directives/attach-change-cleanup-throws [client]`, `14-element-directives/attach-change-cleanup-throws [hydrate]`, `14-element-directives/attach-change-cleanup-throws-not-callable [client]`, `14-element-directives/attach-change-cleanup-throws-not-callable [hydrate]`, `14-element-directives/attach-key-update-cleanup-throws [client]`, `14-element-directives/attach-key-update-cleanup-throws [hydrate]`, `90-formal-pkg-14-element-directives-07/defect-cleanup-replaced`.
- Evidence: `attach` (`dom/elements/attachments.js`) and `attribute_effect` (`dom/elements/attributes.js`) create the new effect after `destroy_effect` without checking whether their own effect has been destroyed in the meantime. The effect is created in a destroyed parent, so nothing destroys it later; its exception finds only the destroyed branch of the boundary ([[ref:sec-annex-f-teardown-throw-in-handling]]). With the check, the tests pass and no other hand-written test of chapters 12 to 14, 16 and 17 changes. Found by the Lean model of package 14-element-directives-07.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### A spread attachment that comes back is not applied again {#sec-annex-f-attach-key-returns}

Violates [[ref:attach.key.update]], [[ref:attach.key]]. When a property under an attachment key disappears from the merged object, the attachment is cleaned up; when the property comes back with the same value, the attachment is not applied again.

Minimal reproduction (reduced from the test `90-formal-pkg-14-element-directives-08/defect-key-returns`):

```svelte
<script>
	import { createAttachmentKey } from 'svelte/attachments';
	const key = createAttachmentKey();
	const attachment = () => {
		console.log('attach');
		return () => console.log('cleanup');
	};
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<p {...on ? { [key]: attachment } : {}}>content</p>
```

After two clicks, `attach`, `cleanup` is logged; a second `attach` is expected.

- Expected failures: `90-formal-pkg-14-element-directives-08/defect-key-returns [client]`.
- Evidence: `attribute_effect` (`dom/elements/attributes.js`) keeps one object as the previous merged object. `set_attributes` sets String keys that are missing in the next object to null, but Symbol keys keep their old values, so the comparison with the previous value finds no change when the value comes back, although its effect has been destroyed. Found by the Lean model of package 14-element-directives-08.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### The `important` modifier is lost on the server next to a spread attribute {#sec-annex-f-style-important-spread}

Violates [[ref:style.important]], [[ref:style.server]], [[ref:style.spread]]. On an element with a spread attribute, the server output of a `style:` directive with the `important` modifier has no `!important`. The client sets the priority, also on hydration; without a spread attribute the server output has it.

Minimal reproduction (test `14-element-directives/style-important-spread`):

```svelte
<script>
	const rest = { title: 'a' };
</script>

<p {...rest} style:color|important={'red'} style:width={'1px'}></p>
```

The server gives `color: red`; expected is `color: red !important`.

- Expected failures: `14-element-directives/style-important-spread [server]`.
- Evidence: `prepare_element_spread` (`3-transform/server/visitors/shared/element.js`) puts all `style:` directives into one object, while `build_attr_style` in the same file separates the important ones, as `to_style` expects. Found by the Lean model of package 14-element-directives-10.
- Upstream: sveltejs/svelte#19796 (open) uses the same function for both and names `!important` in its description. The code is unchanged in this respect on main at commit b7d22d3f1.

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

#### `onDestroy` callbacks of discarded content are not called on the server {#sec-annex-f-ondestroy-server-boundary}

Violates [[ref:lifecycle.ondestroy.server]]. When a boundary renders its `failed` snippet on the server, the `onDestroy` callbacks of the components in the discarded content are not called.

Minimal reproduction (test `15-components/ondestroy-server-failed-boundary`; `Child.svelte` registers an `onDestroy` callback and throws if `fail` is set):

```svelte
<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	<Child name="sibling" />
	<Child name="thrower" fail />
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
<Child name="outside" />
```

- Expected failures: `15-components/ondestroy-server-failed-boundary`.
- Evidence: The callbacks are discarded with the output. sveltejs/svelte#18585 discusses the topic.
- Upstream: reported in sveltejs/svelte#18975 (open); sveltejs/svelte#19699 (open) corrects it.

#### `onDestroy` callbacks are lost when a binding renders the template again {#sec-annex-f-ondestroy-server-rerender}

Violates [[ref:lifecycle.ondestroy.server]]. When a child assigns a bound prop during server rendering, the template of the parent is rendered again. The `onDestroy` callbacks registered by the first rendering are not all called.

Minimal reproduction (test `15-components/ondestroy-server-binding-rerender`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
	let value = $state();
</script>

<Child bind:value />
<p>{value}</p>
```

`Child.svelte`:

```svelte
<script>
	import { onDestroy } from 'svelte';
	let { value = $bindable() } = $props();
	value = 'set';
	console.log('create');
	onDestroy(() => console.log('destroy'));
</script>
```

- Expected failures: `15-components/ondestroy-server-binding-rerender`.
- Evidence: The script of the child ran twice, so its cleanup is needed twice.
- Upstream: reported in sveltejs/svelte#19016 (open); sveltejs/svelte#19017 (open) corrects it.

#### Props and `class:` directives named `__proto__` have no effect {#sec-annex-f-proto-name}

Violates [[ref:component.props.names]], [[ref:component.props.order]], [[ref:class.name.verbatim]], [[ref:class.truthy]]. An attribute named `__proto__` of a component element is not passed as a prop, and a `class:__proto__` directive neither adds nor removes the class, on the client and on the server.

Minimal reproduction (test `15-components/props-name-proto`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child id="a" __proto__="b" />
<Child {...{ id: 'a' }} __proto__="b" />
```

`Child.svelte`:

```svelte
<script>
	let props = $props();
</script>

<p>{Object.keys(props).join()}|{String(props.__proto__)}</p>
```

The component shows `id|[object Object]`; the expected text is `id,__proto__|b`.

- Expected failures: `15-components/props-name-proto`, `14-element-directives/class-name-proto`.
- Evidence: The compiler writes both as `__proto__: value` in an object literal, which sets the prototype of the object ([ECMA-262](https://tc39.es/ecma262/#sec-__proto__-property-names-in-object-initializers)). The same confusion in `$state.snapshot` was corrected as a bug (sveltejs/svelte#19739, [[ref:sec-annex-f-snapshot-proto]]). Unchanged in svelte 5.61.1.
- Upstream: sveltejs/svelte#19302 (open) makes such keys computed in all generated object literals.

#### Deriveds use the context of their reader on the server {#sec-annex-f-derived-context-server}

Violates [[ref:context.in-reaction]]. During server rendering a derived is evaluated by its first read with the component context of the component that reads it, not with that of the component that declares it, so `getContext` in the derived can return another value than on the client.

Minimal reproduction (test `15-components/context-derived-read-by-child`):

`main.svelte`:

```svelte
<script>
	import { getContext, setContext } from 'svelte';
	import C from './C.svelte';
	setContext('a', 'outer');
	const d = $derived(getContext('a'));
</script>

<C get={() => d} />
```

`C.svelte`:

```svelte
<script>
	import { setContext } from 'svelte';
	let { get } = $props();
	setContext('a', 'inner');
</script>

<p>{get()}</p>
```

The client renders `<p>outer</p>`, the server `<p>inner</p>`.

- Expected failures: `15-components/context-derived-read-by-child [server]`.
- Evidence: `derived` (`internal/server/index.js`) calls the function lazily (`once(fn)`) and does not restore `ssr_context`. The client stores the component context in the derived and restores it when the derived is evaluated.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### `setContext` in a derived does not throw on the server {#sec-annex-f-set-context-derived-server}

Violates [[ref:context.set.after-init]]. In experimental async mode, `setContext` called by a derived throws `set_context_after_init` on the client. During server rendering, a derived that is evaluated during the initialization sets the entry instead, so the server and the client render different text.

Minimal reproduction (test `15-components/context-set-in-derived-async-server`, compiled with `experimental: { async: true }`):

```svelte
<script>
	import { getContext, setContext } from 'svelte';
	setContext('a', 'first');
	const d = $derived.by(() => {
		try {
			setContext('a', 'second');
			return 'no error';
		} catch {
			return 'error';
		}
	});
	const result = d;
</script>

<p>{result} {getContext('a')}</p>
```

The client renders `<p>error first</p>`, the server `<p>no error second</p>`.

- Expected failures: `15-components/context-set-in-derived-async-server [server]`.
- Evidence: `setContext` (`internal/server/context.js`) only checks whether the instance script has continued after an `await` (`ssr_context.i`), while the client also checks that no reaction is running (`internal/client/context.js`).
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### Lifecycle callbacks registered by the template of a legacy component are lost {#sec-annex-f-lifecycle-template-legacy}

Violates [[ref:lifecycle.during-init]]. In a legacy component whose instance script registers no lifecycle callback, a callback that `onMount` or `onDestroy` registers while the template is created is never called, and there is no error.

Minimal reproduction (test `15-components/lifecycle-in-template-legacy`, compiled with `runes: false`):

```svelte
<script>
	import { onMount, onDestroy } from 'svelte';
	export let n = 0;
	function register() {
		onMount(() => {
			console.log('mount');
			return () => console.log('cleanup');
		});
		onDestroy(() => console.log('destroy'));
		return n;
	}
</script>

<p>{register()}</p>
```

- Expected failures: `15-components/lifecycle-in-template-legacy`.
- Evidence: `init` (`dom/legacy/lifecycle.js`) runs between the instance script and the template, and returns early when no callback is registered yet. The reference is not consistent with itself: the callback is called in runes mode, and in a legacy component whose script registers another callback (tests `15-components/lifecycle-in-template-runes` and `15-components/lifecycle-in-template-legacy-script-callback`). Svelte 4 created the template before it collected the `onMount` callbacks, with the component still current (`init` and `mount_component` of 4.2.9, read and not run).
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### The name of a dynamic component is evaluated twice on the server {#sec-annex-f-dynamic-component-server-twice}

Violates [[ref:component.dynamic.server]]. During server rendering, the component name expression of a dynamic component element is evaluated twice if its value is not nullish: once to test the value and once for the call. A side effect of a getter happens twice, and if the two values differ, the second one is called without a test. The client evaluates the expression once.

Minimal reproduction (test `15-components/dynamic-server-once`; the server logs `eval` twice):

`main.svelte`:

```svelte
<script>
	import { o as object } from './o.svelte.js';
	let o = $state.raw(object);
</script>

<o.C />
```

`o.svelte.js`:

```js
import A from './A.svelte';

export const o = {
	get C() {
		console.log('eval');
		return A;
	}
};
```

- Expected failures: `15-components/dynamic-server-once`, `90-formal-pkg-15-components-11/defect-server-dynamic-once [server]`.
- Evidence: `build_inline_component` (`3-transform/server/visitors/shared/component.js`) emits `if (expression) { ... expression($$renderer, props) ... }` since sveltejs/svelte#17737 (commit 9f48e7620), which is about hydration; before it, the expression was called with `?.` and evaluated once. Found by the Lean model of package 15-components-11.
- Upstream: no issue found. The file is unchanged on main at commit b7d22d3f1.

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

#### The `pending` attribute of a boundary is evaluated twice on the server {#sec-annex-f-boundary-pending-twice}

Violates [[ref:ssr.single-pass]]. When the compiler cannot tell that the value of a `pending` attribute is defined, server rendering evaluates the expression twice if its value is truthy: once to test it and once for the call. Side effects happen twice, and if the second value is nullish, the call throws.

Minimal reproduction (test `16-special-elements/boundary-server-pending-evaluated-once`; the server logs `pending` twice):

```svelte
<script>
	function pick(snippet) {
		console.log('pending');
		return snippet;
	}
</script>

{#snippet loading()}<p>loading</p>{/snippet}

<svelte:boundary pending={pick(loading)}><p>content</p></svelte:boundary>
```

- Expected failures: `16-special-elements/boundary-server-pending-evaluated-once`.
- Evidence: `SvelteBoundary.js` of the server transform emits `if (expression) { expression($$renderer) }` since sveltejs/svelte#16855 (commit 499973454), which added the test for a nullish value; before it, the expression was evaluated once. [[ref:sec-annex-f-dynamic-component-server-twice]] is the same mistake for components.
- Upstream: no issue found. The output is the same on main at commit b7d22d3f1 (svelte 5.61.1). sveltejs/svelte#19744 (open) changes the same code for quoted attributes.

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

- Expected failures: `16-special-elements/boundary-reset-after-onerror-throws`, `90-formal-pkg-16-special-elements-13/reset-after-onerror-throws`.
- Evidence: The flag (sveltejs/svelte#16171) describes calls made during `onerror`; it is not cleared on a throw.
- Upstream: no issue found.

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

#### A `svelte:head` inside `svelte:head` content breaks hydration {#sec-annex-f-head-nested-hydrate}

Violates [[ref:svelte-head.hydrate]]. When the content of `svelte:head` has a component that itself has a `svelte:head`, followed by other content (after the component, or nodes of the component itself outside its `svelte:head`, which is hoisted), hydration fails with a TypeError, which is reported as `Failed to hydrate`, and the application is rendered again. The server-rendered copy of the outer content stays in `document.head`.

Minimal reproduction (test `16-special-elements/head-nested-hydrate`):

`main.svelte`:

```svelte
<script>
	import C from './C.svelte';
</script>

<svelte:head><C /><meta name="after" /></svelte:head>
<p>x</p>
```

`C.svelte`:

```svelte
<svelte:head><meta name="inner" /></svelte:head>
```

After hydration `document.head` contains `<meta name="after">` twice.

With `<svelte:head><C /></svelte:head>` and `<meta name="mid" />` before the `svelte:head` of `C.svelte`, `mid` is there twice (test `16-special-elements/head-nested-hydrate-own-content`).

- Expected failures: `16-special-elements/head-nested-hydrate [hydrate]`, `16-special-elements/head-nested-hydrate-own-content [hydrate]`.
- Evidence: `head` (`dom/blocks/svelte-head.js`) removes the marker comment of the head content that it claims. For the inner `svelte:head` this is the node at which the hydration of the outer content stands, and it is made the current node again afterwards. It has no siblings any more, so the outer content cannot continue.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### Server rendering puts the head content of a nested component inside that of the outer one {#sec-annex-f-head-nested-server-order}

Violates [[ref:svelte-head.hoisted]], [[ref:svelte-head.server.order]]. When a component in the content of `svelte:head` has a `svelte:head` itself, `mount` places the inner head content after the whole outer one, but server rendering places it at the position of the component.

Minimal reproduction (test `16-special-elements/head-nested-order`):

`main.svelte`:

```svelte
<script>
	import Outer from './Outer.svelte';
</script>

<svelte:head><meta name="spec-a" /><Outer /><meta name="spec-b" /></svelte:head>
```

`Outer.svelte`:

```svelte
<meta name="spec-o" />

<svelte:head><meta name="spec-n" /></svelte:head>
```

The order is `a`, `o`, `b`, `n` after `mount`, and `a`, `n`, `o`, `b` in the server output.

- Expected failures: `16-special-elements/head-nested-order [server]`.
- Evidence: The two sides differ, which is visible where the order counts, for example for style sheets. On the client, `head` appends its anchor to `document.head` (`dom/blocks/svelte-head.js`). On the server, `Renderer.head` (`internal/server/renderer.js`) adds the head content to the output in which the component is rendered, which here is that of the outer `svelte:head`. No source that states an intended order was found. Such an application also fails to hydrate ([[ref:sec-annex-f-head-nested-hydrate]]).
- Upstream: no issue found. The code of `Renderer.head` is the same on main at commit b7d22d3f1 (svelte 5.61.1).

#### Server rendering applies other rules than the client to the attributes of a `svelte:element` {#sec-annex-f-element-server-attributes}

Violates [[ref:svelte-element.attributes]], [[ref:attr.spread.skipped]]. An attribute without a value gives `data-x=""` on the server and `data-x="true"` on the client. An attribute whose value is a function is omitted on the client, while the server outputs the source text of the function, which stays after hydration.

Minimal reproduction (reduced from the tests `16-special-elements/element-attribute-no-value` and `element-attribute-function`):

```svelte
<svelte:element this={'div'} data-x data-f={() => 1}></svelte:element>
```

- Expected failures: `16-special-elements/element-attribute-no-value [server]`, `16-special-elements/element-attribute-function [server]`, `16-special-elements/element-attribute-function [hydrate]`.
- Evidence: The client applies the attributes of a `svelte:element` as with a spread attribute (`SvelteElement.js` compiles them to `attribute_effect`). Server rendering treats the element as a regular element without a spread attribute. For a regular element with a spread attribute, both sides give `data-x="true"` and omit the function. The cause is that of [[ref:sec-annex-f-class-quoted-dynamic]]. That the two sides differ is the defect; which of the two results is intended is not documented. Found by the Lean model of package 16-special-elements-09.
- Upstream: no issue searched for; the server output is the same on main at commit b7d22d3f1.

#### Hydration markers become text in a `title` or `textarea` created by `svelte:element` {#sec-annex-f-element-rcdata-markers}

Violates [[ref:svelte-element.server.rcdata]], [[ref:svelte-element.hydrate]]. The comments that mark blocks, components and `{@html}` tags for hydration are also written into the content of a `svelte:element` whose tag is `title` or `textarea`. An HTML parser reads comments there as text, so the user sees them until hydration, which then reports `hydration_mismatch` and renders the application again.

Minimal reproduction (test `16-special-elements/element-rcdata-block`):

```svelte
<svelte:element this={'title'}>{#if true}a{/if}</svelte:element>
<svelte:element this={'textarea'}>{#each ['b', 'c'] as x}{x}{/each}</svelte:element>
```

The texts are `<!--[0-->a<!--]-->` and `<!--[--><!---->b<!---->c<!--]-->`; expected are `a` and `bc`.

- Expected failures: `16-special-elements/element-rcdata-block [server]`, `16-special-elements/element-rcdata-block [hydrate]`, `16-special-elements/element-rcdata-html-tag [server]`, `16-special-elements/element-rcdata-html-tag [hydrate]`.
- Evidence: `element` (`internal/server/index.js`) leaves out its own marker for the elements `textarea`, `script`, `style` and `title` (`is_raw_text_element`) for this reason, since sveltejs/svelte#14683 (commit ef8bd6ade, issue sveltejs/svelte#14624), but the content writes its markers without regard to the element. A regular `textarea` cannot have such content ([[ref:markup.textarea.block]]). Found by the Lean model of package 16-special-elements-10.
- Upstream: no issue about `title` found. The description of sveltejs/svelte#19796 (open) says that children such as blocks in a dynamic `textarea` cannot hydrate the text in place, and creates the content again there; it does not change what the server writes. The code is the same on main at commit b7d22d3f1 in this respect.

#### Leading line feed of the content of a dynamic `textarea` is lost {#sec-annex-f-element-textarea-newline}

Violates [[ref:svelte-element.server.rcdata]]. When the content of a `svelte:element` whose tag is `textarea` starts with a line feed, the server writes it directly after the start tag, where the HTML parser drops it. Hydration restores the text.

Minimal reproduction (test `16-special-elements/element-textarea-newline`):

```svelte
<svelte:element this={'textarea'}>{'\nfoo'}</svelte:element>
```

- Expected failures: `16-special-elements/element-textarea-newline [server]`.
- Evidence: The rule of the HTML parser is the one of [[ref:sec-annex-f-textarea-newline]], which is about the value of a regular `textarea`; `element` (`internal/server/index.js`) has no protection for it. Found by the Lean model of package 16-special-elements-10.
- Upstream: no issue found for the content. sveltejs/svelte#19796 (open) protects the line feed only for a `value` or `defaultValue` attribute of a dynamic `textarea`.

#### Hydration keeps the `value` and `checked` attributes of a dynamic `input` {#sec-annex-f-element-input-defaults}

Violates [[ref:svelte-element.hydrate]], [[ref:attr.runtime.hydration-remove-defaults]]. After hydration, a `svelte:element` whose tag is `input` still has the `value` and `checked` content attributes of the server output, so its default value and default checkedness differ from those after `mount`, and a form reset gives another result. A regular `input`, with or without a spread attribute, loses the attributes.

Minimal reproduction (test `16-special-elements/element-hydrate-remove-defaults`):

```svelte
<script>
	let v = $state('x');
	let c = $state(true);
</script>

<svelte:element this={'input'} value={v} />
<svelte:element this={'input'} type="checkbox" checked={c} />
```

- Expected failures: `16-special-elements/element-hydrate-remove-defaults [hydrate]`.
- Evidence: `RegularElement.js` of the client transform passes `should_remove_defaults` to `attribute_effect` for an `input` with a spread attribute, and `set_attributes` then checks the name of the element at runtime; `SvelteElement.js` uses the same `attribute_effect` without the argument. Found by the Lean model of package 16-special-elements-10.
- Upstream: no issue found; `SvelteElement.js` is the same on main at commit b7d22d3f1 in this respect.

#### Boundary tasks queued after one that throws are lost {#sec-annex-f-boundary-task-lost}

Violates [[ref:svelte-boundary.timing]], [[ref:svelte-boundary.onerror]], [[ref:svelte-boundary.failed]]. When two boundaries take an exception in one flush and the `onerror` function of the first throws an exception that no boundary handles, the second boundary stays empty: its content has been removed, but its `onerror` function is never called and its `failed` snippet is never rendered, not even by a later `flushSync()`.

Minimal reproduction (test `16-special-elements/boundary-task-after-onerror-throws`; `fail()` is called, and then `flushSync()` twice):

```svelte
<script>
	let a = $state(0);

	function f(label) {
		if (a) throw new Error(label);
		return label;
	}

	export function fail() {
		a = 1;
	}
</script>

<svelte:boundary onerror={() => { throw new Error('from onerror'); }}>{f('one')}</svelte:boundary>
<svelte:boundary onerror={(e) => console.log(e.message)}>
	{f('two')}
	{#snippet failed(e)}failed {e.message}{/snippet}
</svelte:boundary>
```

The first `flushSync()` throws `from onerror`, as expected; the log stays empty and the document has no `failed two`.

- Expected failures: `16-special-elements/boundary-task-after-onerror-throws`.
- Evidence: `run_micro_tasks` (`dom/task.js`) empties the queue before it runs the tasks with `run_all`, which ends at the first exception. The queue is shared by all components of the page, so an error of one of them leaves an unrelated one without content and without a report of its error. Unlike the effects of [[ref:reactivity.error.effect-no-boundary-ends-flush]], nothing schedules such a task again. The function has had this form since commit 63456f1df at the latest; no comment or test speaks of the case. Found by the Lean models of packages 16-special-elements-11 and 16-special-elements-12.
- Upstream: no issue found; `task.js` has the same code on main at commit b7d22d3f1.

#### An exception leaves content that was created twice in the document {#sec-annex-f-boundary-content-twice}

Violates [[ref:svelte-boundary.remove-content]], [[ref:svelte-boundary.failed]]. When the program calls the reset functions of two exceptions of one boundary, the content is created twice ([[ref:sec-annex-f-unclear]]). An exception that the boundary then handles removes only the content that was created last. The other one stays next to the `failed` snippet, and its effects are not destroyed.

Minimal reproduction (test `16-special-elements/boundary-exception-content-twice`; `set({ bad: true })`, `set({ worse: true })`, `set({ bad: false })` with `reset(1)`, `reset(0)`, `set({ later: true })`, each followed by `flushSync()`):

```svelte
<script>
	let bad = $state(false);
	let worse = $state(false);
	let later = $state(false);
	const resets = [];

	function check(fail, text) {
		if (fail) throw new Error(text);
		return text;
	}

	export function set(values) {
		if ('bad' in values) bad = values.bad;
		if ('worse' in values) worse = values.worse;
		if ('later' in values) later = values.later;
	}

	export function reset(i) {
		resets[i]();
	}
</script>

<svelte:boundary
	onerror={(e, reset) => {
		console.log('onerror ' + e.message);
		resets.push(reset);
		worse = false;
	}}
>
	<b>{check(bad, 'content')}{check(later, '')}</b>
	{#snippet failed()}<i>{check(worse, 'failed')}</i>{/snippet}
</svelte:boundary>
```

Expected `<i>failed</i>`; actual `<b>content</b><i>failed</i>`.

- Expected failures: `16-special-elements/boundary-exception-content-twice [client]`, `16-special-elements/boundary-exception-content-twice [hydrate]`.
- Evidence: `#render` (`dom/blocks/boundary.js`) overwrites `#main_effect`, and `#handle_error` destroys only the effect that this field holds. The documentation says that when a boundary handles an error "its existing content will be removed". Whether the second reset is to add content is open, but each answer gives the expected result: if the call did nothing or replaced the content, there would be one content, which the exception removes. If the content that the second call creates throws while it is created, the field still holds the older one, and the reference removes everything (`90-formal-pkg-16-special-elements-13/reset-content-shown-throws`). Found by the Lean model of package 16-special-elements-13.
- Upstream: no issue found. The test fails in the same way on main at commit b7d22d3f1.

#### Errors in a hydrated `failed` snippet go to the wrong boundary {#sec-annex-f-boundary-hydrated-failed-owner}

Violates [[ref:svelte-boundary.failed-effect-error]]. When the `failed` snippet of a boundary was rendered on the server and hydrated, an exception thrown by an effect in it is handled by the next enclosing boundary, which removes the inner boundary. After `mount`, the boundary of the snippet handles the same exception and renders the snippet anew.

Minimal reproduction (test `16-special-elements/boundary-hydrate-failed-effect-error`; the server output is rendered with `transformError` and a `check` that throws, and `boom`, called in a `$effect` of `Boom`, throws once on the client):

```svelte
<script>
	import Boom from './Boom.svelte';
	let { check, boom = () => {}, log = () => {} } = $props();
</script>

<svelte:boundary onerror={(e) => log('outer ' + e.message)}>
	<svelte:boundary onerror={(e) => log('inner ' + e.message)}>
		<p>{check()}</p>
		{#snippet failed(e)}<p>failed {e.message}</p><Boom {boom} />{/snippet}
	</svelte:boundary>
</svelte:boundary>
```

Expected calls after `hydrate`: `inner T bad`, `inner in snippet`. Actual: `outer in snippet`, and the document is empty.

- Expected failures: `16-special-elements/boundary-hydrate-failed-effect-error [hydrate]`.
- Evidence: Both `#hydrate_failed_content` and `#handle_error` (`dom/blocks/boundary.js`) create a branch for the snippet, but only the second one gives it the boundary (`effect.b`) and the flag `BOUNDARY_EFFECT`. sveltejs/svelte#17719 (commit 6557a0a59) introduced these for the `failed` snippet, "because errors that occur in a `failed` snippet cause the boundary to re-render in its `failed` state"; sveltejs/svelte#17672 (commit 2661513cd), merged a day later, added the hydration without them. With both set in the hydration path, the test passes. Found by the Lean model of package 16-special-elements-14.
- Upstream: no issue found. The test fails in the same way on main at commit b7d22d3f1.

#### An error of a `pending` snippet during hydration goes to the wrong boundary {#sec-annex-f-boundary-hydrated-pending-throws}

Violates [[ref:svelte-boundary.catch.update]], [[ref:sec-createboundary]]. When the server rendered the `pending` snippet of a boundary and the snippet throws while it is hydrated, the next enclosing boundary handles the exception, or it leaves `hydrate`. When the same snippet throws while it is first rendered after `mount`, its own boundary handles the exception (test `16-special-elements/boundary-pending-first-throws`).

Minimal reproduction (test `16-special-elements/boundary-hydrate-pending-throws`; `load` returns a text on the server and throws on the client):

```svelte
<script>
	let { load, log = () => {} } = $props();
</script>

<svelte:boundary onerror={(e) => log('outer ' + e.message)}>
	<svelte:boundary onerror={(e) => log('inner ' + e.message)}>
		<p>content</p>
		{#snippet pending()}<p>{load()}</p>{/snippet}
		{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
	</svelte:boundary>
	<p>after</p>
</svelte:boundary>
```

Expected call after `hydrate`: `inner no`. Actual: `outer no`, and the document is empty.

- Expected failures: `16-special-elements/boundary-hydrate-pending-throws [hydrate]`.
- Evidence: `#render` and `#hydrate_resolved_content` (`dom/blocks/boundary.js`) pass an exception of what they create to the boundary; `#hydrate_pending_content` creates the snippet without a `try` statement. With one, the test passes. Which boundary is to handle an exception of a later update of the snippet is a different question ([[ref:sec-annex-f-unclear]]). Found by the Lean model of package 16-special-elements-14.
- Upstream: no issue found. The test fails in the same way on main at commit b7d22d3f1.

#### Server-rendered head content stays when a boundary fails during hydration {#sec-annex-f-boundary-hydrate-head}

Violates [[ref:svelte-boundary.remove-content]]. When the content of a boundary throws while it is hydrated, the server-rendered nodes of a `svelte:head` in it that was not completely hydrated stay in `document.head`, although the boundary shows its `failed` snippet. After `mount` there are no such nodes. When the boundary is reset, the new content adds its head content again, so it is there twice.

Minimal reproduction (test `16-special-elements/boundary-hydrate-error-before-head`; the server does not run the effect):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	<Child />
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
```

`Child.svelte`:

```svelte
<script>
	$effect.pre(() => {
		throw new Error('oops');
	});
</script>

<svelte:head><meta name="spec-child" /></svelte:head>
<b>content</b>
```

After hydration the target shows `failed: oops`, and `document.head` still contains the `meta` element. The same happens when an earlier sibling of the component with the `svelte:head` throws (test `16-special-elements/boundary-hydrate-error-before-sibling-head`), and when a component in the content of the `svelte:head` throws (test `16-special-elements/boundary-hydrate-error-in-head`).

- Expected failures: `16-special-elements/boundary-hydrate-error-before-head [hydrate]`, `16-special-elements/boundary-hydrate-error-before-sibling-head [hydrate]`, `16-special-elements/boundary-hydrate-error-in-head [hydrate]`, `16-special-elements/boundary-hydrate-error-head-reset [hydrate]`.
- Evidence: `#handle_error` (`dom/blocks/boundary.js`) removes the server-rendered nodes of the boundary from the body, also those that no component has claimed yet (`skip_nodes`; since sveltejs/svelte#14211), but not those in `document.head`. `head` (`dom/blocks/svelte-head.js`) claims its nodes only when it runs, and the effect of a `svelte:head` whose creation throws does not know its last node, so its destruction removes nothing. When the content throws after its `svelte:head` was hydrated, the nodes are removed. On the server, the head content of content that fails is discarded ([[ref:svelte-boundary.server.failed-head]]). Found by the random search of package 00-front-27.
- Upstream: no issue found. The tests fail in the same way on main at commit 3e8a77309 (svelte 5.63.0).

#### A boundary cannot handle an exception during hydration after a component in an element {#sec-annex-f-boundary-hydrate-nested-component}

Violates [[ref:svelte-boundary.catch.render]], [[ref:api.hydrate.adopt]]. When the content of a boundary throws while it is hydrated, and a component or a snippet directly inside an element of the content was hydrated before, the boundary does not handle the exception. Its handling throws a `TypeError`, hydration fails, and `hydrate` mounts the whole component anew, or throws `hydration_failed` with `recover: false`. After `mount`, the boundary handles the same exception.

Minimal reproduction (test `16-special-elements/boundary-hydrate-error-after-nested-component`; `A.svelte` contains only the text `a`):

```svelte
<script>
	import A from './A.svelte';
	export const server = globalThis.document?.querySelector('main p');
	console.log('script');
	function boom() {
		throw new Error('oops');
	}
</script>

<p>x</p>
<!-- $effect.tracking() is false during server rendering and true in a template effect on the client -->
<svelte:boundary>
	<div><A /></div>
	<span>{$effect.tracking() ? boom() : 'server'}</span>
	{#snippet failed(error)}<i>failed: {error.message}</i>{/snippet}
</svelte:boundary>
<p>after</p>
```

After hydration `script` is logged twice, and the first `p` element is a new one. The DOM itself is that of a mount, so a comparison of the HTML does not show the defect. The same happens in a boundary inside another boundary (test `16-special-elements/boundary-hydrate-error-after-nested-component-inner`) and with a snippet in place of the component (test `16-special-elements/boundary-hydrate-error-after-nested-snippet`). With a component that is not inside an element, an empty element, or a component inside an `{#if}` or `{#each}` block in the element, the boundary handles the exception.

- Expected failures: `16-special-elements/boundary-hydrate-error-after-nested-component [hydrate]`, `16-special-elements/boundary-hydrate-error-after-nested-component-inner [hydrate]`, `16-special-elements/boundary-hydrate-error-after-nested-snippet [hydrate]`.
- Evidence: `append` (`dom/template.js`) records the current hydration node as the last node of the active effect. For a component in an element, that effect is the branch of the boundary and the node is inside the element; only the `append` of the content itself corrects this, and the exception prevents it. When the branch is destroyed (`create_effect`, `reactivity/effects.js`), `remove_effect_dom` does not meet that node among the siblings, so it removes all siblings that follow the first node, with the end marker of the boundary. `skip_nodes`, which is to remove the server-rendered nodes of the boundary (since sveltejs/svelte#14211), then finds no end marker. In a copy of 5.59.2 in which the destruction of a failed content (in `create_effect` and `#handle_error`) leaves the nodes to `skip_nodes` during hydration, the three tests pass, and no other test of hydration, boundaries and `{@html}` changes. Found by the Lean model of package 00-front-29.
- Upstream: no issue found. The tests fail in the same way on main at commit 3e8a77309 (svelte 5.63.0). sveltejs/svelte#19021 corrected a different case ([[ref:sec-annex-f-boundary-hydrate-mismatch]]).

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

#### End of the source after a comment in a block {#sec-annex-f-css-block-comment-eof}

Violates [[ref:css.syntax.expected-token-eof]]. When the source text ends after a complete comment inside a block of a style sheet, the code is `unexpected_eof`; without the comment it is `expected_token`.

Minimal reproduction (test `17-styling/syntax-eof-block-after-comment`):

```svelte
<p>x</p>
<style>p { a: b; /* c */
```

- Expected failures: `17-styling/syntax-eof-block-after-comment`.
- Evidence: `read_block` (`1-parse/read/style.js`) checks that the source has not ended before it skips white space and comments. After the comment it therefore reads a block item at the end of the source instead of leaving the loop to `eat('}', true)`. Unchanged in svelte 5.61.1. [[ref:sec-annex-f-css-comment-eof]] is another cause.
- Upstream: no issue found.

#### Final backslash in the name of an attribute selector {#sec-annex-f-css-attr-backslash-eof}

Violates [[ref:css.syntax.unexpected-eof]]. When the source text ends with a `\` in the name of an attribute selector, the compiler throws an internal error without a code (`An impossible situation occurred`).

Minimal reproduction (test `17-styling/syntax-eof-attribute-name-backslash`):

```svelte
<p>x</p>
<style>p[x\
```

- Expected failures: `17-styling/syntax-eof-attribute-name-backslash`.
- Evidence: `read_identifier` (`1-parse/read/style.js`) moves the index two code units forward for an escape, past the end of the source. `eat(']', true)` then reports `expected_token` at a position that the source does not have, and computing its location throws. In the other selectors (`p.x\`, `p#\`) the same source gives `unexpected_eof`. Unchanged in svelte 5.61.1.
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
- Evidence: `remove_global_pseudo_class` removes `:global(` and `)` with MagicString's `remove`, which discards the comment text attached at those positions (sveltejs/svelte#10482, commit cec3540ac). sveltejs/svelte#15762 (commit a051f96ed) changed the bare `:global` case to `update` because "there could be a closing unused comment at the end", but not the `:global(...)` case. Minified output (`css: "injected"` without `dev`) is not affected.
- Upstream: the unclosed comment is corrected by sveltejs/svelte#19655 (issue sveltejs/svelte#19654), commit f18c37f33, in svelte 5.61.0; the unopened comment remains, so `17-styling/scope-unused-global-in-list` and `90-formal-style/global-005` still fail.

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

#### The sibling search ignores `svelte:boundary` {#sec-annex-f-css-boundary-siblings}

Violates [[ref:css.analysis.sibling]], [[ref:css.analysis.sibling-boundary]]. The content of a `svelte:boundary` is not considered as a sibling of the elements next to it, so a selector with a sibling combinator across the boundary is reported as unused and its rule is removed.

Minimal reproduction (test `17-styling/analysis-sibling-boundary-content`):

```svelte
<div><p class="a">a</p><svelte:boundary><span class="b">b</span></svelte:boundary></div>
<div><svelte:boundary><p class="c">c</p></svelte:boundary><span class="d">d</span></div>

<style>
	p + .b { color: red; }
	p ~ .d { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-sibling-boundary-content`, and the generated tests `90-formal-style-int/boundary-000`, `90-formal-style-int/boundary-001 [client]`, `90-formal-style-int/boundary-001 [hydrate]`, `90-formal-style-int/boundary-002`, `90-formal-style-int/boundary-003`, `90-formal-style-int/boundary-006 [client]`, `90-formal-style-int/boundary-006 [hydrate]`, `90-formal-style-int/boundary-008`.
- Evidence: The same omission was corrected for other blocks and tags (sveltejs/svelte#15523, sveltejs/svelte#15630, sveltejs/svelte#14456).
- Upstream: no issue found.

#### The `failed` and `pending` snippets of a boundary have no ancestors {#sec-annex-f-css-boundary-snippets}

Violates [[ref:css.analysis.snippet]], [[ref:css.analysis.boundary-snippet]]. The analysis finds no place at which the `failed` or `pending` snippet of a boundary is rendered, so a selector with an ancestor outside the boundary is reported as unused and its rule is removed.

Minimal reproduction (test `17-styling/analysis-boundary-snippet-ancestors`):

```svelte
<script>
	function fail() {
		throw new Error('x');
	}
</script>

<div>
	<svelte:boundary>
		<p>{fail()}</p>

		{#snippet failed()}
			<span class="failed">failed</span>
		{/snippet}
	</svelte:boundary>
</div>

<style>
	div .failed { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-boundary-snippet-ancestors`, `17-styling/analysis-boundary-pending-snippet-ancestors`, and the generated tests `90-formal-style-int/boundary-011`, `90-formal-style-int/boundary-012`, `90-formal-style-int/boundary-014`, `90-formal-style-int/boundary-015`.
- Evidence: Snippets are related to their ancestors through render tags and component elements; the boundary renders these two itself.
- Upstream: no issue found.

#### The sibling search ignores `{@html ...}` tags {#sec-annex-f-css-html-siblings}

Violates [[ref:css.analysis.sibling]], [[ref:css.analysis.sibling-html]]. A selector such as `:global(.x) + p` is reported as unused and removed if the only thing before the element is an `{@html ...}` tag, which may render an element of that class.

Minimal reproduction (test `17-styling/analysis-sibling-html-tag-global`):

```svelte
<div>{@html '<i class="x">i</i>'}<p>p</p></div>

<style>
	:global(.x) + p { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-sibling-html-tag-global`, and the generated tests `90-formal-style-int/html-002`, `90-formal-style-int/html-003`, `90-formal-style-int/html-006`, `90-formal-style-int/html-010`, `90-formal-style-int/html-011`.
- Evidence: Inferred from components and render tags, for which the analysis makes this assumption (sveltejs/svelte#15630).
- Upstream: no issue found.

#### Escapes in attribute selector values are not decoded {#sec-annex-f-css-attribute-value-escape}

Violates [[ref:css.analysis.attribute]], [[ref:css.analysis.escapes]], [[ref:css.analysis.attribute-value-escapes]]. The value of an attribute selector is compared with the attribute as it is written, so a selector with an escape that matches is reported as unused and its rule is removed.

Minimal reproduction (test `17-styling/analysis-attribute-value-escape`):

```svelte
<p title="a">a</p>
<b title={'c"d'}>b</b>
<i title="e:f">i</i>

<style>
	p[title='\61'] { color: red; }
	b[title="c\"d"] { color: red; }
	i[title=e\:f] { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-attribute-value-escape`, and the generated tests `90-formal-style-full/escapes-000`, `90-formal-style-full/escapes-001`, `90-formal-style-full/escapes-002`, `90-formal-style-full/escapes-003`, `90-formal-style-full/escapes-004`.
- Evidence: sveltejs/svelte#15976 decoded the escapes in names.
- Upstream: no issue found.

#### A comment before the keyframes name becomes part of it {#sec-annex-f-keyframes-comment}

Violates [[ref:css.keyframes.reference]]. For `@keyframes /* two */ two`, the prefix is inserted before the comment, while the references are rewritten to the prefix followed by the name, so they refer to keyframes that do not exist.

Minimal reproduction (test `17-styling/keyframes-name-after-comment`):

```svelte
<p class="a">a</p>
<p class="b">b</p>

<style>
	@keyframes one { from { opacity: 0; } }
	@keyframes /* two */ two { from { opacity: 0; } }
	.a { animation: one 1s; }
	.b { animation: two 1s; }
</style>
```

- Expected failures: `17-styling/keyframes-name-after-comment [client]`, `17-styling/keyframes-name-after-comment [hydrate]`, and the generated tests `90-formal-style-full/keyframes-008 [client]`, `90-formal-style-full/keyframes-008 [hydrate]`, `90-formal-style-full/keyframes-010 [client]`, `90-formal-style-full/keyframes-010 [hydrate]`.
- Evidence: The name is taken from the prelude, whose position includes the comment.
- Upstream: no issue found.

#### Keyframes at-rules are recognized case-sensitively {#sec-annex-f-keyframes-case}

Violates [[ref:css.keyframes.scoped]], [[ref:css.keyframes.reference]], [[ref:css.keyframes.vendor]], [[ref:css.keyframes.unused-exempt]]. An at-rule such as `@KEYFRAMES` is not treated as keyframes: its name is not scoped, `from` and `to` are read as type selectors, reported with `css_unused_selector` and commented out, so the animation has no keyframes.

Minimal reproduction (test `17-styling/keyframes-name-case-insensitive-scoped`):

```svelte
<p>p</p>

<style>
	@KeyFrames pulse {
		from {
			opacity: 0;
		}
	}
	p {
		animation-name: pulse;
	}
</style>
```

- Expected failures: `17-styling/keyframes-name-case-insensitive`, `17-styling/keyframes-name-case-insensitive-scoped [client]`, `17-styling/keyframes-name-case-insensitive-scoped [hydrate]`, and the generated tests `90-formal-style-full/keyframes-015 [client]`, `90-formal-style-full/keyframes-015 [hydrate]`.
- Evidence: At-rule names are ASCII case-insensitive in CSS. `is_keyframes_node` (`phases/css.js`) compares with `=== 'keyframes'`, while the transformation lowercases the property names `animation` and `animation-name`. Not reviewed a second time.
- Upstream: reported in sveltejs/svelte#19212 (open), which corrects it.

#### A tab or line break before the keyframes name breaks the at-rule {#sec-annex-f-keyframes-white-space}

Violates [[ref:css.keyframes.scoped]], [[ref:css.keyframes.reference]]. When the white space between `@keyframes` and the name starts with another character than a space, the prefix of the scoped name is inserted directly after `@keyframes`. The result, `@keyframessvelte-hash-`, is an unknown at-rule, while the references are renamed, so no animation runs.

Minimal reproduction (test `17-styling/keyframes-name-after-line-break`):

```svelte
<p>p</p>

<style>
	@keyframes
		fade { from { opacity: 0; } }
	p { animation-name: fade; }
</style>
```

- Expected failures: `17-styling/keyframes-name-after-line-break [client]`, `17-styling/keyframes-name-after-line-break [hydrate]`.
- Evidence: The `Atrule` visitor (`phases/3-transform/css/index.js`) looks for the start of the name by skipping only U+0020. CSS allows any white space there. Found by the Lean model of package 17-styling-09.
- Upstream: no issue searched for; the output is the same on main at commit b7d22d3f1.

#### The constant class of a scoped element is escaped on the client {#sec-annex-f-scoped-class-escaped}

Violates [[ref:attr.class.string]], [[ref:class.set]]. If a scoped element has a class whose value is known at compile time but set by the runtime, an ampersand in it appears as `&amp;` in the class of the element.

Minimal reproduction (test `17-styling/scoped-constant-class-not-escaped`):

```svelte
<script>
	const variant = '[&>*]:a';
	let on = $state(true);
</script>

<span class="b {variant}">x</span>
<i class="b a&b" class:on>y</i>

<style>
	.b {
		color: red;
	}
</style>
```

- Expected failures: `17-styling/scoped-constant-class-not-escaped`.
- Evidence: `build_set_class` (`3-transform/client/visitors/shared/element.js`, sveltejs/svelte#15352) escapes the value for a template and passes it to a function that sets the class.
- Upstream: reported in sveltejs/svelte#18934 (open); sveltejs/svelte#18935 (open) corrects it.

#### Unused arguments in the selector of a global block rule are kept {#sec-annex-f-css-global-block-unused}

Violates [[ref:css.scope.unused]]. An unused complex selector in the arguments of a pseudo-class such as `:is(...)` in the selector of a global block rule is reported with `css_unused_selector` but not removed, so the rule applies to an element that acquires the id or class later.

Minimal reproduction (test `17-styling/global-block-unused-argument`):

```svelte
<p class="a"><span>one</span></p>
<p><span>two</span></p>

<style>
	p {
		margin: 0;
	}
	p:is(#u, .a) :global {
		span {
			color: red;
		}
	}
</style>
```

- Expected failures: `17-styling/global-block-unused-argument [client]`, `17-styling/global-block-unused-argument [hydrate]`.
- Evidence: The same selector in an ordinary rule loses the unused argument. The visitor of selector lists (`3-transform/css/index.js`) skips the removal when `is_in_global_block(path)` is true, which it also is for a selector list nested in the prelude of the global block rule itself; sveltejs/svelte#15817 (commit dfd742d53) made an exception for the selector list of the rule, not for the lists nested in it.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### A `class` or `style` attribute without a value hides the directives after it {#sec-annex-f-css-boolean-class}

Violates [[ref:css.analysis.class-directive]], [[ref:css.analysis.attribute-directives]]. In `<p class class:x={true}>`, the analysis stops at the boolean attribute `class`, so `.x` is reported as unused and removed although the element has the class `x`. With `class:x` before `class` the rule is kept. The same holds for `style` and `style:` directives.

Minimal reproduction (test `17-styling/analysis-class-directive-boolean-class`):

```svelte
<p class class:x={true}>a</p>

<style>
	.x { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-class-directive-boolean-class`, `17-styling/analysis-class-directive-boolean-class-runtime [client]`, `17-styling/analysis-class-directive-boolean-class-runtime [hydrate]`, `17-styling/analysis-style-directive-boolean-style`.
- Evidence: `attribute_matches` (`css-prune.js`) returns `operator === null` for an attribute without a value. sveltejs/svelte#16179 (commit 2b20a2d16) made it compare the directives, and sveltejs/svelte#16204 (commit 659198a95) made it continue after a `class` or `style` attribute with a static value that does not match ("continue if we still may match against a class/style directive"), but not after one without a value.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### The name of a `bind:` directive is compared case-sensitively with attribute selectors {#sec-annex-f-css-attr-bind-case}

Violates [[ref:css.analysis.attribute-directives]]. For `<input bind:value />`, `[value="q"]` is kept, but `[VALUE="q"]` is reported as unused and removed, although both match the same elements of an HTML document.

Minimal reproduction (test `17-styling/analysis-attribute-bind-name-case`):

```svelte
<script>
	let value = $state('a');
</script>

<input bind:value />

<style>
	[VALUE="q"] { color: red; }
	[Value] { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-attribute-bind-name-case`.
- Evidence: `attribute_matches` (`css-prune.js`) compares the name of a `bind:` directive with `===`, and the names of attributes, `class` and `style` in lower case.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### Upper-case flags of attribute selectors are ignored {#sec-annex-f-css-attr-flag-case}

Violates [[ref:css.analysis.attribute-case]]. `[title="aB" I]` is reported as unused and removed for `<p title="Ab">`, although it matches in a browser; `[type="aB" S]` is kept without a warning for `<p type="Ab">`, although it cannot match.

Minimal reproduction (test `17-styling/analysis-attribute-flag-upper-case`):

```svelte
<p title="Ab">a</p>

<style>
	[title="aB" I] { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-attribute-flag-upper-case`, `17-styling/analysis-attribute-flag-upper-case-s`.
- Evidence: The flags are identifiers, which are ASCII case-insensitive in CSS ([Selectors, case-sensitivity](https://www.w3.org/TR/selectors-4/#attribute-case)). The parser accepts both cases, but `relative_selector_might_apply_to_node` (`css-prune.js`) tests them with `includes('i')` and `includes('s')`.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### Case-insensitive comparisons of the analysis are not limited to ASCII {#sec-annex-f-css-ascii-case}

Violates [[ref:css.analysis.type]], [[ref:css.analysis.attribute-case]]. U+212A KELVIN SIGN is taken for a form of `k`, so a type selector or a value with it is kept without a warning although it never matches.

Minimal reproduction (test `17-styling/analysis-ascii-case`):

```svelte
<!-- the selectors contain U+212A KELVIN SIGN -->
<kbd title="k">a</kbd>

<style>
	\212a bd { color: red; }
	[title="K" i] { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-ascii-case`.
- Evidence: `relative_selector_might_apply_to_node` and `test_attribute` (`css-prune.js`) use `toLowerCase`, which maps U+212A to `k`. CSS and HTML compare ASCII case-insensitively. The only effect is a missing `css_unused_selector` warning.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### Text after an expression whose value can be white space is not a possible class {#sec-annex-f-css-possible-values-space}

Violates [[ref:css.analysis.class-dynamic]]. `class="a{u ? 'b' : ' '}c"` gives the classes `a` and `c` when `u` is false, but `.c` is reported as unused and removed.

Minimal reproduction (test `17-styling/analysis-class-concat-space`):

```svelte
<script>
	let { u = false } = $props();
</script>

<p class="a{u ? 'b' : ' '}c">a</p>

<style>
	.c { color: red; }
	.a { background-color: red; }
	.abc { top: 0; }
	.ac { top: 0; }
</style>
```

- Expected failures: `17-styling/analysis-class-concat-space`, `17-styling/analysis-class-concat-space-runtime [client]`, `17-styling/analysis-class-concat-space-runtime [hydrate]`.
- Evidence: `attribute_matches` (`css-prune.js`) collects the words that the chunks of a value can form. After a value that ends with white space it appends a space to the unfinished words, so that the next chunk starts a word. It does so when there is no unfinished word (`class="{u ? 'b' : ' '}c"` keeps `.c`), but not when an unfinished word is joined with other values of the same chunk. The computation dates from Svelte 3 (commit 798a47b1d, "unused css selector understands string concat").
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### The arguments of a `:not(...)` that is compared with no element are removed {#sec-annex-f-css-not-unreached}

Violates [[ref:css.analysis.not]]. The arguments of a `:not(...)` count as unused when the analysis never compares its compound selector with an element, for example because the compound is global through `:is(:global(.x))` and the subject has no ancestor in the component, or because it is in an argument of `:is(...)` with several relative selectors. The output then has an empty `:not()`, which is invalid, and the browser drops the whole rule. No warning is given.

Minimal reproduction (test `17-styling/analysis-not-unreached`):

```svelte
<span>a</span>

<style>
	:is(:global(.x)):not(.zzz) span { color: red; }
</style>
```

- Expected failures: `17-styling/analysis-not-unreached [client]`, `17-styling/analysis-not-unreached [hydrate]`.
- Evidence: The selector becomes `:is(.x):not() span.S`; `b:is(div > .x:not(.b), #i)` in a component without `.b` and `#i` becomes `b.S:is(div:where(.S) > .x:where(.S):not())`. The arguments are marked as used only in `relative_selector_might_apply_to_node` (`css-prune.js`; sveltejs/svelte#14177, commit aa2341517); for global compound selectors `css-analyze.js` marks them in advance, "so that nested selectors like `:root:not(.x)` are not marked as unused" (sveltejs/svelte#14229, commit 45fa67824).
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### Only the first `:global(...)` of a global compound selector is removed {#sec-annex-f-css-global-several}

Violates [[ref:css.global.fn]], [[ref:css.global.block-inline]]. In a compound selector in which every simple selector is global, only the first `:global(...)` is replaced by its argument: `:global(.a):global(.b)` becomes `.a:global(.b)`, and `p :global.e:global(.f)` becomes `p.S.e:global(.f)`. Browsers do not know `:global`, so they drop the rule. No warning is given.

Minimal reproduction (test `17-styling/global-fn-several`; `Child.svelte` has the elements of the first two rules):

```svelte
<script>
	import Child from './Child.svelte';
</script>

<p class="a b">own</p>
<Child />

<style>
	:global(.a):global(.b) { color: red; }
	:global(.c):global(.d):first-child { color: red; }
	p :global.e:global(.f) { color: red; }
</style>
```

- Expected failures: `17-styling/global-fn-several [client]`, `17-styling/global-fn-several [hydrate]`.
- Evidence: The visitor of complex selectors (`3-transform/css/index.js`) removes the wrapper of the first simple selector of a global relative selector and goes on with the next relative selector. In a compound selector that is not global it removes all of them ("for any :global() or :global at the middle of compound selector"): `p:global(.a):global(.b)` becomes `p.S.a.b`. Found by the Lean model of package 17-styling-07.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### A compound selector with `:root` and other selectors gets the scoping class {#sec-annex-f-css-root-scoped}

Violates [[ref:css.global.root]]. `:root` itself never gets the scoping class, but the compound selector that contains it does when it also has a class, id or attribute selector, or another pseudo-class before `:root`. `:root.dark:has(p)` becomes `:root.dark.S:has(p:where(.S))`, `:hover:root:has(p)` becomes `.S:hover:root:has(p:where(.S))`, and `p:not(:root.dark .a)` becomes `p.S:not(:root.dark:where(.S) .a:where(.S))`. The document element never has the class, so the first two never match, and the argument of the third excludes nothing. No warning is given.

Minimal reproduction (test `17-styling/global-root-class-has`; for `:not(...)`, test `17-styling/global-root-class-in-not`):

```svelte
<p>p</p>

<style>
	:root.dark:has(p) { --a: yes; }
	.dark:root:has(p) { --b: yes; }
	:root[data-q]:has(p) { --c: yes; }
	:root.dark { --d: yes; }
</style>
```

- Expected failures: `17-styling/global-root-class-has [client]`, `17-styling/global-root-class-has [hydrate]`, `17-styling/global-root-class-in-not [client]`, `17-styling/global-root-class-in-not [hydrate]`.
- Evidence: The analysis treats the compound selector as unscoped: "`:root.y:has(.x)` is not a global selector because while `.y` is unscoped, `.x` inside `:has(...)` should be scoped" (`css-analyze.js`, sveltejs/svelte#14229, commit 45fa67824). The transformation (`3-transform/css/index.js`) looks for `root` and `host` only in the simple selector at which it would add the class. `:root:has(p)`, `:root:hover:has(p)` and `:root.dark p` are correct. In the same way `::view-transition-old(root) b` can become `.S::view-transition-old(root) b:where(.S)`, which has no visible effect, because a pseudo-element has no descendants. Found by the Lean model of package 17-styling-07.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

#### A rule that contains only an empty `@layer` block is removed {#sec-annex-f-css-empty-layer}

Violates [[ref:css.scope.at-rules-other]]. An empty `@layer` block declares its layer. The reference takes a rule whose block contains nothing but at-rules with empty blocks for an empty rule and removes it, so the layers are declared in another order, and other declarations win.

Minimal reproduction (test `17-styling/layer-declared-by-empty-block`):

```svelte
<p>p</p>

<style>
	p { @layer second { } }
	@layer first, second;
	@layer first { p { color: rgb(1, 2, 3); } }
	@layer second { p { color: rgb(4, 5, 6); } }
</style>
```

The layers are `first`, `second` instead of `second`, `first`.

- Expected failures: `17-styling/layer-declared-by-empty-block [client]`, `17-styling/layer-declared-by-empty-block [hydrate]`.
- Evidence: `is_empty` (`phases/3-transform/css/index.js`) ignores an at-rule whose block has no children. For other at-rules this has no effect that can be observed. The order of layers is that of their first declaration ([CSS Cascading and Inheritance, layer ordering](https://www.w3.org/TR/css-cascade-5/#layer-ordering)). An empty `@layer` block at the top level is kept. Found by the Lean model of package 17-styling-09.
- Upstream: no issue searched for; the output is the same on main at commit b7d22d3f1.

#### A root node with a `host` property is taken for a shadow root {#sec-annex-f-css-root-host}

Violates [[ref:css.injected.detached]], [[ref:css.injected.client]]. A component with an injected style sheet that is mounted into an `a` element with an `href`, while the element is not connected, adds its style element to the `a` element instead of the head of the document. In a document with a named element `host`, such as `<form name="host">`, adding the style element throws a `HierarchyRequestError`.

Minimal reproduction (test `17-styling/injected-client-host-name`):

```svelte
<svelte:options css="injected" />

<form name="host"><p>p</p></form>

<style>
	p { color: red; }
</style>
```

- Expected failures: `17-styling/injected-client-host-name [client]`, `17-styling/injected-detached-link [client]`, `17-styling/injected-detached-link [hydrate]`.
- Evidence: `append_styles` (`internal/client/dom/css.js`) tests `root.host` to recognize a ShadowRoot. `host` is also a String property of `HTMLAnchorElement` ([HTML, HTMLHyperlinkElementUtils](https://html.spec.whatwg.org/multipage/links.html#htmlhyperlinkelementutils)), and a document has the names of some of its elements as properties ([HTML, named access on the Document object](https://html.spec.whatwg.org/multipage/dom.html#dom-document-nameditem)). The test was introduced by sveltejs/svelte#12374 (commit a4f640714). Found by the Lean model of package 17-styling-10. Reproduced in jsdom, not in a browser.
- Upstream: no issue searched for; the code is unchanged on main at commit b7d22d3f1.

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

#### A debug tag, snippet or declaration tag among static children breaks hydration {#sec-annex-f-static-children-next}

Violates [[ref:api.hydrate.adopt]], [[ref:debug.log]], [[ref:decl.evaluate-once]]. When an element contains a debug tag with an argument, a snippet block or a declaration tag, and its other children are static and at least two (such as text and an element, or two elements), hydration of the component fails: the server-rendered elements are not adopted and the component is mounted again. A debug tag then logs twice, and the initializer of a declaration tag is evaluated twice. With one static child hydration works.

Minimal reproduction (test `90-formal-pkg-10-template-tags-14/hydrate-static`):

```svelte
<script>
	let a = $state(1);
</script>

<p>x{@debug a}<b>y</b></p>
```

- Expected failures: `90-formal-pkg-10-template-tags-14/hydrate-static [hydrate]`, `10-template-tags/snippet-hydrate-static-siblings [hydrate]`, `10-template-tags/decl-hydrate-static-siblings [hydrate]`.
- Evidence: These nodes are taken out of the children but keep the code of the children alive, which has `$.next()` for the static nodes (`process_children` in `3-transform/client/visitors/shared/fragment.js`) without `$.child(p)` before it and `$.reset(p)` after it. So the hydration cursor moves on from the element itself and not from its first child. sveltejs/svelte#17477 (commit 17c22969d, svelte 5.47.0) corrected the same failure as a bug, but its tests have one static child only (`hydration/no-reset-debug`, `hydration/no-reset-snippet`), for which no `$.next()` is generated. Found by the Lean model of package 10-template-tags-14.
- Upstream: not searched. Behaves in the same way in a checkout of main at commit b7d22d3f1 (after svelte 5.61.1), where the tests were run.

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

#### A nullish `value` or `checked` keeps the server value on hydration {#sec-annex-f-hydrate-nullish-property}

Violates [[ref:hydrate.attribute.repair]], [[ref:attr.runtime.value-property]], [[ref:attr.runtime.checked-property]]. When the `value` (`checked`) attribute of an `input` without a binding is `undefined` or `null` on the client and the server rendered a value, the input keeps the value (checkedness) of the server after hydration. After `mount` it is empty (unchecked). The same happens when the attribute comes from a spread object.

Minimal reproduction (test `18-ssr-hydration/hydrate-repair-nullish-property`):

```svelte
<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__hydrate_repair_nullish_property = (globalThis.__hydrate_repair_nullish_property ?? 0) + 1);
	const server = n === 1;
</script>

<input value={server ? 'server' : undefined} />
<input value={server ? 'server' : null} />
<input type="checkbox" checked={server ? true : undefined} />
<input type="checkbox" checked={server ? true : null} />
```

- Expected failures: `18-ssr-hydration/hydrate-repair-nullish-property`, `18-ssr-hydration/hydrate-repair-nullish-property-spread`.
- Evidence: `set_value` and `set_checked` (`dom/elements/attributes.js`) return when the new value, with `null` as `undefined`, is the cached one, and the cache of a hydrated element has no entry. With a spread attribute, `set_attributes` sets the property to the default value of the element, which is that of the attribute that the server rendered. A client value that is not nullish replaces the server's (sveltejs/svelte#12050, fixed by sveltejs/svelte#12083), and other attributes that are `undefined` on the client only are removed on hydration (sveltejs/svelte#16178). The comparison that treats `null` as `undefined` is from sveltejs/svelte#14562, which is about the initial value of a mounted input with a default value; its tests do not hydrate over a different value.
- Upstream: no issue found. The code of both paths is the same on main at commit b7d22d3f1 in this respect (from reading).

#### `mount` in an instance script breaks the hydration in progress {#sec-annex-f-hydrate-nested-mount}

Violates [[ref:api.hydrate.adopt]]. When an instance script calls `mount` for another target while the component is hydrated, the elements that follow are not adopted from the server output but created again, although the output matches the component.

Minimal reproduction (test `18-ssr-hydration/hydrate-mount-in-script`):

`main.svelte`:

```svelte
<script>
	import { mount } from 'svelte';
	import Plain from './Plain.svelte';

	// null while the component is rendered on the server
	const b = document.querySelector('b');
	if (b) {
		b.setAttribute('data-server', 'yes');
		mount(Plain, { target: document.createElement('div') });
	}
</script>

<b>after</b>
```

`Plain.svelte`:

```svelte
<p>plain</p>
```

- Expected failures: `18-ssr-hydration/hydrate-mount-in-script [hydrate]`.
- Evidence: Without the call of `mount` the same component adopts its elements. `_mount` (`internal/client/render.js`) does not leave hydration mode, so the content of the other target is instantiated with the position of the hydration in progress. `hydrate`, in contrast, saves and restores the hydration state for nested calls (`was_hydrating`, `previous_hydrate_node`).
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### A flush throws after `hydrate` recovered from a mismatch at an input {#sec-annex-f-hydrate-recover-input-task}

Violates [[ref:api.hydrate.mismatch-recover]]. When the target has a node that is not an element where the component has an `input` element, hydration fails and `hydrate` mounts the component, but the next `flushSync()` throws `TypeError: element.hasAttribute is not a function`.

Minimal reproduction (test `18-ssr-hydration/hydrate-recover-input-cleanup`): the component

```svelte
<script>
	let v = $state('a');
</script>

<input value={v} /><p>{v}</p>
```

is hydrated in a target whose server output has the text `text` in the place of the `input` element and an `<hr>` after the `p` element. The component is mounted with the warning `hydration_mismatch`, and `flushSync()` throws.

- Expected failures: `18-ssr-hydration/hydrate-recover-input-cleanup [hydrate]`.
- Evidence: `remove_input_defaults` (`dom/elements/attributes.js`) queues a task that removes the default attributes of the claimed input later. The task does not belong to an effect, so the destruction of the failed attempt does not cancel it, and it runs with the node that was claimed as the input. After `mount` there is no such task. Found by the Lean package 00-front-37.
- Upstream: no issue found. The test fails in the same way on main at commit fc630386f (svelte 5.63.0).

#### `onDestroy` callbacks are lost when a component with a binding throws {#sec-annex-f-ondestroy-server-failed-binding}

Violates [[ref:ssr.render.ondestroy-throw-failed]]. When the template of a component contains a component element with a `bind:` directive and throws during server rendering, the `onDestroy` callbacks of the child components rendered before the failure are not called, although nothing is rendered again. Without the `bind:` directive they are called.

Minimal reproduction (test `18-ssr-hydration/ssr-ondestroy-failed-binding`):

`main.svelte.js`:

```js
import { render } from 'svelte/server';
import App from './App.svelte';

export function run() {
	try {
		render(App).body;
		return 'ok';
	} catch {
		return 'failed';
	}
}
```

`App.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('destroy parent'));
	let value = $state('set');
</script>

<Child bind:value />{(() => {
	throw new Error('render');
})()}
```

`Child.svelte`:

```svelte
<script>
	import { onDestroy } from 'svelte';
	let { value = $bindable() } = $props();
	onDestroy(() => console.log('destroy child'));
</script>

{value}
```

- Expected failures: `18-ssr-hydration/ssr-ondestroy-failed-binding`.
- Evidence: The callbacks of a failed render run by design: `Renderer.component` has the comment "mark before running so `onDestroy` callbacks are still collected if `fn` throws", and they do run when the attribute is `value={value}`. For a component with component bindings, the server output renders the template into a copy of the renderer (`$$renderer.copy()`) and joins it with `$$renderer.subsume(...)` only after the template has completed; when it throws, the copy, which holds the renderers of the children with their callbacks, is dropped. The re-render case ([[ref:sec-annex-f-ondestroy-server-rerender]]) and the boundary case ([[ref:sec-annex-f-ondestroy-server-boundary]]) lose callbacks in other places.
- Upstream: no issue searched for. The compiled output is the same on main at commit b7d22d3f1; the test was not run there. Whether sveltejs/svelte#19017 (open), which concerns the re-render case, also corrects this case was not checked.

#### The tag of `svelte:element` is evaluated too early on the server in development mode {#sec-annex-f-dynamic-element-dev-order}

Violates [[ref:ssr.single-pass]]. In development mode, server rendering evaluates the `this` expression of a `svelte:element`, unless it is an identifier, before the nodes that precede the element in its fragment. In production mode it evaluates it at the position of the element.

Minimal reproduction (test `18-ssr-hydration/ssr-single-pass-dynamic-element-dev`):

`main.svelte`:

```svelte
<svelte:options runes />

<script>
	function t(label, value = label) {
		console.log(label);
		return value;
	}
</script>

<i>{t('before')}</i><svelte:element this={t('tag', 'b')}>{t('content')}</svelte:element>
```

- Expected failures: `18-ssr-hydration/ssr-single-pass-dynamic-element-dev`.
- Evidence: The order of side effects depends on the `dev` option. `SvelteElement.js` of the server transform stores the value in a variable, so that the development checks do not call it again ("Ensure getters/function calls aren't called multiple times"), and adds the variable to `context.state.init`, which runs before the whole template of the fragment. That the order changes is not mentioned there.
- Upstream: no issue searched for. The compiled output is the same on main at commit b7d22d3f1; the test was not run there.

#### The `value` attribute of an input with `bind:group` is evaluated twice on the server {#sec-annex-f-ssr-group-value-twice}

Violates [[ref:ssr.single-pass]]. Server rendering evaluates the `value` attribute of an `<input>` element with `bind:group` twice: once to decide whether the input is checked and once for the attribute. Side effects happen twice, and if the two values differ, the `checked` attribute does not match the rendered value.

Minimal reproduction (test `18-ssr-hydration/ssr-single-pass-group-value`; the server logs each label twice):

`main.svelte`:

```svelte
<svelte:options runes />

<script>
	let one = $state('a');
	let many = $state(['b']);
	function t(label, value) {
		console.log(label);
		return value;
	}
</script>

<input type="radio" bind:group={one} value={t('radio', 'a')} />
<input type="checkbox" bind:group={many} value={t('checkbox', 'b')} />
```

- Expected failures: `18-ssr-hydration/ssr-single-pass-group-value`.
- Evidence: `build_element_attributes` in `server/visitors/shared/element.js` builds the expression of the `value` attribute a second time for the `checked` attribute, for radio buttons and checkboxes. [[ref:sec-annex-f-boundary-pending-twice]] and [[ref:sec-annex-f-dynamic-component-server-twice]] are the same mistake in other places.
- Upstream: no issue searched for. The code is the same on main at commit b7d22d3f1; the test was not run there.

#### An asynchronous render does not wait for the script of every component {#sec-annex-f-ssr-script-not-awaited}

Violates [[ref:async.ssr.error-rejects]], [[ref:async.ssr.script]]. In production mode, `await render(...)` completes before the asynchronous instance script of a component does, and an exception of that script is lost, when a later sibling component also has an asynchronous script and nothing in the template of the first component depends on its script. This is the wait of step 6 of [[ref:sec-rendercomponent]].

Minimal reproduction (test `18-ssr-hydration/ssr-async-script-siblings`):

`App.svelte`:

```svelte
<script>
	import A from './A.svelte';
	import B from './B.svelte';
	const slow = new Promise((_, reject) => setTimeout(() => reject(new Error('slow failed')), 20));
	slow.catch(() => {});
	const quick = new Promise((r) => setTimeout(r, 5));
</script>

<A promise={slow} />
<B promise={quick} />
```

`A.svelte`:

```svelte
<script>
	let { promise } = $props();
	await promise;
</script>

<p>a</p>
```

`main.svelte.js`:

```js
import { render } from 'svelte/server';
import App from './App.svelte';

export async function run() {
	try {
		await render(App);
		return 'ok';
	} catch (e) {
		return e.message;
	}
}
```

- Expected failures: `18-ssr-hydration/ssr-async-script-siblings`.
- Evidence: The same program rejects with `slow failed` in development mode (test `18-ssr-hydration/ssr-async-script-siblings-dev`). `B.svelte` is `A.svelte` with another text. `Renderer.run` (`internal/server/renderer.js`) assigns the promise of the script steps to `this.promise`, "so that rejections correctly cause rendering to fail" (sveltejs/svelte#17591, commit 5656dd569). In production mode a component that needs no component context is not wrapped in `$$renderer.component(...)`, so siblings share one renderer and the second assignment replaces the first; that this is the cause was read in the source and in the compiled output.
- Upstream: no issue found. Main at commit b7d22d3f1 (after svelte 5.61.1) behaves in the same way.

#### `unresolved_hydratable` is emitted for promises that were awaited or that no entry contains {#sec-annex-f-hydratable-unresolved}

Violates [[ref:api.hydratable.server.unresolved]]. The warning is emitted in two cases in which no hydratable value was left unused: when the instance script awaited the promise and nothing in the template waits for the rest of the script, and when `hydratable` threw because the value, which also contains a pending promise, is not serializable, so that there is no entry for the key.

Minimal reproduction (test `18-ssr-hydration/hydratable-server-unresolved-awaited-script`):

`main.svelte`:

```svelte
<script>
	import { hydratable } from 'svelte';
	await hydratable('k', () => new Promise((r) => setTimeout(() => r('v'), 5)));
</script>

<p>x</p>
```

- Expected failures: `18-ssr-hydration/hydratable-server-unresolved-awaited-script`, `18-ssr-hydration/hydratable-server-unresolved-awaited-script-dev`, `18-ssr-hydration/hydratable-server-unresolved-no-entry`.
- Evidence: The message says that a part of the value "was not used during the render", and in the first case it was. With `const v = await hydratable(...)`, or with the promise awaited in the template, there is no warning. `encode` (`internal/server/hydratable.js`) removes a promise from the list of unresolved promises at the end of a chain of `then`, `catch` and `finally`, a few microtasks after it has settled, and the content can be complete before that (read in the source). It adds the promise to the list before `devalue` throws for another part of the value, and does not remove it then.
- Upstream: no issue found; the code dates from sveltejs/svelte#17154 (commit c2a110cd8). Main at commit b7d22d3f1 (after svelte 5.61.1) behaves in the same way.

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

#### Spread properties of customized built-in elements are not assigned to setters {#sec-annex-f-ce-spread-is}

Violates [[ref:ce.data.is-attribute]], [[ref:ce.data.spread]]. On a regular element with an `is` attribute, an attribute is assigned to the property setter of the custom element, but a spread property with the same name and a string value is set as an attribute. When the property becomes undefined or null, or disappears, the setter is not called either, although a number or an object was assigned to it before (test `19-custom-elements/data-spread-customized-built-in-nullish`: `{ foo: 1 }` and then `{}` does not assign null to `foo`).

Minimal reproduction (test `19-custom-elements/data-spread-customized-built-in`):

```svelte
<script module>
	if (typeof customElements !== 'undefined' && !customElements.get('fancy-spread-button')) {
		customElements.define(
			'fancy-spread-button',
			class extends HTMLButtonElement {
				set label(value) {
					this.textContent = value;
				}
			},
			{ extends: 'button' }
		);
	}
</script>

<button is="fancy-spread-button" label="attribute"></button>
<button is="fancy-spread-button" {...{ label: 'spread' }}></button>
```

- Expected failures: `19-custom-elements/data-spread-customized-built-in`, `19-custom-elements/data-spread-customized-built-in-nullish`.
- Evidence: The code for spreads (`set_attributes` in `dom/elements/attributes.js`) recognizes a custom element by its tag name, assigns to a setter of another element only values that are not strings, and removes the attribute for undefined and null.
- Upstream: reported in sveltejs/svelte#19034 (open).

#### An `is` attribute without a value makes an element depend on earlier elements {#sec-annex-f-ce-is-valueless-cache}

Violates [[ref:ce.data.undefined-object]], [[ref:ce.data.is-attribute]]. An object is assigned as a property of `<section is={undefined} foo={object}>`, unless a number was applied to an attribute such as `tabindex` of an ordinary `section` anywhere in the application before: the element then gets the attribute `foo="[object Object]"`.

Minimal reproduction (test `19-custom-elements/data-is-valueless-after-ordinary`; without the first `section` the second one gets the property):

```svelte
<script>
	let shown = $state(false);
	const object = {};
</script>

<section tabindex={shown ? 1 : 0}></section>
{#if shown}<section is={undefined} foo={object}></section>{/if}
<button onclick={() => (shown = true)}>show</button>
```

- Expected failures: `19-custom-elements/data-is-valueless-after-ordinary`.
- Evidence: `set_custom_element_data` (`dom/elements/attributes.js`) takes an element as defined when `setters_cache` has an entry for its name. `get_setters` fills this cache for ordinary elements too, for example when `set_attribute` applies a value that is not a String. The result for one element depends on unrelated elements that were rendered before. Found by the Lean model of package 19-custom-elements-07.
- Upstream: not looked up. The code is the same on main at commit b7d22d3f1 (from reading).

#### The name `constructor` is taken for an existing entry {#sec-annex-f-ce-constructor-name}

Violates [[ref:ce.lifecycle.unknown-attributes]], [[ref:ce.lifecycle.attributes]], [[ref:ce.class.observed-attributes]]. An attribute named `constructor` is not passed to the instance of a custom element, and a declared prop named `constructor` that the `props` configuration does not list is missing from the props definition, so its attribute is not observed. The second case concerns every name of a property of `Object.prototype`, for example `toString` (test `19-custom-elements/compile-props-inherited-name`).

Minimal reproduction (test `19-custom-elements/class-observed-attributes-constructor`):

`main.svelte`:

```svelte
<script>
	import './Child.svelte';
</script>
```

`Child.svelte`:

```svelte
<svelte:options customElement="ce-t-observed-constructor" />

<script>
	let { constructor, a } = $props();
</script>

{constructor}{a}
```

- Expected failures: `19-custom-elements/lifecycle-attribute-constructor [client]`, `19-custom-elements/class-observed-attributes-constructor [client]`, `19-custom-elements/compile-props-inherited-name [client]`.
- Evidence: Both places test the presence of a name on an ordinary object, which inherits `constructor` from `Object.prototype`: `name in this.$$d` in `connectedCallback` (`custom-element.js`) and `ce_props[key]` in `transform-client.js` (sveltejs/svelte#14084, commit 7d11fa8da). An attribute named `__proto__` is lost in the same way (not tested). Every other attribute name works, because attribute names of HTML elements are lowercased; for declared props every inherited name is affected.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### State variables in `shadow` and `extend` give the internal signal {#sec-annex-f-ce-config-state}

Violates [[ref:ce.compile.config-scope]]. In the `shadow` and `extend` expressions of a custom element configuration, a reference to a reassigned state variable or a derived of the module script gives the internal signal object instead of its value. `extend: mixin` throws `extend is not a function` when the module is evaluated, `shadow: { mode }` passes an object as `mode` to `attachShadow`, which rejects it, and an assignment in a method of the class returned by `extend` replaces the signal, so the template is not updated.

Minimal reproduction (test `19-custom-elements/compile-config-scope-extend-state`):

`main.svelte`:

```svelte
<script>
	import './Child.svelte';
</script>
```

`Child.svelte`:

```svelte
<svelte:options customElement={{ tag: 'ce-t-config-scope-extend-state', extend: mixin }} />

<script module>
	let mixin = $state.raw(
		(C) =>
			class extends C {
				greet() {
					return 'hi';
				}
			}
	);

	export function reset() {
		mixin = null;
	}
</script>

<p>child</p>
```

- Expected failures: `19-custom-elements/compile-config-scope-extend-state [client]`, `19-custom-elements/compile-config-scope-extend-state-write [client]`, `19-custom-elements/compile-config-scope-shadow-state [client]`.
- Evidence: `transform-client.js` passes `ce.shadow` and `ce.extend` of the syntax tree to the output without visiting them, so references to signals are not transformed. A plain variable of the module script works. The omission dates from commit fe8a9ce31 for `extend` and from sveltejs/svelte#17088 (commit 0cbf718ae) for `shadow`; the discussion of neither was reviewed, and the documentation does not mention state in these expressions.
- Upstream: no issue found. The compiled output has the same form on main at commit b7d22d3f1; the tests were not run there.

#### An accessor set to undefined evaluates the untransformed fallback expression {#sec-annex-f-ce-accessor-fallback}

Violates [[ref:ce.compile.accessor-fallback]], [[ref:ce.prop.set-sync]], [[ref:props.fallback.memo]]. When the accessor of a prop is set to undefined and the fallback expression reads a state variable, a derived, another prop or a store, the prop gets the internal signal or getter function, or a value computed from it, instead of the fallback value. The expression is also evaluated again at every such assignment, so with a fallback such as `[]` the prop gets a new array although it has a fallback value already.

Minimal reproduction (a component compiled with `customElement: true`; test `19-custom-elements/compile-accessor-fallback-expression`):

```svelte
<script>
	let base = $state(1);
	let { a = 1, b = a + 1, c = base * 10 } = $props();

	export function inc() {
		base += 1;
	}
</script>

<p>{b} {c}</p>
```

After `instance.b = undefined`, `instance.b` is the source text of a function followed by `1` instead of `2`; after `instance.c = undefined`, `instance.c` is `NaN` instead of `10`.

- Expected failures: `19-custom-elements/compile-accessor-fallback-expression`, `19-custom-elements/compile-accessor-fallback-memo`, `90-formal-pkg-19-custom-elements-05/defect-accessor-fallback-expression`.
- Evidence: `transform-client.js` generates `set c($$value = base * 10)` from `binding.initial`, the expression before the visitors replace reads of signals, whereas the declaration has `() => $.get(base) * 10`. The parameter default was introduced by sveltejs/svelte#10797 (commit a339c28bb), whose purpose is that a prop gets its fallback value every time it is undefined.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (from reading).

#### Hydration keeps the attribute of a custom element whose client value is undefined {#sec-annex-f-ce-hydration-undefined}

Violates [[ref:hydrate.attribute.repair]], [[ref:ce.data.hydration]], [[ref:ce.data.undefined-primitive]], [[ref:ce.data.spread]]. When the server rendered an attribute of a custom element and its value on the client is undefined, hydration does not remove the attribute. This concerns every attribute that is not assigned to a property setter, also one that comes from a spread attribute. With null the attribute is removed, and on an element that is not a custom element undefined removes it too.

Minimal reproduction (test `19-custom-elements/data-hydrate-undefined`): render this component on the server with `value = () => 'server'` and hydrate the output with `value = () => undefined`:

```svelte
<script>
	let { value } = $props();
	const v = value();
	const spread = { foo: v };
</script>

<x-undefined-hydrate foo={v}></x-undefined-hydrate>
<x-undefined-hydrate {...spread}></x-undefined-hydrate>
<p foo={v}></p>
```

After hydration both custom elements still have `foo="server"`, and the paragraph has no attribute.

- Expected failures: `19-custom-elements/data-hydrate-undefined [hydrate]`, and the generated test `90-formal-pkg-19-custom-elements-08/defect-hydration-undefined [hydrate]`.
- Evidence: `set_custom_element_data` and `set_attributes` (`dom/elements/attributes.js`) turn hydration mode off for a custom element before they call `set_attribute`, which reads the attribute of the server only in that mode. Its record of the last value is then empty, undefined equals it, and the function returns. `set_attributes` tests for a server attribute whose client value is undefined (`value === undefined && has_attribute(element, key)`), but the call of `set_attribute` that follows does nothing.
- History: hydration mode is turned off for custom elements since sveltejs/svelte#15217 (commit 3b7066f5c), so that the blocks of a Svelte custom element do not run in hydration mode.
- Upstream: no issue found; `set_custom_element_data` turns hydration mode off in the same way on main at commit b7d22d3f1 (read, not run). Found by the Lean model of package 19-custom-elements-08.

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

#### A `SvelteDate` method stops updating when its first reader is destroyed {#sec-annex-f-date-first-reader-destroyed}

Violates [[ref:lib.reactivity.date.shared]]. The derived of a reading method belongs to the effect in which the method was first called without arguments. After that effect is destroyed, the method returns its last value to every caller, no reaction that called it runs again, and `derived_inert` is emitted.

Minimal reproduction (click `hide`, then `set`; the second paragraph keeps 0):

```svelte
<script>
	import { SvelteDate } from 'svelte/reactivity';

	const date = new SvelteDate(0);
	let first = $state(true);
</script>

{#if first}<p>{date.getTime()}</p>{/if}
<p>{date.getTime()}</p>
<button onclick={() => (first = false)}>hide</button>
<button onclick={() => date.setTime(5)}>set</button>
```

- Expected failures: `90-formal-pkg-20-stdlib-reactivity-05/shared-first-effect-destroyed`, `90-formal-pkg-20-stdlib-reactivity-05/shared-first-derived-destroyed`.
- Evidence: `date.js` sets the active reaction to that of the construction, but `derived` (`deriveds.js`) stores the active effect as the parent. Introduced by sveltejs/svelte#17921, commit 0e9e76f29. The comment in `date.js` asks for a derived created together with the instance.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### The first reader of a `SvelteDate` created in a derived does not update {#sec-annex-f-date-created-in-derived}

Violates [[ref:lib.reactivity.date.shared]]. When the instance was created while a derived was evaluated, the reaction that calls a reading method first does not depend on it. Other reactions that call it later do. The same happens when the instance was created by an effect that is still running, and an effect nested in it (`$effect.pre`) calls the method first.

Minimal reproduction (click `set`; the paragraph keeps 0):

```svelte
<script>
	import { SvelteDate } from 'svelte/reactivity';

	let start = $state(0);
	const date = $derived(new SvelteDate(start));
</script>

<p>{date.getTime()}</p>
<button onclick={() => date.setTime(5)}>set</button>
```

- Expected failures: `90-formal-pkg-20-stdlib-reactivity-05/shared-created-in-derived`, `90-formal-pkg-20-stdlib-reactivity-05/shared-first-in-nested-effect`.
- Evidence: `push_reaction_value` (`runtime.js`) adds the derived to the sources of the current run because the active reaction, set by `date.js`, is a derived or a running effect; `get` then records no dependency. Introduced by sveltejs/svelte#15564, commit d2e79326c.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### An effect that writes its own `SvelteMap` runs again if a derived read the key first {#sec-annex-f-instance-source-nested}

Violates [[ref:lib.reactivity.owned.effect]]. An effect creates a `SvelteMap` or a `SvelteSet`, and a run nested in it (a derived that it reads, or a child effect) is the first to read a key. The source of the key then belongs to no run, so the effect depends on it when it reads the key itself, and its own write schedules it again. The same happens if the effect does not read the key itself but reads the instance through a derived that was created outside the effect. Without the derived, or with a `SvelteDate`, the effect runs once.

Minimal reproduction (test `20-stdlib-reactivity/map-owned-in-effect-derived`; the flush throws `effect_update_depth_exceeded`):

```svelte
<script>
	import { SvelteMap } from 'svelte/reactivity';

	$effect(() => {
		const map = new SvelteMap([['a', 1]]);
		const first = $derived(map.get('a'));
		console.log(first, map.get('a'));
		map.set('a', 5);
	});
</script>
```

- Expected failures: `20-stdlib-reactivity/map-owned-in-effect-derived`, `90-formal-pkg-20-stdlib-reactivity-04/owned-effect-nested-read-map`, `90-formal-pkg-20-stdlib-reactivity-04/owned-effect-nested-read-set`, `90-formal-pkg-20-stdlib-reactivity-04/owned-effect-derived-elsewhere-map`, `90-formal-pkg-20-stdlib-reactivity-04/owned-effect-derived-elsewhere-set`.
- Evidence: `#source` in `reactivity/map.js` and `set.js` compares the current `update_version` with the one of the construction, so it tests whether the current run is the creation run, not whether the creation run is in progress. sveltejs/svelte#16239 (commit c9098bcaa) introduced it so that such a source "will not be a dependency of the reaction" that created the instance, and the comment on `current_sources` in `runtime.js` says that reading and writing sources that were created within a reaction should not cause a re-run (sveltejs/svelte#15553). `date.js` creates the derived of a method as though it were created together with the instance; the same program with a `SvelteDate` passes (test `20-stdlib-reactivity/date-owned-in-effect-derived`).
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (from reading).

#### A derived that creates a subscriber is evaluated without end after an exception {#sec-annex-f-subscriber-after-error}

Violates [[ref:reactivity.inv.termination]], [[ref:lib.reactivity.subscriber.update]]. After an exception of an effect ended a flush, the next flush that updates a derived that creates its own subscriber (with `createSubscriber`, or through `fromStore`) evaluates the derived again and again and never returns.

Minimal reproduction (test `20-stdlib-reactivity/subscriber-in-derived-after-error`, which ends the loop with an exception after 100 evaluations):

```svelte
<script>
	import { createSubscriber } from 'svelte/reactivity';

	let failing = $state(false);
	let value = 0;
	let evaluations = 0;
	const updates = new Set();

	$effect(() => {
		if (failing) throw new Error('boom');
	});

	const text = $derived.by(() => {
		// without this line the reference never returns from flushSync
		if (++evaluations > 100) throw new Error('endless loop');
		const subscribe = createSubscriber((update) => {
			updates.add(update);
			return () => updates.delete(update);
		});
		subscribe();
		return value;
	});
</script>

<p>{text}</p>
<button onclick={() => (failing = true)}>fail</button>
<button
	onclick={() => {
		value += 1;
		for (const update of [...updates]) update();
	}}>update</button>
```

After `fail` and a `flushSync()` that throws `boom`, `update` and `flushSync()` do not terminate. Without `fail`, or with one subscriber created outside the derived, the update evaluates the derived once.

- Expected failures: `20-stdlib-reactivity/subscriber-in-derived-after-error`.
- Evidence: The batch whose flush the exception ended stays in the list of batches, so later flushes take the paths for several batches (the NOTE on that list in [[ref:sec-reactivity-scheduling]], and [[ref:sec-annex-f-model-retained]]), which keep the edges of a derived to the subscribers of its earlier evaluations. Each evaluation makes a new subscriber and ends the subscription of the previous one, whose version then changes (step 2.c.iii.1.b.iii of [[ref:sec-createsubscriber-function]]). That these retained edges cause the loop is inferred from the code, not traced. The test `20-stdlib-reactivity/fromstore-derived-read-untracked-first` runs in a process of its own because of this loop. Found by the Lean model of package 20-stdlib-reactivity-06.
- Upstream: not looked up. sveltejs/svelte#19265 reports an endless loop with a fork ([[ref:sec-annex-f-unclear]]), which may have the same cause.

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
- Upstream: `Tween` is corrected by sveltejs/svelte#19801, commit 6d0a7281a, after svelte 5.61.1; the two tests of the legacy `tweened` store still fail.

#### A `Spring` keeps the shape of its current value {#sec-annex-f-spring-shape}

Violates [[ref:lib.motion.spring.shape]], [[ref:lib.motion.spring.settle]]. When the target of a `Spring` has array elements or object properties that the current value does not have, they never appear in `current`; when it has fewer, the missing ones become `NaN` and the spring does not settle. If a missing one is a value that cannot be animated, such as a String, the first frame throws an `Error`: `new Spring([1, 'a'])` with `set([2])` ([[ref:lib.motion.spring.invalid-type]]).

Minimal reproduction (test `21-stdlib-motion/spring-target-shape`):

```js
const spring = new Spring([1]);
spring.set([10, 2]);
// spring.current ends as [10]
```

- Expected failures: `21-stdlib-motion/spring-target-shape`, `21-stdlib-motion/spring-dropped-component-type`, and the generated tests `90-formal-stdlib-full/spring-value-000 [client]`, `90-formal-stdlib-full/spring-value-001 [client]`, `90-formal-stdlib-full/spring-value-002 [client]`, `90-formal-stdlib-full/spring-value-003 [client]`, `90-formal-stdlib-full/spring-value-004 [client]`, `90-formal-stdlib-full/spring-value-005 [client]`, `90-formal-stdlib-full/spring-value-006 [client]`, `90-formal-stdlib-full/spring-value-007 [client]`, `90-formal-stdlib-full/spring-value-008 [client]`, `90-formal-stdlib-full/spring-value-009 [client]`, `90-formal-stdlib-full/spring-value-010 [client]`, `90-formal-stdlib-full/spring-value-011 [client]`.
- Evidence: `tick_spring` (`motion/spring.js`) maps over the current value. This document had transcribed it.
- Upstream: reported in sveltejs/svelte#19917 (open); sveltejs/svelte#19918 (open) corrects it.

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

#### The function returned by `on` uses the renderer that is current {#sec-annex-f-renderer-on-off}

Violates [[ref:renderer.event.on]]. The function that `on` returned calls the `removeEventListener` of the renderer that is current when it is called, not of the one that added the listener. When none is current (in an event handler, a timer or a host callback) it calls the DOM method of the node, which is a TypeError when the node has no such method. When another custom renderer is current, that one gets the call. The renderer that added the listener keeps it.

Minimal reproduction (test `22-custom-renderers/event-on-remove-renderer`):

```svelte
<svelte:options customRenderer="./renderer.js" />
<script>
	import { on } from 'svelte/events';
	let { offs } = $props();
	const action = (element) => {
		offs.push(on(element, 'foo', () => {}, { capture: true }));
	};
</script>
<box use:action></box>
```

After the mount, `offs[0]()` throws `target.removeEventListener is not a function`.

- Expected failures: `22-custom-renderers/event-on-remove-renderer`.
- Evidence: `remove_event_listener` (`dom/operations.js`) reads `current_renderer` when it is called. `create_event` (`dom/elements/events.js`) keeps whether there was a renderer, because it "will be null when the event actually fires", as a comment there says. Found by the Lean model of package 22-custom-renderers-05.
- Upstream: reported in sveltejs/svelte#19519 (open), which names the cleanup function too; sveltejs/svelte#19521 (open) proposes a correction (not run). The code is the same on main at commit b7d22d3f1 (from reading).

#### `mount` in a custom renderer component uses the renderer of the caller {#sec-annex-f-renderer-mount-current}

Violates [[ref:renderer.cross.mount-dom-target]], [[ref:renderer.mount.class-component]], [[ref:sec-mount]]. When `mount` without the `renderer` option, or `createClassComponent`, is called while a custom renderer is current (in the script or an effect of a custom renderer component), the operations of that renderer get the DOM target. The renderer throws for the DOM node, or the target stays empty. This holds for a component that renders to the DOM and for one with the same custom renderer.

Minimal reproduction (test `22-custom-renderers/mount-dom-target-inside-custom-effect`):

`Scene.svelte`, mounted with its renderer, and with a component whose content is `<p>overlay</p>` and a DOM element as props:

```svelte
<svelte:options customRenderer="./renderer.js" />
<script>
	import { mount } from 'svelte';
	let { component, target } = $props();
	$effect(() => {
		mount(component, { target });
	});
</script>
<box></box>
```

- Expected failures: `22-custom-renderers/mount-dom-target-inside-custom-effect`, `22-custom-renderers/mount-custom-in-dom-target-inside-custom-script`, `22-custom-renderers/class-component-inside-custom-effect`.
- Evidence: `_mount` (`internal/client/render.js`) sets the current renderer only when `options.renderer` is given. For a call without it, `_mount_inner` adds the delegated listeners to the target as to a DOM node, and the types of `mount` require a `Document`, an `Element` or a `ShadowRoot`. Components called with `new` ([[ref:renderer.mount.class-component-new]]) set the renderer before they call `createClassComponent`, so a correction must keep it for them. Found by the Lean model of package 22-custom-renderers-09.
- Upstream: no issue found. The tests were not run on main; `_mount` has the same condition there (commit b7d22d3f1, from reading).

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

- Expected failures: `91-legacy/create-class-component-sync-false`, `90-formal-pkg-91-annex-b-legacy-14/defect-sync-false`.
- Evidence: The option was added by sveltejs/svelte#12970 so that the flush can be omitted (for sveltejs/kit#12248); a later comment there reports the inverted condition.
- Upstream: no issue found.

#### `$on` of a mounted component throws for a type of the `events` option {#sec-annex-f-mount-on-events-type}

Violates [[ref:legacy.api.v4.mount-on]]. With `compatibility.componentApi: 4`, `$on(type, fn)` of the object returned by `mount` throws a `TypeError` when the `events` option of `mount` has a function for `type`.

Minimal reproduction (test `91-legacy/component-api-4-mount-on-events-option`):

```js
const instance = mount(Child, { target, events: { ping: () => {} } });
instance.$on('ping', () => {});
// TypeError: $$props.$$events[event_name].push is not a function
```

- Expected failures: `91-legacy/component-api-4-mount-on-events-option`, `90-formal-pkg-91-annex-b-legacy-10/defect-mount-on-same-type`.
- Evidence: `add_legacy_event_listener` (`dom/legacy/misc.js`) calls `push` on the entry for the type. The entry is an array for `on:` directives, but the function itself for the `events` option; `bubble_event` and `createEventDispatcher` handle both forms. Found by the Lean model of package 91-annex-b-legacy-10.
- Upstream: no issue found. The function is the same on main at commit b7d22d3f1 (after svelte 5.61.1) (from reading).

#### Event types that are names of properties of `Object.prototype` {#sec-annex-f-event-type-prototype}

Violates [[ref:legacy.dispatcher.options]], [[ref:legacy.api.v4.on]]. For an event type such as `constructor` or `toString`, the inherited function counts as a listener: a dispatcher of an instance without listeners reads its options argument, so `null` options throw a `TypeError`, and `$on` throws a `TypeError`.

Minimal reproduction (test `91-legacy/event-type-object-prototype-on`):

```js
const instance = createClassComponent({ component: Child, target });
instance.$on('constructor', () => {});
// TypeError: this.#events[event].push is not a function
```

- Expected failures: `91-legacy/event-type-object-prototype`, `91-legacy/event-type-object-prototype-on`, `90-formal-pkg-91-annex-b-legacy-10/defect-prototype-type`, `90-formal-pkg-91-annex-b-legacy-10/defect-prototype-type-on`.
- Evidence: `createClassComponent` (`legacy/legacy-client.js`) creates the listener map as `{}`, and `$on` and `createEventDispatcher` look the type up in it. Svelte 4 kept its callbacks in an object without a prototype (`blank_object()` in `Component.js`, from reading). The same confusion is listed for other names in [[ref:sec-annex-f-bind-prototype-name]]. Found by the Lean model of package 91-annex-b-legacy-10.
- Upstream: no issue found. The code is the same on main at commit b7d22d3f1 (after svelte 5.61.1) (from reading).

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

- Expected failures: `91-legacy/let-destructure-default [client]`, `91-legacy/let-destructure-default [hydrate]`, `91-legacy/let-destructure-rest [client]`, `91-legacy/let-destructure-rest [hydrate]`, and the generated tests `90-formal-pkg-91-annex-b-legacy-12/defect-let-destructure-defaults` and `90-formal-pkg-91-annex-b-legacy-12/defect-let-destructure-rest`, each `[client]` and `[hydrate]`.
- Evidence: The server supports them; Svelte 4 rejected some forms (`invalid-let`), so rejecting would be another remedy, but Svelte 5 has no error for them. The helper that collects the identifiers (`extract_identifiers_from_destructuring`, commit fe8a9ce31) is marked as incomplete and lacks a case for each form; comments nearby say that the pattern cannot contain spread elements, although object rest is collected. In experiments, a case for rest fixed only the rest test and a case for defaults only the default test.
- Upstream: no issue found.

#### A slot prop name that is not an identifier breaks `let:` on the client {#sec-annex-f-let-hyphen}

Violates [[ref:legacy.let.rename]], [[ref:legacy.let.syntax]]. For `let:data-x={y}` the client reads `$$slotProps.data-x`, a subtraction, and throws `ReferenceError: x is not defined`.

Minimal reproduction (test `90-formal-pkg-91-annex-b-legacy-12/defect-let-name-hyphen`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child let:data-x={y}>{y}</Child>
```

`Child.svelte`:

```svelte
<p><slot data-x="x" /></p>
```

- Expected failures: `90-formal-pkg-91-annex-b-legacy-12/defect-let-name-hyphen [client]`, `90-formal-pkg-91-annex-b-legacy-12/defect-let-name-hyphen [hydrate]`.
- Evidence: The server renders `x`: it quotes the name. `LetDirective.js` (`3-transform/client/visitors`) builds the member access with the name of the directive as an identifier. A slot element can have such an attribute, as every element.
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1; the tests were not run there.

#### A legacy-mode snippet does not follow the slot props that it reads from its parameter {#sec-annex-f-snippet-parameter-member}

Violates [[ref:legacy.slot.interop-snippet]]. In a marked legacy component, `{props.v}` in a snippet block that fills a slot keeps its first value when the slot prop `v` changes.

Minimal reproduction (test `90-formal-pkg-91-annex-b-legacy-12/defect-interop-snippet-legacy`):

`main.svelte`:

```svelte
<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child>{#snippet item(props)}{props.v}{/snippet}</Child>
```

`Child.svelte`:

```svelte
<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<p><slot name="item" v={n} /></p><button onclick={() => { n += 1 }}>x</button>
```

- Expected failures: `90-formal-pkg-91-annex-b-legacy-12/defect-interop-snippet-legacy [client]`, `90-formal-pkg-91-annex-b-legacy-12/defect-interop-snippet-legacy [hydrate]`.
- Evidence: With `{#snippet item({ v })}`, with a `let:` directive and in a runes-mode parent the expression is updated, and with 5.34.3 this form was too (from its compiled output). Since sveltejs/svelte#16100 (commit b224c3fb4), `build_expression` (`3-transform/client/visitors/shared/utils.js`) reads the member untracked; it reads the properties of the values of props, imports and `template` bindings before that, but not those of snippet parameters, so nothing depends on the getter of the slot prop. The maintainers call it expected that a marked legacy component does not follow state created with runes in other modules (sveltejs/svelte#17677, sveltejs/svelte#16203); here both components are in legacy mode and no rune is used.
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1; the tests were not run there.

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

- Expected failures: `91-legacy/props-export-class-specifier [client]`, `91-legacy/props-export-class-specifier [hydrate]`, `90-formal-pkg-91-annex-b-legacy-08/defect-specifier-class`.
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

#### Functions used as legacy state crash the component {#sec-annex-f-mutated-function}

Violates [[ref:legacy.state.mutation]]. A function declaration that is mutated and referenced in the template is read as a source that is never created, so the client throws.

Minimal reproduction (test `91-legacy/state-mutated-function`):

```svelte
<script>
	function counter() {}
	counter.n = 1;
</script>

<button on:click={() => (counter.n += 1)}>{counter.n}</button>
```

- Expected failures: `91-legacy/state-mutated-function [client]`, `91-legacy/state-mutated-function [hydrate]`.
- Evidence: The same symptom as for classes ([[ref:sec-annex-f-each-class]]); sveltejs/svelte#17431 corrected functions in each collections only.
- Upstream: no issue found.

#### A binding that an immutable component only mutates is read as an internal object {#sec-annex-f-immutable-mutated}

Violates [[ref:legacy.immutable.equality]], [[ref:legacy.state.equality]]. In a legacy component with the `immutable` option, a binding whose object is mutated but which is never assigned has an internal signal object instead of its value: a text that reads a member of it is empty, and an access to a deeper member throws a TypeError. The server renders the component correctly, and so does the client without `immutable`.

Minimal reproduction (test `91-legacy/immutable-mutated-not-assigned`):

```svelte
<svelte:options immutable />
<script>
	let o = { n: 1 };
	const list = [{}];
	list[0].n = 1;
</script>

<p>{o.n}</p>
<p>{list[0].n}</p>
<button on:click={() => { o.n = 2; }}>mutate</button>
```

The mount throws `Cannot set properties of undefined`. Without `list`, the first paragraph is empty.

- Expected failures: `91-legacy/immutable-mutated-not-assigned [client]`, `91-legacy/immutable-mutated-not-assigned [hydrate]`.
- Evidence: The declaration creates a source, but `is_state_source` (`3-transform/client/utils.js`) is false for a binding of an immutable component that is not reassigned, so its reads are not transformed. In runes mode, for which the condition is right, such a binding is not declared as a source. Found by the Lean model of package 91-annex-b-legacy-07.
- Upstream: not looked up. The code is the same on main at commit b7d22d3f1 (from reading).

#### A `slot` element in a top-level snippet crashes {#sec-annex-f-snippet-slot-hoisted}

Violates [[ref:legacy.slot.default]], [[ref:legacy.slot.props]]. A top-level snippet that contains a `slot` element and refers to nothing of the instance is moved to the module, where the generated code reads `$$props`, so rendering throws a ReferenceError (`$$props is not defined`).

Minimal reproduction (test `91-legacy/slot-in-top-level-snippet`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child let:x><b>{x}</b></Child>
```

`Child.svelte`:

```svelte
{#snippet content()}<slot x={1} />{/snippet}

<svelte:component this={content} />
```

- Expected failures: `91-legacy/slot-in-top-level-snippet`.
- Evidence: `can_hoist_snippet` (`2-analyze/visitors/SnippetBlock.js`) does not take the `slot` element for a reference to the instance.
- Upstream: reported in sveltejs/svelte#19432 (open).

#### The default of a legacy prop comes back when the prop was not read {#sec-annex-f-legacy-default-unread}

Violates [[ref:legacy.props.default-not-restored]]. When the parent passes `undefined`, then a value, then `undefined` again, and the child did not read the prop while it had the value, the prop has its default value again.

Minimal reproduction (test `91-legacy/props-default-not-restored-unread`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
	let p = undefined;
	let show = false;
</script>

<Child {p} {show} />
<button on:click={() => (p = 'given')}>give</button>
<button on:click={() => (p = undefined)}>clear</button>
<button on:click={() => (show = true)}>show</button>
```

`Child.svelte`:

```svelte
<script>
	export let p = 'default';
	export let show;
</script>

{#if show}<p>{p}</p>{/if}
```

After the three buttons are clicked in order, the paragraph contains `default`.

- Expected failures: `91-legacy/props-default-not-restored-unread [client]`, `91-legacy/props-default-not-restored-unread [hydrate]`.
- Evidence: The documentation of legacy mode says that a prop does not revert to its initial value when the parent changes it from a defined value to `undefined`. The reference clears the default only in the getter of the prop (`prop` in `client/reactivity/props.js`), whose comment calls this "the easiest way to model this". Not reviewed a second time.
- Upstream: no issue found.

#### Lifecycle callbacks do not run when a component assigns its own prop {#sec-annex-f-lifecycle-own-prop}

Violates [[ref:legacy.lifecycle.triggers]], [[ref:legacy.lifecycle.update-signals]]. When a legacy component assigns or mutates a prop that the parent did not bind, its template is updated but its `beforeUpdate` and `afterUpdate` callbacks do not run. They run for other legacy state, and for a prop that the parent bound.

Minimal reproduction (test `91-legacy/lifecycle-own-prop-assignment`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<Child {n} />
```

`Child.svelte`, whose button is clicked:

```svelte
<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let n;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<button on:click={() => (n = 10)}>{n}</button>
```

- Expected failures: `91-legacy/lifecycle-own-prop-assignment [client]`, `91-legacy/lifecycle-own-prop-assignment [hydrate]`, `91-legacy/lifecycle-own-prop-mutation [client]`, `91-legacy/lifecycle-own-prop-mutation [hydrate]`, `90-formal-pkg-91-annex-b-legacy-07/bind [client]`, `90-formal-pkg-91-annex-b-legacy-07/bind [hydrate]`, `90-formal-pkg-91-annex-b-legacy-07/immutable-child [client]`, `90-formal-pkg-91-annex-b-legacy-07/immutable-child [hydrate]`, `90-formal-pkg-91-annex-b-legacy-07/local-assignment [client]`, `90-formal-pkg-91-annex-b-legacy-07/local-assignment [hydrate]`, `90-formal-pkg-91-annex-b-legacy-07/mutation-unbound [client]`, `90-formal-pkg-91-annex-b-legacy-07/mutation-unbound [hydrate]`, `90-formal-pkg-91-annex-b-legacy-07/random-03 [client]`, `90-formal-pkg-91-annex-b-legacy-07/random-03 [hydrate]`, `90-formal-pkg-91-annex-b-legacy-07/random-13 [client]`, `90-formal-pkg-91-annex-b-legacy-07/random-13 [hydrate]`, `90-formal-pkg-91-annex-b-legacy-07/random-20 [client]`, `90-formal-pkg-91-annex-b-legacy-07/random-20 [hydrate]`, `90-formal-pkg-91-annex-b-legacy-13/immutable-chain [client]`, `90-formal-pkg-91-annex-b-legacy-13/local-prop-write [client]`.
- Evidence: A regression of 5.35.0: the tests pass on 5.34.9 and fail on 5.35.0 and 5.62.0 (all run). Commit 11ec907fd ("chore: simplify props", sveltejs/svelte#16270) replaced the `mutable_source` that held the local value, which registers itself in the component context "in case we need to track updates to trigger beforeUpdate/afterUpdate callbacks" (`client/reactivity/sources.js`), by a derived, which does not; its description does not mention the callbacks. Svelte 4 runs them for every invalidated variable of the instance, props included (`make_dirty` and `update` of 4.2.9, read and not run), and the documentation says that `beforeUpdate` "fires before _every_ update". The tests pass when the derived is registered too.
- Upstream: no issue found (web search only).

#### Lifecycle callbacks of an immutable component miss a prop that disappears from a spread {#sec-annex-f-lifecycle-immutable-spread}

Violates [[ref:legacy.lifecycle.immutable-props]], [[ref:legacy.lifecycle.triggers]]. When a property disappears from a spread attribute of an immutable legacy component, the prop becomes undefined and the template is updated, but the `beforeUpdate` and `afterUpdate` callbacks do not run.

Minimal reproduction (test `91-legacy/lifecycle-immutable-spread-removed`):

`main.svelte`, whose second button is clicked:

```svelte
<svelte:options runes={false} />
<script>
	import Child from './Child.svelte';
	let o = { p: 1 };
</script>

<Child {...o} />
<button on:click={() => (o = { p: 2 })}>change</button>
<button on:click={() => (o = {})}>remove</button>
```

`Child.svelte`:

```svelte
<svelte:options runes={false} immutable />
<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let p = undefined;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<p>{p === undefined ? 'none' : p}</p>
```

- Expected failures: `91-legacy/lifecycle-immutable-spread-removed [client]`, `91-legacy/lifecycle-immutable-spread-removed [hydrate]`.
- Evidence: The derived that compares the props (`init` in `client/dom/legacy/lifecycle.js`) loops over the keys that the props object has now, so a key that was removed is not compared with its previous value. The callbacks run in a component that is not immutable, and in an immutable one when the parent passes `p={undefined}` instead (both run). The comparison came with sveltejs/svelte#13526 (commit 6ed3ca380), whose purpose was that the callbacks do not run for the same object. Svelte 4 sets a removed spread property to undefined like any other prop (`get_spread_update` of 4.2.9, read and not run). The test passes when the comparison also visits the previous keys.
- Upstream: no issue searched for; the test also fails on 5.62.0 (run).

#### A shadowing context name stops the invalidation of an each collection {#sec-annex-f-each-item-shadow}

Violates [[ref:legacy.state.each-item-transitive]], [[ref:legacy.state.each-item]], [[ref:legacy.props.each-item]]. When an each block declares a name that also exists in an outer scope, updating an item does not invalidate the dependencies of the implicitly declared binding that the collection expression references.

Minimal reproduction (test `91-legacy/state-each-item-transitive-shadow`):

```svelte
<script>
	let g;
	let items = [{ n: 1 }];
	$: list = items;
	$: console.log(items[0].n);
</script>

{#each list as g}<button on:click={() => g.n++}>{g.n}</button>{/each}
```

- Expected failures: `91-legacy/state-each-item-transitive-shadow [client]`, `91-legacy/state-each-item-transitive-shadow [hydrate]`.
- Evidence: The update works when the context has another name. For a shadowed name, the visitor of each blocks (`3-transform/client/visitors/EachBlock.js`) invalidates the collection (`collection_id`) in place of `transitive_deps`, not in addition to it (sveltejs/svelte#16038).
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### A context name that is the name of an enclosing collection hides it {#sec-annex-f-each-item-enclosing-shadow}

Violates [[ref:legacy.state.each-item-enclosing]]. When the context binding of an enclosing each block has the name of its collection, updating an item of the inner block does not invalidate the collection.

Minimal reproduction (test `91-legacy/state-each-item-enclosing-shadow`):

```svelte
<script>
	let a = [{ items: [{ n: 1 }] }];
	$: console.log(a[0].items[0].n);
</script>

{#each a as a}{#each a.items as x}<button on:click={() => x.n++}>{x.n}</button>{/each}{/each}
<button on:click={() => (a = a)}>r</button>
```

- Expected failures: `91-legacy/state-each-item-enclosing-shadow [client]`, `91-legacy/state-each-item-enclosing-shadow [hydrate]`.
- Evidence: The update works when the names differ. `EachBlock.js` visits the identifiers of the collections of the enclosing blocks in the scope of the inner block, where the name is the context binding.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### An assignment to a member replaces the dependencies of a reactive declaration {#sec-annex-f-reactive-member-dependencies}

Violates [[ref:legacy.state.each-item-transitive]]. When one reactive statement assigns an implicitly declared binding and another one assigns only a member of it, updating an item of the collection does not invalidate the dependencies of the first statement.

Minimal reproduction (test `91-legacy/state-each-item-transitive-member-statement`):

```svelte
<script>
	let k = 0;
	let items = [{ n: 1 }];
	$: list = items;
	$: list.k = k;
	$: console.log(items[0].n);
</script>

{#each list as x}<button on:click={() => x.n++}>{x.n}</button>{/each}
```

- Expected failures: `91-legacy/state-each-item-transitive-member-statement [client]`, `91-legacy/state-each-item-transitive-member-statement [hydrate]`.
- Evidence: Without the second statement the update works. The second statement does not declare the binding, but its dependencies replace the recorded ones.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### Two reactive statements that assign one undeclared name break the server output {#sec-annex-f-reactive-declared-twice}

Violates [[ref:legacy.reactive.implicit-declaration]]. When two reactive statements assign the same undeclared name, the server output declares it twice, which is a `SyntaxError`. The client works.

Minimal reproduction (test `91-legacy/reactive-implicit-two-statements`):

```svelte
<script>
	let a = [1];
	let b = [2];
	$: list = a;
	$: list = b;
</script>

<p>{list[0]}</p>
```

- Expected failures: `91-legacy/reactive-implicit-two-statements [server]`, `91-legacy/reactive-implicit-two-statements [hydrate]`.
- Evidence: `transform-server.js` adds a declarator to `legacy_reactive_declarations` for every assignment of each statement, without checking whether the name has one.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### An assigned item of a keyed each block keeps its old index {#sec-annex-f-each-item-assign-reorder}

Violates [[ref:legacy.state.each-item-assign]]. In a keyed each block without an index whose context identifier is assigned, an iteration that a reorder moved still shows and writes the element at its old index.

Minimal reproduction (test `91-legacy/state-each-item-assign-keyed-reorder`):

```svelte
<script>
	let items = [{ id: 1, n: 1 }, { id: 2, n: 2 }];
</script>

<button on:click={() => (items = [items[1], items[0]])}>r</button>
{#each items as x (x.id)}<button on:click={() => (x = { id: x.id, n: x.n * 10 })}>{x.n}</button>{/each}
<p>{items.map((i) => i.n).join(',')}</p>
```

- Expected failures: `91-legacy/state-each-item-assign-keyed-reorder [client]`, `91-legacy/state-each-item-assign-keyed-reorder [hydrate]`.
- Evidence: It works when the block names an index. The read and the assignment use `collection[$$index]`, and `EachBlock.js` makes the index reactive (`EACH_INDEX_REACTIVE`) only when the block names one; sveltejs/svelte#14208 (commit 53af138d5) corrected the named case.
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### A context binding with a default value is stale after an assignment {#sec-annex-f-each-item-assign-default}

Violates [[ref:legacy.state.each-item-assign]], [[ref:each.context-pattern]]. A context binding with a default value yields its old value when it is read again in the same handler after an assignment, so `n += 1; n += 1` adds 1.

Minimal reproduction (test `91-legacy/state-each-item-assign-default-twice`):

```svelte
<script>
	let items = [{}];
</script>

{#each items as { n = 5 }}<button on:click={() => { n += 1; n += 1; }}>{n}</button>{/each}
```

- Expected failures: `91-legacy/state-each-item-assign-default-twice [client]`, `91-legacy/state-each-item-assign-default-twice [hydrate]`.
- Evidence: Without the default value both increments count. The binding is a memoized derived that the write does not invalidate (cause from reading the source).
- Upstream: no issue searched for; the tests also fail on main at commit b7d22d3f1.

#### `let:` and `slot="default"` do not work together {#sec-annex-f-let-default-slot}

Violates [[ref:legacy.let.default]], [[ref:legacy.let.named-slot]], [[ref:legacy.let.constant]], [[ref:legacy.slot.props-reactive]]. Two cases:

- The `let:` bindings of a component element are not in scope of its child with `slot="default"`. Server rendering refers to an undeclared variable (`ReferenceError`), or to a variable of the script with the same name; the client shows the slot prop but does not update it; and an assignment to the binding is accepted (the client output is then not valid JavaScript).
- A `let:` directive on an element with `slot="default"` gives undefined on the client, because the content is passed as the `children` snippet, whose argument is not the slot props object. The server is correct, and so is `svelte:fragment` with `slot="default"`.

Minimal reproduction (test `91-legacy/let-default-slot-attribute`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child let:v><p slot="default">{v}</p></Child>
```

`Child.svelte`:

```svelte
<script>
	let n = 1;
</script>

<div><slot v={n} /></div>
<button on:click={() => (n += 1)}>+1</button>
```

- Expected failures: `91-legacy/let-default-slot-attribute`, `91-legacy/let-default-slot-attribute-assign`, `91-legacy/let-on-default-slot-element [client]`, `91-legacy/let-on-default-slot-element [hydrate]`, `90-formal-pkg-91-annex-b-legacy-12/defect-let-slot-default [client]`, `90-formal-pkg-91-annex-b-legacy-12/defect-let-slot-default [hydrate]`.
- Evidence: The client and the server disagree in both cases. Svelte 4 supported both: `InlineComponent.js` copied the `let:` directives of the component to the content for `slot="default"`, with the comment "as they are for `slot="default"` only", and its change that hides these bindings from named slots (sveltejs/svelte#6049) kept that. The scope analysis gives every child with a `slot` attribute a scope of its own (`scope.js`, sveltejs/svelte#10395, commit 255693e78); the server replaces the directives of the component by those of the child (`lets[slot_name] = ...` in the server `component.js`, sveltejs/svelte#12611, commit c66d2cfcc); the client passes the content as `children` unless the component or a `svelte:fragment` has a `let:` directive (sveltejs/svelte#12421, commit 51f12d243).
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1; the tests were not run there.

#### `svelte:self` in the content of `svelte:component` is rejected {#sec-annex-f-self-in-svelte-component}

Violates [[ref:legacy.svelte-self.early.placement]]. A `svelte:self` element whose only suitable ancestor is a `svelte:component` element is rejected with `svelte_self_invalid_placement`. In the content of a component it is accepted.

Minimal reproduction (test `91-legacy/svelte-self-in-svelte-component`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<svelte:component this={Child}><svelte:self /></svelte:component>
```

- Expected failures: `91-legacy/svelte-self-in-svelte-component`.
- Evidence: `SvelteSelf.js` of the analysis looks for the ancestor types `IfBlock`, `EachBlock`, `Component` and `SnippetBlock`, and not for `SvelteComponent`. The message says "slots passed to components", and `svelte:component` renders a component. In Svelte 4 (tag `svelte@4.2.9`, `parse/state/tag.js`) a `svelte:component` element had the node type `InlineComponent`, like a component.
- Upstream: no issue searched for. The compiled output is the same on main at commit b7d22d3f1; the test was not run there.

#### `slot="default"` on a component is a duplicate of itself {#sec-annex-f-slot-default-self}

Violates [[ref:legacy.slot-attr.early.default-duplicate]]. A component, `svelte:component`, `svelte:self` or `svelte:element` with `slot="default"` is rejected with `slot_default_duplicate` even if the parent component element has no other child. A regular element and a `svelte:fragment` are accepted.

Minimal reproduction (test `91-legacy/slot-attr-default-component-alone`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child><Child slot="default" /></Child>
```

`Child.svelte`:

```svelte
<slot />
```

- Expected failures: `91-legacy/slot-attr-default-component-alone`, `91-legacy/slot-attr-default-svelte-element-alone`.
- Evidence: The message is "Found default slot content alongside an explicit slot="default"", and there is no such content. The loop over the children in `validate_slot_attribute` (`2-analyze/visitors/shared/attribute.js`) skips only regular elements and `svelte:fragment` elements with a `slot` attribute, so it reports the child that is being validated. The same elements are accepted with any other slot name.
- Upstream: no issue searched for. The compiled output is the same on main at commit b7d22d3f1; the test was not run there.

#### A `svelte:fragment` with siblings in the default slot is misplaced on the client {#sec-annex-f-fragment-siblings}

Violates [[ref:legacy.fragment.default]], [[ref:legacy.slot.default]]. When a `svelte:fragment` without a `slot` attribute has siblings in the default slot content, the client inserts its content at the end of the slot instead of its place, or throws a `TypeError` when it looks for a node after the fragment.

Minimal reproduction (test `90-formal-pkg-91-annex-b-legacy-11/defect-fragment-siblings`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
	let a = 'a';
</script>

<Child>{a}<svelte:fragment><b>b{a}</b></svelte:fragment><i>c{a}</i></Child>
<button onclick={() => { a = 'A' }}>x</button>
```

`Child.svelte`:

```svelte
<p><slot /></p>
```

- Expected failures: `90-formal-pkg-91-annex-b-legacy-11/defect-fragment-siblings [client]`, `90-formal-pkg-91-annex-b-legacy-11/defect-fragment-siblings [hydrate]`.
- Evidence: The server output is correct. `process_children` (`3-transform/client/visitors/shared/fragment.js`) takes a sibling node for the fragment, but the `SvelteFragment` visitor adds no node to the template and appends its content to the anchor of the slot. Svelte 4 rejected a `svelte:fragment` without a `slot` attribute next to other default content ("Found elements without slot attribute when using slot="default""), so an error would be another remedy, but Svelte 5 reports `slot_default_duplicate` only for `slot="default"` and accepts this form.
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1; the tests were not run there.

#### The `let:` names of a `svelte:fragment` are visible to its siblings {#sec-annex-f-fragment-let-scope}

Violates [[ref:legacy.fragment.default]], [[ref:legacy.slot.content-scope]]. The bindings of the `let:` directives of a `svelte:fragment` without a `slot` attribute hide the names of the parent in the other nodes of the default slot content ([[ref:sec-let-directive-scoping]]): the `i` element shows the slot prop.

Minimal reproduction (test `90-formal-pkg-91-annex-b-legacy-11/defect-fragment-let-scope`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
	let v = 'parent';
</script>

<Child><i>{v}</i><svelte:fragment let:v><b>{v}</b></svelte:fragment></Child>
<button onclick={() => { v = 'changed' }}>x</button>
```

`Child.svelte`:

```svelte
<p><slot v="slot prop" /></p>
```

- Expected failures: `90-formal-pkg-91-annex-b-legacy-11/defect-fragment-let-scope [client]`, `90-formal-pkg-91-annex-b-legacy-11/defect-fragment-let-scope [server]`, `90-formal-pkg-91-annex-b-legacy-11/defect-fragment-let-scope [hydrate]`.
- Evidence: The analysis gives the fragment a scope of its own (`scope.js`), so `{v}` beside it refers to the variable of the script, but both transforms declare the bindings in the slot function (`lets.default.push` in the server `component.js`, the `SvelteFragment` visitor of the client). A variable that is never assigned is inlined, and the output is then right. Svelte 4 rejected a `svelte:fragment` next to other default content ([[ref:sec-annex-f-fragment-siblings]]).
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1; the tests were not run there.

#### An expression as `slot` attribute of a slot element crashes the server compiler {#sec-annex-f-slot-expression-server}

Violates [[ref:legacy.slot-attr.slot-element]], [[ref:legacy.slot.forward]]. A component element with a direct child that is a slot element with an expression as `slot` attribute does not compile for the server: `TypeError: Cannot read properties of undefined (reading 'data')`, without an error code.

Minimal reproduction (test `90-formal-pkg-91-annex-b-legacy-11/defect-slot-attribute-expression`):

`Mid.svelte`:

```svelte
<script>
	import Leaf from './Leaf.svelte';
	let n = 'x';
</script>

<Leaf><slot slot={n} /></Leaf>
```

- Expected failures: `90-formal-pkg-91-annex-b-legacy-11/defect-slot-attribute-expression`.
- Evidence: The analysis and the client transform accept it and put the slot element in the default slot (`determine_slot`). `build_inline_component` of the server reads `slot.value[0].data`, but the value of `slot={n}` is not a list. The test `91-legacy/slot-forward-not-validated`, which compiles only for the client, passes.
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1; the tests were not run there.

#### A parameter named `$$slots` conflicts with render tags {#sec-annex-f-slots-shadowed}

Violates [[ref:legacy.slot.early.snippet-conflict]]. A component with a render tag is rejected with `slot_snippet_conflict` when a reference `$$slots` refers to a parameter of a snippet or function, although the component does not use slots.

Minimal reproduction (test `91-legacy/slots-shadowed-render-tag`):

`main.svelte`:

```svelte
{#snippet row($$slots)}{$$slots.a}{/snippet}
{@render row({ a: 'b' })}
```

- Expected failures: `91-legacy/slots-shadowed-render-tag`.
- Evidence: The `Identifier` visitor of the analysis sets `uses_slots` for every reference with the name `$$slots` and does not look at the scope. The compiler accepts the parameter: the same snippet compiles when it is passed to a component instead of being rendered.
- Upstream: no issue searched for. The compiled output is the same on main at commit b7d22d3f1; the test was not run there.

#### A template binding named `$$props` does not shadow the props {#sec-annex-f-dollar-props-shadowed}

Violates [[ref:legacy.props.dollar-props-scope]], [[ref:scope.shadowing]]. In a legacy component, a reference `$$props` to the context of an each block reads the props of the instance. A reference to a snippet parameter of this name throws a `ReferenceError` when the snippet is hoisted to the module.

Minimal reproduction (test `91-legacy/dollar-props-shadowed-each`):

`main.svelte`:

```svelte
<script>
	export let a;
</script>

{#each [{ a: 'inner' }] as $$props}<p>{a} {$$props.a}</p>{/each}
<p>{$$props.a}</p>
```

- Expected failures: `91-legacy/dollar-props-shadowed-each [client]`, `91-legacy/dollar-props-shadowed-each [hydrate]`, `91-legacy/dollar-props-shadowed-each [server]`, `91-legacy/dollar-props-shadowed-snippet [client]`, `91-legacy/dollar-props-shadowed-snippet [hydrate]`, `91-legacy/dollar-props-shadowed-snippet [server]`.
- Evidence: The compiler accepts the declarations, and the same programs work with the name `$$restProps` (generated test `90-formal-pkg-91-annex-b-legacy-03/props-resolution`). The `Identifier` visitors of the client and server transforms replace every reference named `$$props` by `$$sanitized_props` without looking at the scope. A function parameter works (test `91-legacy/dollar-props-shadowed-parameter`), because its declaration is renamed too.
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1 (after svelte 5.61.1); server renders of the tests fail there in the same way.

#### An export specifier with a string literal name is ignored in legacy mode {#sec-annex-f-export-string-name}

Violates [[ref:legacy.props.specifier]], [[ref:legacy.props.declare]], [[ref:legacy.props.unused]]. In a legacy component, `export { a as 'b-c' }` has no effect: `a` is not a prop, so a value passed as `b-c` is ignored, and `export_let_unused` is not emitted. A constant that is exported in this way is not a property of the instance exports object either.

Minimal reproduction (test `91-legacy/props-specifier-string-name`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child b-c="passed" />
```

`Child.svelte`:

```svelte
<script>
	let a = 'default';
	export { a as 'b-c' };
</script>

<p>{a}</p>
```

- Expected failures: `91-legacy/export-let-unused-specifier-string`, `91-legacy/props-specifier-string-name [client]`, `91-legacy/props-specifier-string-name [server]`, `91-legacy/props-specifier-string-name [hydrate]`.
- Evidence: With an identifier as the name, the variable is a prop. In runes mode the same specifier with the string literal gives an export with that name. The loop over the exports in `2-analyze/index.js` skips a specifier unless both of its names are identifiers; the condition came with a dependency update (sveltejs/svelte#14286, commit 320ebd24d) and is not explained there.
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1 (after svelte 5.61.1).

#### An exported binding of a reactive statement crashes the component {#sec-annex-f-export-implicit}

Violates [[ref:legacy.reactive.implicit-declaration]]. When an export specifier names a binding that a reactive statement declares implicitly, the component throws a `ReferenceError` on the client and on the server.

Minimal reproduction (test `91-legacy/reactive-implicit-exported`):

`main.svelte`:

```svelte
<script>
	let n = 1;
	$: double = n * 2;
	export { double };
</script>

<button on:click={() => n++}>{double}</button>
```

- Expected failures: `91-legacy/reactive-implicit-exported [client]`, `91-legacy/reactive-implicit-exported [server]`, `91-legacy/reactive-implicit-exported [hydrate]`.
- Evidence: The component works without the specifier, and with a declaration `let double;`. The analysis turns the implicitly declared binding into a prop (it has the declaration kind `let`), so the generated code uses the variable or the accessor of a prop, which only a variable declaration creates. Whether the binding is meant to be a prop or an export is not settled by the sources: the comment in the analysis says that "every exported `let` or `var` declaration becomes a prop, everything else becomes an export". This document leaves it implementation-defined, and the test works with both.
- Upstream: no issue found. The compiled output is the same on main at commit b7d22d3f1 (after svelte 5.61.1), and a server render of the test fails there in the same way.

#### An exported `var` that is declared again is not reported as unused {#sec-annex-f-export-var-twice}

Violates [[ref:legacy.props.unused]]. `export_let_unused` is not emitted for a prop that nothing references when the script declares it twice with `var`.

Minimal reproduction (test `91-legacy/export-let-unused-var-redeclared`):

`main.svelte`:

```svelte
<script>
	export var a;
	var a = 1;
</script>
```

- Expected failures: `91-legacy/export-let-unused-var-redeclared`.
- Evidence: With one declaration the warning is emitted. The second declaration creates a new binding for the name (`Scope.declare` in `scope.js`), and the check in `2-analyze/index.js` leaves out only the identifier of that declaration, so the identifier of the first one counts as a reference (read in the source).
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1), which also reports `legacy_mode_deprecated`.

#### A misplaced `$:` in a reactive statement is reported twice {#sec-annex-f-reactive-placement-twice}

Violates [[ref:legacy.reactive.invalid-placement]]. `reactive_declaration_invalid_placement` is emitted twice, at the same position, for a statement labelled `$` in a function inside a reactive statement.

Minimal reproduction (test `91-legacy/reactive-invalid-placement-in-reactive`):

`main.svelte`:

```svelte
<script>
	let y;
	$: {
		const f = () => {
			$: y = 1;
		};
		f();
	}
</script>

{y}
```

- Expected failures: `91-legacy/reactive-invalid-placement-in-reactive`.
- Evidence: With a plain block in place of the reactive statement it is reported once. The cause is that of [[ref:sec-annex-f-reactive-class-twice]]: `LabeledStatement.js` (`2-analyze/visitors`) visits the content of a reactive statement twice.
- Upstream: no issue found. The result is the same on main at commit b7d22d3f1 (after svelte 5.61.1), which also reports `legacy_mode_deprecated`.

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

#### An element with the name of an inherited property and a child element crashes the parser {#sec-annex-f-autoclose-prototype}

Violates [[ref:html.autoclose.start-tag]]. When an element whose name is the name of a property of `Object.prototype`, such as `constructor`, `toString`, `valueOf` or `hasOwnProperty`, directly contains another element, compilation fails with an internal `TypeError` without a code. [[ref:sec-annex-f-a11y-prototype]] is a different crash, which the spread attributes of the reproduction avoid.

Minimal reproduction (test `92-diagnostics/prototype-names-child-element`):

`main.svelte`:

```svelte
<constructor {...{}}><b>a</b></constructor>
<toString {...{}}><b>b</b></toString>
<valueOf {...{}}><b>c</b></valueOf>
```

- Expected failures: `92-diagnostics/prototype-names-child-element`.
- Evidence: Elements with other unknown names compile with the same content, and so do these with text, or with an element inside a block, as content. `closing_tag_omitted` (`html-tree-validation.js`) looks the name up in a plain object, `autoclosing_children[current]`, finds the inherited function and reads the property `descendant` of it. It tests only for truthiness, which is meant for names without an entry. The table of [[ref:sec-closesbystarttag]] has no entry for these names.
- Upstream: no issue found. The compiler gives the same error on main at commit b7d22d3f1 (after svelte 5.61.1).

## Defects fixed upstream {#sec-annex-f-fixed}

These defects are present in the pinned version and fixed by a later commit. The tests of every entry were run on main at commit b7d22d3f1 (after svelte 5.61.1) and pass there, except for the entry that has no test. "In svelte x" names the first release that contains the commit; "after svelte 5.61.1" means that no release contained it at that time.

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
- Upstream: fixed by sveltejs/svelte#19433 (issue sveltejs/svelte#19431), commit 35753ba31, in svelte 5.60.0.

### Form values are converted in custom renderers {#sec-annex-f-renderer-form-values}

Violates [[ref:renderer.attr.value-as-is]], [[ref:renderer.attr.nullish]]. In a custom renderer component, `checked`, `selected` and `defaultChecked` are passed to `setAttribute` as the empty String when they are truthy and removed otherwise, and a nullish `value` that is written directly is set to the empty String. A nullish `defaultValue` in a spread is passed to `setAttribute`.

Minimal reproduction (test `22-custom-renderers/attribute-form-values-direct`):

```svelte
<svelte:options customRenderer="./renderer.js" />

<script>
	let v = $state(true);
	export function set(next) {
		v = next;
	}
</script>

<input value={v} />
<input checked={v} />
<option selected={v}></option>
<input defaultValue={v} />
<input defaultChecked={v} />
<input {...{ defaultValue: v }} />
<input {...{ defaultChecked: v }} />
```

- Expected failures: `22-custom-renderers/attribute-form-values-direct`.
- Evidence: The documentation of custom renderers says that values are passed as they are and that an attribute is removed only for `null` and `undefined`, and `value`, `checked` and `selected` in a spread are passed as they are. This document had left the values implementation-defined.
- Upstream: fixed by sveltejs/svelte#19437 (issue sveltejs/svelte#19435), commit 0f61bdd1b, in svelte 5.60.0.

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
- Upstream: fixed by sveltejs/svelte#19021 (issue sveltejs/svelte#19020), commit f076077c6, in svelte 5.60.0.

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
- Upstream: fixed by sveltejs/svelte#19321 (issue sveltejs/svelte#19307), commit 74a4958ce, in svelte 5.60.2.

### Unknown code in a `svelte-ignore` before the script crashes {#sec-annex-f-ignore-script}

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
- Upstream: passes since sveltejs/svelte#19713 (commit 4782e1130), after svelte 5.61.1, which rewrote the collection of ignore comments; sveltejs/svelte#19037 proposes a fix of its own.

### Development equality methods do not find the source array {#sec-annex-f-equality-array}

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
- Upstream: the test passes since sveltejs/svelte#19751 (commit 1ecd7e8a2), after svelte 5.61.1 (found by running it on the commits in between).

### `$state.snapshot` in a declaration does not copy on the server {#sec-annex-f-snapshot-server}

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

- Expected failures: `04-state/snapshot-server-declaration`, `90-formal-pkg-04-state-12/server-snapshot-declaration`.
- Evidence: sveltejs/svelte#12413 made snapshots copy on the server in other positions; sveltejs/svelte#18809 (issue sveltejs/svelte#18808) corrected the same transformation for another rune.
- Upstream: fixed by sveltejs/svelte#18996, commit 4994d2464, in svelte 5.61.1.

### Declarations initialized with `$effect.pending()` are dropped {#sec-annex-f-pending-declaration}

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
- Upstream: fixed by sveltejs/svelte#18996, commit 4994d2464, in svelte 5.61.1.

### Literal-key derived in a constructor throws on the server {#sec-annex-f-derived-literal-key}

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
- Upstream: fixed by sveltejs/svelte#19817, commit 11bdefa22, after svelte 5.61.1.

### Nullish `bind:group` of checkboxes throws on the server {#sec-annex-f-group-nullish}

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
- Upstream: fixed by sveltejs/svelte#19258, commit a5196a3a7, in svelte 5.60.1; it treats nullish values, and only those, as an empty array.

### `svelte:element` with the MathML namespace is created in SVG {#sec-annex-f-element-mathml}

Violates [[ref:svelte-element.ns.mathml]]. On the client a `svelte:element` with the static MathML namespace, inherited or given by `xmlns`, is created in the SVG namespace.

Minimal reproduction (test `16-special-elements/element-ns-mathml`):

```svelte
<script>
	let tag = $state('mi');
</script>

<math><svelte:element this={tag}>x</svelte:element></math>
```

- Expected failures: `16-special-elements/element-ns-mathml`, `16-special-elements/element-ns-xmlns-mathml`, and the generated tests `90-formal-render-options/ns-005 [client]` and `ns-008 [client]` (a `svelte:element` in a component placed in a `math` element and compiled with `namespace: 'mathml'`, [[ref:sec-annex-d-render-rows-options-command]]), `90-formal-pkg-16-special-elements-08/mathml-parent [client]` and `mathml-xmlns [client]`.
- Evidence: MathML support (sveltejs/svelte#11387); server rendering is correct.
- Upstream: fixed by sveltejs/svelte#19295, commit 64fd0ce62, in svelte 5.60.1.

### Shorthand `class:` and `style:` read raw bindings on the server {#sec-annex-f-shorthand-server}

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
- Upstream: fixed by sveltejs/svelte#19100, commit 1bd87db93, in svelte 5.61.1.

### Self-invalidation after a nested `flushSync` {#sec-annex-f-model-self}

Violates [[ref:reactivity.set.self-invalidation]], [[ref:batch.flushsync.nested]]. An effect that writes a source that it read for the first time in the same run, and then calls `flushSync()`, throws a TypeError, because the current batch is null when the self-invalidation is scheduled. The same happens at the end of a run other than the first whose `flushSync()` ran another effect that wrote a source which the run had read before the call. Found by the executable model.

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

The second case is the test `07-reactivity/flushsync-write-to-read-source-by-nested-effect`:

```svelte
<script>
	import { flushSync, untrack } from 'svelte';

	let step = $state(0);
	let dep = $state(0);
	let trigger = $state(0);

	$effect(() => {
		console.log(`run ${step} ${dep}`);
		if (step === 0 || untrack(() => trigger) === 1) return;
		trigger = 1;
		flushSync();
		console.log('end');
	});

	$effect(() => {
		if (trigger === 1) dep = 1;
	});
</script>

<button onclick={() => step++}>step</button>
```

- Expected failures: `07-reactivity/flushsync-after-self-invalidation [client]`, `07-reactivity/flushsync-write-to-read-source-by-nested-effect [client]`, `90-formal-pkg-07-reactivity-12/defect-nested-run-of-reader [client]`.
- Evidence: A regression of 5.53.8 (sveltejs/svelte#17805): 5.53.0 runs the effect again; violates theorem D'' of [[ref:sec-annex-d-lean-violated]] (the flush neither completes nor throws `effect_update_depth_exceeded`). In the second case `schedule_possible_effect_self_invalidation` (`runtime.js`) uses `current_batch`, which the nested flush has left null; found by the Lean model of package 07-reactivity-12.
- Upstream: fixed by sveltejs/svelte#18863 (issue sveltejs/svelte#18850), commit 9774d5431, in svelte 5.61.0.

### A teardown is called again after the next run throws {#sec-annex-f-teardown-repeated}

Violates [[ref:reactivity.effect.teardown-cleared]], [[ref:reactivity.inv.teardown-once]]. The reference does not clear the teardown of an effect when it calls it, and replaces it only when a run returns. When the run that follows a teardown throws, the effect still holds that teardown, which is called a second time: before the next run if no boundary handled the exception, or at once when the error boundary that handles it destroys the effect. A teardown that itself destroys the root of its effect, or that throws in a boundary while its effect is about to run again, is called twice in the same way ([[ref:reactivity.error.teardown]]). The same happens when the run that follows the teardown destroys the effect, or calls a `flushSync()` that runs the effect again or destroys it. So is a teardown that throws when it is called because the derived that owns its effect is disconnected: `freeze_derived_effects` replaces the teardown only after the call. Found by the Lean model of the reactivity layer ([[ref:sec-annex-d-lean]]).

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

The case of a run that destroys its effect (test `07-reactivity/teardown-not-repeated-after-run-destroys-effect`):

```svelte
<script>
	let t = $state(0);

	const stop = $effect.root(() => {
		$effect(() => {
			const n = t;
			console.log('run ' + n);
			if (n === 1) {
				stop();
				return;
			}
			return () => console.log('teardown of run ' + n);
		});
	});
</script>

<button onclick={() => t++}>t</button>
```

A click logs `teardown of run 0`, `run 1` and again `teardown of run 0`. The test `07-reactivity/teardown-not-repeated-after-nested-own-run` has the case of a `flushSync()`.

- Expected failures: `07-reactivity/teardown-not-repeated-after-throw [client]`, `07-reactivity/teardown-not-repeated-after-throw [hydrate]`, `07-reactivity/teardown-not-repeated-after-handled-throw [client]`, `07-reactivity/teardown-not-repeated-after-handled-throw [hydrate]`, `07-reactivity/teardown-destroys-own-root-called-once [client]`, `07-reactivity/teardown-destroys-own-root-called-once [hydrate]`, `07-reactivity/teardown-throwing-on-rerun-called-once [client]`, `07-reactivity/teardown-throwing-on-rerun-called-once [hydrate]`, `90-formal-pkg-05-derived-effects-04/defect-suspended-teardown-throws [client]`, `07-reactivity/teardown-not-repeated-after-run-destroys-effect [client]`, `07-reactivity/teardown-not-repeated-after-nested-own-run [client]`.
- Evidence: Reproduced on 5.35.5 and 5.59.2. `update_effect` (`runtime.js`) and `execute_effect_teardown` (`reactivity/effects.js`) have had this shape since 5.0.0 (the teardown is set from the result of `update_reaction` after it returns, and is not cleared when called). The `$effect` documentation describes a teardown as running "immediately before the effect re-runs" or when the effect is destroyed, as the counterpart of the run that returned it; calling it twice for one run undoes its cleanup twice (for example a counter decremented twice). No test of the reference covers an effect that throws after a teardown. Step 3 of [[ref:sec-runteardown]] clears the teardown, as the Lean model ([[ref:sec-annex-d-lean]]) does.
- Upstream: fixed by sveltejs/svelte#19577, commit fde8db743, in svelte 5.61.0, except for the teardown of an owned effect of a derived that is disconnected: `90-formal-pkg-05-derived-effects-04/defect-suspended-teardown-throws` still fails on main at commit b7d22d3f1.

### Ownership warning uses the local name of a prop {#sec-annex-f-ownership-renamed}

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
- Upstream: fixed by sveltejs/svelte#19626 (issue sveltejs/svelte#19625), commit b3177ba5a, after svelte 5.61.1.

### TypeScript-only class elements are emitted {#sec-annex-f-ts-erasure}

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
- Upstream: fixed by sveltejs/svelte#19802, commit b3c03b709, after svelte 5.61.1.

### Comments and literals end patterns and snippet parameters {#sec-annex-f-pattern-comments}

Violates [[ref:notation.external.pattern.comments]], [[ref:notation.external.pattern.binding]], [[ref:notation.external.pattern.destructuring]], [[ref:notation.external.snippet-parameters.no-strings]]. A `}` or `]` inside a comment or a regular expression literal ends a destructuring pattern, and a parenthesis inside a string literal or a comment is counted in the parameter list of a snippet, so valid programs are rejected with `js_parse_error`, `expected_token` or, for a quotation mark in a regular expression literal, `unterminated_string_constant`. Conversely, a pattern whose target is a member expression (`{ a: o.x }`) or a name in parentheses (`[(a)]`) is accepted, although it is not a binding pattern.

Minimal reproduction (test `00-front/external-pattern-comments`):

```svelte
<script>
	let items = $state([{ a: 1 }]);
</script>

{#each items as { a /* } */ }}{a}{/each}
```

- Expected failures: `00-front/external-pattern-comments`, `00-front/external-pattern-member-target`, `00-front/external-snippet-parameters-string-open`, `00-front/external-snippet-parameters-string-close`, and the generated tests `90-formal-syntax-full/pattern-comment-block`, `90-formal-syntax-full/pattern-comment-line`, `90-formal-syntax-full/pattern-comment-quote`, `90-formal-syntax-full/pattern-member-target`, `90-formal-syntax-full/snippet-parameters-comments`, `90-formal-syntax-full/snippet-parameters-literals`, `90-formal-pkg-00-front-05/binding-member`, `90-formal-pkg-00-front-05/binding-element`, `90-formal-pkg-00-front-05/binding-parentheses`, `90-formal-pkg-00-front-05/pattern-comment-bracket`, `90-formal-pkg-00-front-05/object-regexp`.
- Evidence: The reference finds the extent with its own bracket matching and parses the pattern as an assignment target. The clause [[ref:sec-external-pattern]] had transcribed this and was corrected.
- Upstream: fixed by sveltejs/svelte#19686, commit a3bf48c1c, in svelte 5.61.1.

### Comments in the context of an each block with TypeScript {#sec-annex-f-each-ts-comment}

Violates [[ref:notation.external.pattern.comments]], [[ref:notation.external.each-expression.hidden-suffix]], [[ref:each.pattern]]. In a TypeScript component, `{#each items as { b /* c */ = 1 }}` is rejected with `expected_token`, although the same block without the comment, or without TypeScript, is accepted. A comment in place of the context (`{#each items as /* c */}`) is reported with `expected_token` instead of `expected_pattern`.

Minimal reproduction (test `09-control-flow/each-pattern-ts-comment-default`):

```svelte
<script lang="ts">
	let items: { b?: number }[] = [{}, { b: 2 }];
</script>

{#each items as { b /* c */ = 1 }}<p>{b}</p>{/each}
```

- Expected failures: `09-control-flow/each-pattern-ts-comment-default`, `09-control-flow/each-pattern-ts-comment-expected`.
- Evidence: The first parse of the collection expression fails at the `as` clause, but its comments stay in `parser.root.comments`; the second parse then continues after the last of them (`1-parse/state/tag.js`, `1-parse/read/expression.js`). When the comments of the failed parse were removed in an experiment, both programs behaved as required.
- Upstream: fixed by sveltejs/svelte#19686, commit a3bf48c1c, in svelte 5.61.1.

### Invalid type parameters or parameters of a snippet with type parameters are not rejected {#sec-annex-f-snippet-type-assertion}

Violates [[ref:notation.external.snippet-parameters.type-parameters]], [[ref:snippet.syntax.parameters-invalid]], [[ref:snippet.syntax.type-parameters]]. In a TypeScript component, when the text between the angle brackets of a snippet block is a type but not a type parameter list (`f<1>(x)`, `f<string[]>(x)`, `f<T | U>(x)`), the compiler throws an internal `TypeError` without a code ("node.parameters is not iterable") instead of `js_parse_error`. After valid type parameters, a parameter list that is not valid is not rejected with `js_parse_error` either: the compiler accepts `f<T>(a b)`, `f<T>(...a, b)` and `f<T>(,)`, and throws the same `TypeError` for `f<T>(a, a)`. In a component without `lang="ts"`, such a snippet hides its own error (`expected_token`) behind that of TypeScript syntax that comes later.

Minimal reproduction (test `10-template-tags/snippet-type-parameters-invalid-literal`):

```svelte
<script lang="ts"></script>

{#snippet f<1>(x)}<p>{x}</p>{/snippet}
{@render f(1)}
```

- Expected failures: `10-template-tags/snippet-type-parameters-invalid-array-type`, `10-template-tags/snippet-type-parameters-invalid-literal`, `10-template-tags/snippet-type-parameters-invalid-union`, `10-template-tags/snippet-type-parameters-invalid-list-duplicate`, `10-template-tags/snippet-type-parameters-invalid-list-missing-comma`, `10-template-tags/snippet-type-parameters-invalid-list-rest`, `10-template-tags/snippet-type-parameters-invalid-list-ts-later`, `90-formal-pkg-10-template-tags-02/snippet-invalid-type-parameters`, `90-formal-pkg-10-template-tags-02/snippet-invalid-type-parameters-comma`.
- Evidence: An internal error is not a diagnostic; `f<T U>(x)` and `f<>(x)` are rejected with `js_parse_error`. The signature is parsed as the start of an arrow function (`f<1>(x) => {}` without the name), but `<1>(x)` is a type assertion on `(x)`, whose node has no list of parameters. In the same way `<T>(a b)` is not parsed as the parameters of a function; without type parameters the same lists are rejected. Type parameters of snippets were added by sveltejs/svelte#15915, commit 66a21552f.
- Upstream: fixed by sveltejs/svelte#19686, commit a3bf48c1c, in svelte 5.61.1.

### Parenthesized targets in defaults of snippet parameters crash the compiler {#sec-annex-f-snippet-default-parentheses}

Violates [[ref:notation.external.snippet-parameters.arrow]]. A default value of a snippet parameter that assigns or updates a target in parentheses, such as `(a) = 1` or `(o.n)++`, makes the compiler throw an error without a code ("Unexpected assignment type ParenthesizedExpression", "An impossible state was reached").

Minimal reproduction (test `03-scoping/assign-parenthesized-target-snippet-default`):

```svelte
<script>
	let a = $state(0);
	let o = $state({ n: 0 });
</script>

{#snippet s(p = (a) = 1, q = (o.n) = 2, r = (o.n)++)}{p} {q} {r}{/snippet}

<button onclick={() => (a = 5)}>b</button>
<p>{typeof s}</p>
```

- Expected failures: `03-scoping/assign-parenthesized-target-snippet-default`.
- Evidence: An internal error is not a diagnostic, and the same expressions are accepted in the scripts, in expression tags and in the patterns of each blocks, await blocks and const tags. `parse_expression_at` (`1-parse/acorn.js`) keeps the parentheses as `ParenthesizedExpression` nodes, which the other callers remove with `remove_parens`; the snippet block (`1-parse/state/tag.js`) does not.
- Upstream: fixed by sveltejs/svelte#19686, commit a3bf48c1c, in svelte 5.61.1, whose message says that parenthesized defaults no longer leave such a node. The component of the test compiles with main at commit b7d22d3f1.

### Numeric character references above U+2FFFF decode to U+0000 {#sec-annex-f-charref-planes}

Violates [[ref:text.charref.hex]], [[ref:text.charref.decimal]]. A numeric character reference to a code point above U+2FFFF, except U+E0000 to U+E007F and U+E0100 to U+E01EF, decodes to U+0000 where the compiler decodes it (server output, attribute values, text next to an expression tag). This includes the ideographs of plane 3 and the private use planes.

Minimal reproduction (test `02-markup/charref-supplementary-other-planes`):

```svelte
<!-- the expression chunks make the implementation decode the references (static text may be decoded by the host HTML parser) -->
<script>
	let { e = '' } = $props();
</script>

<p data-a="&#x30EDD;|&#x40000;|&#xE0080;|&#xF0001;|&#x10FFFD;|&#983041;{e}">&#x30EDD;|&#x40000;|&#xE0080;|&#xF0001;|&#x10FFFD;|&#983041;{e}</p>
```

- Expected failures: `02-markup/charref-supplementary-other-planes`.
- Evidence: `validate_code` (`1-parse/utils/html.js`) lists the accepted planes. This document had copied the list.
- Upstream: fixed by sveltejs/svelte#18903, commit 1ac02f7af, in svelte 5.60.1.

### Named character references with two code points lose the second {#sec-annex-f-charref-two}

Violates [[ref:text.charref.named]]. The table of named character references holds only the first code point of the references whose replacement has two, so `&NotEqualTilde;` decodes to U+2242 instead of U+2242 U+0338 where the compiler decodes it.

Minimal reproduction (test `02-markup/charref-named-two-code-points`):

```svelte
<!-- the expression chunks make the implementation decode the references (static text may be decoded by the host HTML parser) -->
<script>
	let { e = '' } = $props();
</script>

<p data-a="&NotEqualTilde;|&fjlig;|&nvlt;|&bne;{e}">&NotEqualTilde;|&fjlig;|&nvlt;|&bne;{e}</p>
```

- Expected failures: `02-markup/charref-named-two-code-points`.
- Evidence: The fix counts 93 such references. This document had described the table of the reference.
- Upstream: fixed by sveltejs/svelte#19200 (issue sveltejs/svelte#19198), commit 15bb27684, in svelte 5.60.2.

### A `svelte-ignore` comment in the module script applies to the instance script {#sec-annex-f-ignore-module-script}

Violates [[ref:markup.ignore.script]]. A JavaScript `svelte-ignore` comment of a module script that comes before the instance script also suppresses its codes for the first statement of the instance script, so a warning is lost.

Minimal reproduction (test `02-markup/ignore-script-comment-other-script`):

```svelte
<script module>
	// svelte-ignore state_referenced_locally
	export const answer = 42;
</script>

<script>
	let count = $state(0),
		doubled = count * 2;
</script>

<p>{doubled}</p>
```

- Expected failures: `02-markup/ignore-script-comment-other-script`.
- Evidence: The comments of both scripts are kept in one list, and the parser of the second script attaches every comment of the list instead of those after its own start.
- Upstream: fixed by sveltejs/svelte#18940, commit 0fd941f50, in svelte 5.60.1.

### A clamped `value` of `progress` and `meter` is not updated {#sec-annex-f-progress-clamped}

Violates [[ref:attr.runtime.update]], [[ref:attr.spread.update]]. The client does not write a `value` that equals the current `value` property. The property of a `progress` or `meter` element is clamped to `max`, so when `max` decreases to 11 and the state is then set from 12 to 11, the write is skipped and the content attribute stays 12.

Minimal reproduction (test `02-markup/progress-meter-value-clamped`):

```svelte
<script>
	let max = $state(12);
	let value = $state(12);

	$effect(() => {
		if (value > max) value = max;
	});
</script>

<button onclick={() => (max = 11)}>11</button>
<button onclick={() => (max = 14)}>14</button>

<progress {value} {max}></progress>
<meter {value} {max}></meter>
```

- Expected failures: `02-markup/progress-meter-value-clamped`, `02-markup/progress-meter-value-clamped-spread`.
- Evidence: The exception for 0 of sveltejs/svelte#13924 ([[ref:attr.runtime.value-progress]]) was one case of the same problem; the fix limits the comparison to String values.
- Upstream: fixed by sveltejs/svelte#19164 (issue sveltejs/svelte#19163), commit fa51651e9, in svelte 5.60.2.

### A `value` of 0 gives no attribute on `li` and `meter` {#sec-annex-f-value-zero}

Violates [[ref:attr.runtime.value-progress]]. The client does not write a `value` that equals the current `value` property, which is 0 for an `li` or `meter` element without a `value` attribute. After `mount`, `<li value={0}>` and `<meter value={0}>` have no `value` attribute, so the list item is numbered 1 instead of 0.

Minimal reproduction (test `02-markup/attr-value-zero`):

```svelte
<script>
	let v = $state(0);
</script>

<ol><li value={v}>a</li></ol>
<meter value={v}></meter>
```

- Expected failures: `02-markup/attr-value-zero [client]`.
- Evidence: Server rendering outputs `value="0"`. The cause is that of [[ref:sec-annex-f-progress-clamped]]: only `progress` was excepted from the comparison (sveltejs/svelte#13924).
- Upstream: fixed by sveltejs/svelte#19164 (issue sveltejs/svelte#19163), commit fa51651e9, in svelte 5.60.2, which limits the comparison to String values.

### A nullish `xlink` attribute is set to the text `null` {#sec-annex-f-xlink-nullish}

Violates [[ref:attr.runtime.nullish-removed]], [[ref:attr.runtime.xlink]]. When the value of an `xlink:href` attribute is `null` or `undefined`, initially or after an update, the client sets the attribute to the text `null` or `undefined` instead of removing it.

Minimal reproduction (test `02-markup/attr-xlink-nullish`):

```svelte
<script>
	let h = $state('#a');
</script>

<button onclick={() => (h = null)}>go</button>
<svg><use xlink:href={h}></use><use xlink:href={undefined}></use></svg>
```

- Expected failures: `02-markup/attr-xlink-nullish [client]`, `02-markup/attr-xlink-nullish [hydrate]`.
- Evidence: Server rendering omits the attribute, and every other attribute is removed. `set_xlink_attribute` (`dom/elements/attributes.js`) passes the value to `setAttributeNS` without the check of `set_attribute`.
- Upstream: fixed by sveltejs/svelte#19932 (issue sveltejs/svelte#19931), commit 60b1c6f1b, after svelte 5.61.1.

### A dynamic `multiple` attribute loses selected options {#sec-annex-f-select-multiple-dynamic}

Violates [[ref:html.select.multiple-dynamic]], [[ref:html.select.spread]]. The client creates the `select` from a template without the `multiple` attribute and sets it afterwards. As a single `select`, the element has already dropped all but the last option with the `selected` attribute, or selected the first option if there is none. Server output and hydration are correct.

Minimal reproduction (test `02-markup/select-multiple-dynamic-selected-options`):

```svelte
<script>
	let { multiple = true } = $props();
</script>

<select {multiple}>
	<option selected>a</option>
	<option selected>b</option>
	<option>c</option>
</select>
<select {multiple}>
	<option>a</option>
	<option>b</option>
</select>
```

- Expected failures: `02-markup/select-multiple-dynamic-selected-options [client]`, `02-markup/select-multiple-spread-selected-options [client]`, `90-formal-pkg-02-markup-14/defect-multiple-dynamic [client]`.
- Evidence: The selection differs between a client mount and hydration, and between `multiple` and `multiple={true}`. Reproduced in jsdom.
- Upstream: fixed by sveltejs/svelte#19738 (issue sveltejs/svelte#17280), commit d2ed1992f, after svelte 5.61.1.

### Constant folding loses the sign of negative zero {#sec-annex-f-negative-zero}

Violates [[ref:markup.expression-tag.stringify]], [[ref:markup.expression-tag.server]]. When the compiler evaluates a constant template expression, `-0` becomes `+0`, so `{1 / -0}` renders `Infinity`. A conditional that chooses between `0` and `-0` is taken for a constant, so its value does not follow the condition.

Minimal reproduction (test `02-markup/expression-tag-conditional-signed-zero`):

```svelte
<script>
	let positive = $state(false);
</script>

<button onclick={() => (positive = !positive)}>toggle</button>
<p>{1 / (positive ? 0 : -0)}</p>
```

- Expected failures: `02-markup/expression-tag-conditional-signed-zero`, `02-markup/expression-tag-negative-zero`.
- Evidence: The static evaluation (`Evaluation` in `phases/scope.js`, sveltejs/svelte#15494) stores the possible values in a `Set`, which does not distinguish the two zeros.
- Upstream: fixed by sveltejs/svelte#19202 (issue sveltejs/svelte#19199), commit 977f65662, in svelte 5.60.2.

### A constant bound by a pattern is taken for the whole initializer {#sec-annex-f-destructured-constant}

Violates [[ref:markup.expression-tag.stringify]], [[ref:markup.expression-tag.static]], [[ref:markup.expression-tag.server]], [[ref:state.decl.initial-value]], [[ref:state.proxy.proxyable]]. The compiler infers the value of a binding that a destructuring pattern declares from the whole initializer. When the initializer is a primitive literal, an expression tag that reads the binding renders the initializer, and `$state(x)` with such a binding does not create a state proxy although `x` is an object.

Minimal reproduction (test `02-markup/expression-tag-destructured-constant`):

```svelte
<script>
	const [first] = 'xy';
	const { length } = 'xy';
</script>

<p>{first}</p>
<p>{length}</p>
```

Both paragraphs show `xy` instead of `x` and `2`.

- Expected failures: `02-markup/expression-tag-destructured-constant`, `04-state/declaration-initial-destructured-constant [client]`, `04-state/declaration-initial-destructured-constant [hydrate]`.
- Evidence: `binding.initial` holds the whole initializer for every name of a pattern (`phases/scope.js`); it is used by the static evaluation (sveltejs/svelte#15494, sveltejs/svelte#15781) and by `should_proxy`. Two fixes changed this code: sveltejs/svelte#19208 (commit 77cf1f30e) and sveltejs/svelte#19209 (commit e27e45bfe).
- Upstream: fixed by sveltejs/svelte#19208 (issue sveltejs/svelte#19203), commit 77cf1f30e, in svelte 5.60.1.

### Decorators of abstract methods are accepted {#sec-annex-f-ts-decorator-abstract}

Violates [[ref:ts.invalid.decorator]]. A decorator on an abstract method is removed with the method, without the error `typescript_invalid_feature` that a decorator on any other class member gives.

Minimal reproduction (test `03-scoping/ts-decorator-abstract-method`):

```svelte
<script lang="ts">
	const log = (...args: any[]) => {};

	abstract class Model {
		@log abstract save(): void;
	}
</script>
```

- Expected failures: `03-scoping/ts-decorator-abstract-method`.
- Evidence: The visitor of `MethodDefinition` in `remove_typescript_nodes.js` (sveltejs/svelte#15267) returns for an abstract method before the decorators are visited.
- Upstream: fixed by sveltejs/svelte#19802, commit b3c03b709, after svelte 5.61.1.

### Array patterns throw for primitive strings {#sec-annex-f-destructure-string}

Violates [[ref:state.decl.destructuring]], [[ref:derived.destructure]], [[ref:derived.destructure.iterable]], [[ref:snippet.params.destructuring]]. A `$state` or `$derived` declaration or, on the client, a snippet parameter with an array pattern throws a `TypeError` (`Cannot use 'in' operator to search for 'Symbol(Symbol.iterator)' in xy`) when the value is a primitive string, which is iterable.

Minimal reproduction (test `04-state/declaration-destructure-string`):

```svelte
<script>
	let [first, last] = $state('xy');
</script>

<button onclick={() => ([first, last] = 'ab')}>update</button>
<p>{first}.{last}</p>
```

- Expected failures: `04-state/declaration-destructure-string`, `05-derived-effects/derived-destructure-string`, `90-formal-pkg-10-template-tags-09/destructuring-string [client]`, `90-formal-pkg-10-template-tags-09/destructuring-string [hydrate]`.
- Evidence: `to_array` (`internal/shared/utils.js`, sveltejs/svelte#16015) evaluates `Symbol.iterator in value`, and `in` throws for a primitive.
- Upstream: fixed by sveltejs/svelte#19209 (issue sveltejs/svelte#19206), commit e27e45bfe, in svelte 5.60.1.

### Object rest patterns collect inherited properties {#sec-annex-f-rest-inherited}

Violates [[ref:derived.destructure]], [[ref:state.decl.destructuring]], [[ref:each.context-pattern]], [[ref:snippet.params.destructuring]]. The rest element of an object pattern in a `$derived`, `$state` or `$state.raw` declaration, in the context of an each block or in a snippet parameter also collects the inherited enumerable properties of the object. ECMAScript copies own properties only (CopyDataProperties).

Minimal reproduction (test `05-derived-effects/destructure-rest-own-properties`):

```svelte
<script>
	const settings = Object.create({ theme: 'dark' });
	settings.id = 1;
	settings.size = 12;

	let { id, ...rest } = $derived(settings);
</script>

<p>{Object.keys(rest).join()}</p>
```

- Expected failures: `05-derived-effects/destructure-rest-own-properties`, `04-state/destructure-rest-own-properties`, `09-control-flow/each-context-rest-own-properties [client]`, `09-control-flow/each-context-rest-own-properties [hydrate]`, `10-template-tags/snippet-parameter-rest-own-properties [client]`, `10-template-tags/snippet-parameter-rest-own-properties [hydrate]`.
- Evidence: `exclude_from_object` (`internal/shared/utils.js`) copies the properties with a `for`-`in` loop without an ownership check (sveltejs/svelte#12783). The server uses native destructuring for each blocks and snippets.
- Upstream: fixed by sveltejs/svelte#19207 (issue sveltejs/svelte#19204), commit cc0409107, in svelte 5.60.2.

### `$state.snapshot` changes the prototype for a `__proto__` key {#sec-annex-f-snapshot-proto}

Violates [[ref:state.snapshot.plain-objects]]. An own enumerable property named `__proto__`, which `JSON.parse` can create, is copied by assignment, so it becomes the prototype of the copy instead of an own property: the key is missing in the snapshot, and the properties of its value are visible through inheritance.

Minimal reproduction (test `04-state/snapshot-own-proto-key`):

```svelte
<script>
	const data = JSON.parse('{"__proto__":{"injected":true},"ordinary":42}');
	const copy = $state.snapshot(data);
	const nested = $state.snapshot([data])[0];

	function describe(value) {
		return [
			Object.keys(value).join(),
			Object.getPrototypeOf(value) === Object.prototype,
			'injected' in value,
			value.ordinary
		].join(' ');
	}
</script>

<p>{describe(copy)}</p>
<p>{describe(nested)}</p>
```

- Expected failures: `04-state/snapshot-own-proto-key`.
- Evidence: The fix (of a security finding) defines the copied properties as own data properties. The algorithm [[ref:sec-snapshot-clone]] said "set" and now says CreateDataPropertyOrThrow.
- Upstream: fixed by sveltejs/svelte#19739, commit f736732fa, after svelte 5.61.1.

### Class members with keys of the same text are taken for the same member {#sec-annex-f-state-field-key-text}

Violates [[ref:state.field.duplicate-member-distinct-names]]. A private member `#x` and a member with the string key `'#x'`, and a static method `x` and an instance member `'@x'`, are rejected with `state_field_duplicate`, `duplicate_class_field` or `state_field_invalid_assignment`.

Minimal reproduction (test `04-state/field-distinct-names-private-literal`):

```js
export class A {
	#x = $state(0);
	'#x' = $state(1);

	get sum() {
		return this.#x * 10 + this['#x'];
	}
}
```

- Expected failures: `04-state/field-distinct-names-private-literal`, `04-state/field-distinct-names-private-plain`, `04-state/field-distinct-names-private-computed`, `04-state/field-distinct-names-static`, `90-formal-pkg-04-state-04/distinct-names`.
- Evidence: ECMAScript keeps private names and property keys apart, and static and instance members are properties of different objects. The analysis (`2-analyze/visitors/ClassBody.js`, `get_name` in `nodes.js`) puts `#` before a private name and `@` before a static one and compares the resulting strings. This document had transcribed that comparison and was corrected.
- Upstream: corrected by sveltejs/svelte#19817, commit 11bdefa22, after svelte 5.61.1.

### `$state.eager` evaluates deriveds of a branch that is about to be removed {#sec-annex-f-eager-removed-branch}

Violates [[ref:state.eager.no-pending]], [[ref:if.select]]. A write to state that `$state.eager(e)` depends on through a derived evaluates that derived synchronously, before the blocks around it are updated (step 6 of [[ref:sec-evaluateeager]] defers this). If the write also removes the branch, the derived runs with state for which the branch would not exist, and if it throws, the enclosing boundary shows its `failed` snippet instead of the new branch.

Minimal reproduction (test `04-state/eager-removed-branch-not-evaluated`):

```svelte
<script>
	let data = $state.raw({ id: 'a' });
</script>

<button onclick={() => (data = null)}>clear</button>

<svelte:boundary>
	{#if data}
		{@const id = data.id}
		<p>{$state.eager(id)}</p>
	{:else}
		<p>none</p>
	{/if}
	{#snippet failed(e)}<p>failed: {e.message}</p>{/snippet}
</svelte:boundary>
```

- Expected failures: `04-state/eager-removed-branch-not-evaluated`.
- Evidence: `Batch.capture` (`reactivity/batch.js`) flushes the eager effects during the write, and the check of their dependencies evaluates the deriveds.
- Upstream: fixed by sveltejs/svelte#19695 (issue sveltejs/svelte#19598), commit 74306c664, after svelte 5.61.1.

### A failing `$state.eager` read in outgoing content breaks the boundary {#sec-annex-f-eager-failed-read}

Violates [[ref:state.eager.failed-read]]. While a batch that removes a branch waits for async work, the branch stays in the DOM, and `$state.eager(e)` in it evaluates `e` with the latest values, for which the branch may not be valid. If that evaluation throws, the exception goes to the nearest boundary, which replaces the content that is still shown by its `failed` snippet.

Minimal reproduction (test `08-async/eager-state-failed-read-keeps-content`):

```svelte
<script>
	let data = $state.raw({ id: 'a' });
	const deferred = Promise.withResolvers();
</script>

<button onclick={() => (data = null)}>navigate</button>
<button onclick={() => deferred.resolve('b')}>resolve</button>

<svelte:boundary>
	{#if data}
		<p>{$state.eager(data.id)}</p>
	{:else}
		<p>{await deferred.promise}</p>
	{/if}
	{#snippet failed(error)}<p>failed</p>{/snippet}
</svelte:boundary>
```

- Expected failures: `08-async/eager-state-failed-read-keeps-content`, `90-formal-pkg-04-state-12/eager-failed-read`.
- Evidence: The description of the fix, a follow-up to sveltejs/svelte#19695, says that reading `data.id` "shouldn't send the page to an error boundary". The test passes on 5.55.0 and fails on 5.56.1 and later. This document did not define the case before.
- Upstream: fixed by sveltejs/svelte#19732, commit f916714a4, after svelte 5.61.1.

### Effects that read `$state.eager` run twice for one change {#sec-annex-f-eager-duplicate-run}

Violates [[ref:state.eager.once]], [[ref:reactivity.inv.no-spurious-reruns]]. A reaction that reads the same state directly and with `$state.eager` runs twice for one change when no batch is pending, with and without `experimental.async`: once in the flush of the change, where it already reads the latest value, and again when the scheduled update of the eager version is flushed.

Minimal reproduction (test `08-async/eager-state-effect-runs-once`):

```svelte
<script>
	let count = $state(0);

	$effect(() => {
		console.log(`${count} ${$state.eager(count)}`);
	});
</script>

<button onclick={() => count++}>increment</button>
```

One click logs `1 1` twice.

- Expected failures: `08-async/eager-state-effect-runs-once`, `04-state/eager-effect-runs-once` (without `experimental.async`), `90-formal-pkg-04-state-12/eager-once`, `90-formal-pkg-04-state-12/eager-once-async`.
- Evidence: The same pull request "also fixes duplicate effect runs". The test passes on 5.55.0 and fails on 5.56.1 and later. Step 6 of [[ref:sec-evaluateeager]] had the same defect.
- Upstream: fixed by sveltejs/svelte#19732, commit f916714a4, after svelte 5.61.1.

### An effect root created in a block expression is destroyed when the block runs again {#sec-annex-f-effect-root-block}

Violates [[ref:effect.root.independent]], [[ref:reactivity.effect.root-independent]]. A `$effect.root` created while the expression of a block is evaluated (`{#if}`, `{#each}`, `{#key}`, `{#await}`) is destroyed when the block runs again, so its effects stop. Only the key block is tested.

Minimal reproduction (test `05-derived-effects/effect-root-in-block-expression`):

```svelte
<script>
	let n = $state(0);
	let count = $state(0);
	let stop;

	function observe(n) {
		stop ??= $effect.root(() => {
			$effect(() => {
				console.log(count);
			});
		});
		return n;
	}
</script>

<button onclick={() => n++}>rerun</button>
<button onclick={() => count++}>count</button>
{#key observe(n)}<p>{n}</p>{/key}
```

After a click on the first button, a click on the second one logs nothing.

- Expected failures: `05-derived-effects/effect-root-in-block-expression`.
- Evidence: `destroy_block_effect_children` (`reactivity/effects.js`, sveltejs/svelte#13600) destroys every child that is not a branch, while `destroy_effect_children` detaches roots.
- Upstream: fixed by sveltejs/svelte#19657 (issue sveltejs/svelte#19251), commit 9a52a406a, in svelte 5.61.0.

### A nested effect root stops running when its creator re-runs in the same flush {#sec-annex-f-nested-root-same-flush}

Violates [[ref:effect.root.independent]], [[ref:reactivity.effect.root-independent]], [[ref:reactivity.inv.no-lost-updates]]. When an effect root was created by an effect or a template expression, and in one flush both the creator re-runs and a dependency of the root's effects changes, the effects of the root do not run in that flush nor after any later change. The same happens when the block in which the root was created is hidden in that flush.

Minimal reproduction (test `05-derived-effects/effect-root-nested-same-flush`):

```svelte
<script>
	let a = $state(0);
	let b = $state(0);
	let created = false;

	$effect.pre(() => {
		a;
		if (created) return;
		created = true;

		$effect.root(() => {
			$effect.pre(() => {
				console.log(`b ${b}`);
			});
		});
	});
</script>

<button
	onclick={() => {
		a++;
		b++;
	}}>both</button
>
<button onclick={() => b++}>b</button>
```

- Expected failures: `05-derived-effects/effect-root-nested-same-flush`, `05-derived-effects/effect-root-nested-template-reader`, `90-formal-pkg-07-reactivity-13/root-hidden-in-same-flush [client]`.
- Evidence: The runtime marks the path to the scheduled effect by clearing a flag of the root; the re-run of the creator detaches the root before the traversal reaches it, and the flag is never set again. The tests also fail on 5.55.0. The algorithm of this document had transcribed this loss, and was corrected (step 5.c of [[ref:sec-processbatch]]). A root in a branch that plays its outro is another case, which the fix does not correct ([[ref:sec-annex-f-root-in-outro]]).
- Upstream: fixed by sveltejs/svelte#19646 (issue sveltejs/svelte#19375), commit d404d7ac0, in svelte 5.61.0. The test `90-formal-pkg-07-reactivity-13/root-hidden-in-same-flush` still fails on main at commit b7d22d3f1, in its second program, where the hidden block plays an outro ([[ref:sec-annex-f-root-in-outro]]); its first program passes there.

### A state array method that throws or nests breaks `$inspect` and `$state.eager` {#sec-annex-f-inspect-array-method}

Violates [[ref:inspect.array-method]], [[ref:inspect.with.update]], [[ref:state.eager.pending]]. In development mode, the runtime defers eager effects while a mutating method of a state array runs. When the method throws (for example from the comparator of `sort`), they stay deferred: changes no longer call `$inspect` callbacks nor update `$state.eager` expressions until another such method succeeds. When a function that the method calls changes another state array with such a method, the deferral ends early, and `$inspect` is called with intermediate arrays.

Minimal reproduction (test `06-props/inspect-array-method-throws`):

```svelte
<script>
	let list = $state([3, 1, 2]);
	let count = $state(0);

	$inspect(count).with((type, value) => console.log(type, value));

	function failing() {
		try {
			list.sort(() => {
				throw new Error('boom');
			});
		} catch {}
	}
</script>

<button onclick={failing}>sort</button>
<button onclick={() => count++}>increment</button>
```

- Expected failures: `06-props/inspect-array-method-throws`, `06-props/inspect-array-method-nested`, `04-state/eager-after-array-method-throws`.
- Evidence: The deferral is a boolean since sveltejs/svelte#17004; the fix replaces it by a counter that is reset in a `finally` block.
- Upstream: fixed by sveltejs/svelte#19553, commit f46576c9a, in svelte 5.60.2.

### One write to a `SvelteMap` calls an `$inspect` callback several times {#sec-annex-f-map-one-change}

Violates [[ref:lib.reactivity.map.write-one-change]]. `set`, `delete` and `clear` of a `SvelteMap` write several sources one after the other, and each write runs the eager effects, so an `$inspect` callback that reads the keys, the size and a value is called two or three times, some of them in between the writes.

Minimal reproduction (test `20-stdlib-reactivity/map-write-one-inspect-update`):

```svelte
<script>
	import { SvelteMap } from 'svelte/reactivity';

	const map = new SvelteMap([['a', 1]]);

	$inspect([...map.keys()].join(), map.size, map.get('b')).with((type, keys, size, b) => {
		console.log(`${type} ${keys} ${size} ${b}`);
	});
</script>

<button onclick={() => map.set('b', 2)}>set</button>
<button onclick={() => map.delete('b')}>delete</button>
<button onclick={() => map.clear()}>clear</button>
```

- Expected failures: `20-stdlib-reactivity/map-write-one-inspect-update`.
- Evidence: The algorithms of [[ref:sec-sveltemap]] did not say how the writes are grouped. `SvelteSet` and the other reactive classes were not checked.
- Upstream: fixed by sveltejs/svelte#19543, commit c2b381898, in svelte 5.60.2.

### Teardowns see the new keys of a state proxy {#sec-annex-f-teardown-keys}

Violates [[ref:reactivity.effect.teardown-previous-values]], [[ref:effect.teardown.values]]. A teardown called by a flush sees the previous values of the properties it reads, but `Object.keys` gives the keys after the writes of the batch, and `in` does so for properties that nothing had read before.

Minimal reproduction (test `07-reactivity/teardown-sees-previous-keys`):

```svelte
<script>
	const object = $state({ y: 1, z: 1 });

	$effect(() => {
		object.y;
		return () => {
			console.log(Object.keys(object).join() + ' ' + ('z' in object) + ' ' + ('x' in object));
		};
	});
</script>

<button
	onclick={() => {
		object.x = 1;
		delete object.y;
		delete object.z;
	}}>change</button
>
```

- Expected failures: `07-reactivity/teardown-sees-previous-keys`.
- Evidence: `ownKeys` in `proxy.js` reads `source.v` instead of the value of the teardown view, and the source that a write creates for an unread property does not hold the value of the target as its previous value.
- Upstream: fixed by sveltejs/svelte#19546, commit 229443e4d, in svelte 5.60.2.

### Dependencies are lost after an untracked evaluation of a derived {#sec-annex-f-untracked-derived-deps}

Violates [[ref:reactivity.get.tracks]], [[ref:reactivity.inv.no-lost-updates]]. When a derived is evaluated while a reaction runs but tracking is suspended (in a teardown, or in `untrack` when the derived throws), a source that the derived read is not recorded when the reaction reads it itself, and a dependency that the reaction reads again can be recorded twice and later be removed completely: a keyed each block whose items have a teardown that reads a derived stops following its collection.

Minimal reproduction (test `07-reactivity/derived-read-in-teardown-then-tracked`):

```svelte
<script>
	let a = $state(0);
	let b = $state(0);
	const double = $derived(b * 2);

	$effect(() => {
		const first = a;
		const destroy = $effect.root(() => () => {
			double;
		});
		destroy();
		console.log(first + a + b);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
```

An increment of `b` does not run the effect.

- Expected failures: `07-reactivity/derived-read-in-teardown-then-tracked`, `07-reactivity/derived-read-in-teardown-keeps-each-dependency`, `07-reactivity/derived-untracked-throws-then-tracked`.
- Evidence: The read versions of the suspended run are not refreshed. The fix attributes the deduplication by read version to sveltejs/svelte#17503 and the exposure in each blocks to sveltejs/svelte#19030 (5.58.1). The lost dependencies of [[ref:sec-annex-f-model-lost-deps]] need a nested `flushSync()`; these do not.
- Upstream: fixed by sveltejs/svelte#19507 (issue sveltejs/svelte#19506), commit 828711dda, in svelte 5.61.1.

### An exception in one effect root stops the effects of other roots {#sec-annex-f-root-error-siblings}

Violates [[ref:reactivity.error.effect-no-boundary-ends-flush]], [[ref:reactivity.inv.error-containment]]. When an effect without a boundary throws during a flush, the effects of other effect roots that were scheduled in that flush and had not run keep the status and the traversal markers of the failed flush, and later writes to their dependencies do not schedule them again.

Minimal reproduction (test `07-reactivity/error-root-keeps-other-roots`):

```js
let trigger = $state(0);
let other = $state(0);

export const log = [];

export function start() {
	const first = $effect.root(() => {
		$effect.pre(() => {
			if (trigger === 1) {
				other = 1;
				throw new Error('boom');
			}
		});
	});

	const second = $effect.root(() => {
		$effect.pre(() => {
			log.push(other);
		});
	});

	return () => {
		first();
		second();
	};
}

export function fail() {
	trigger = 1;
}

export function set(value) {
	other = value;
}
```

- Expected failures: `07-reactivity/error-root-keeps-other-roots`, `90-formal-pkg-07-reactivity-13/root-after-throw-elsewhere [client]`, `07-reactivity/error-root-keeps-effect-whose-first-run-threw [client]`, `90-formal-pkg-07-reactivity-14/created-by-derived [client]`, `90-formal-pkg-07-reactivity-14/creator-writes-and-throws [client]`, `90-formal-pkg-07-reactivity-14/second-dependency [client]`, `90-formal-pkg-07-reactivity-14/two-exceptions [client]`.
- Evidence: The unit tests of the fix cover errors in sibling roots. The test also fails on 5.55.0. After an exception in the traversal, `#process_step` (`reactivity/batch.js`) calls `reset_branch` only for the root that was being traversed. An effect of another root that a write of the traversal had marked stays dirty, and `mark` does not schedule an effect that is dirty already. Step 3.b of [[ref:sec-flushbatch]] had left these effects `dirty` too and was corrected (step 3.b.ii). Found by the Lean model of package 07-reactivity-14.
- Upstream: fixed by sveltejs/svelte#19646, commit d404d7ac0, in svelte 5.61.0.

### Deriveds read outside a reaction are evaluated again while a batch is pending {#sec-annex-f-derived-pending-reruns}

Violates [[ref:derived.memo]]. In async mode, while another batch is pending (for example because the content of a boundary waits for a promise), a derived that reads another derived that no reaction depends on yet is never found to be current. If a chain of deriveds is read where nothing tracks it and then read again, each level evaluates the level below twice, so according to the fix the number of evaluations grows exponentially with the length of the chain, although no dependency changed.

Minimal reproduction (test `08-async/derived-chain-memoized-while-boundary-pending`; `Row.svelte`, rendered while the content of a `svelte:boundary` is pending):

```svelte
<script>
	import { stats } from './stats.js';

	let n = $state(0);
	const a = $derived((stats.runs++, n + 1));
	const b = $derived((stats.runs++, a + 1));
	const c = $derived((stats.runs++, b + 1));
	const d = $derived((stats.runs++, c + 1));

	// a read that nothing tracks
	const initial = (() => d)();
</script>

<p>{initial} {d}</p>
```

The four deriveds are evaluated 11 times instead of 4.

- Expected failures: `08-async/derived-chain-memoized-while-boundary-pending`.
- Evidence: The view of a pending batch does not cache a derived that is not connected, and the run that reads it records a version that never matches (`seen_version` in `runtime.js`). The fix names 5.58.1 (sveltejs/svelte#19030) as its origin, but the test also fails on 5.53.0, 5.55.0 and 5.58.0. [[ref:sec-annex-f-model-retained]] is another mechanism.
- Upstream: fixed by sveltejs/svelte#19368 (issue sveltejs/svelte#19366), commit b69c8828f, in svelte 5.60.0.

### The `then` getter of a later awaited thenable is not tracked {#sec-annex-f-thenable-getter}

Violates [[ref:async.expr.context-restored]], [[ref:async.expr.update]]. `await` reads the `then` property of its operand synchronously. In an async expression with several suspending awaits, the reactive context is removed before that read, so state read by the `then` getter of every awaited thenable but the first is not a dependency of the expression.

Minimal reproduction (test `08-async/expr-thenable-getter-tracked-after-await`):

```svelte
<script>
	let a = $state(1);
	let b = $state(1);

	// reads its state in the `then` getter, not when it is created
	const first = {
		get then() {
			const value = a;
			return (resolve) => resolve(value);
		}
	};
	const second = {
		get then() {
			const value = b;
			return (resolve) => resolve(value);
		}
	};
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
<p>{(await first) + ' ' + (await second)}</p>
```

- Expected failures: `08-async/expr-thenable-getter-tracked-after-await [client]`, `08-async/expr-thenable-getter-tracked-after-await [hydrate]`.
- Evidence: `save` (`reactivity/async.js`) removes the context before it awaits the promise. According to the fix this is a regression of 5.57.0 (sveltejs/svelte#18694), and SvelteKit remote queries register their dependency in that getter.
- Upstream: fixed by sveltejs/svelte#19513, commit b55384de5, in svelte 5.60.0.

### Calling an async function ends the reactive context in development mode {#sec-annex-f-dev-nested-await}

Violates [[ref:async.expr.context-restored]], [[ref:async.expr.update]]. In development mode, when an async expression calls an async function of the component after one of its own suspending awaits, the `await` of that function removes the reactive context although the expression is still being evaluated. State that the expression reads after the call is not a dependency. Production mode is not affected.

Minimal reproduction (test `08-async/dev-expr-await-of-inline-async-function`):

```svelte
<script>
	let count = $state(1);
	let suffix = $state('a');

	async function identity(x) {
		return await x;
	}
</script>

<button onclick={() => count++}>count</button>
<button onclick={() => (suffix = 'b')}>suffix</button>
<p>{await identity(await count)}</p>
<p>{(await count, identity(count), suffix)}</p>
```

- Expected failures: `08-async/dev-expr-await-of-inline-async-function [client]`, `08-async/dev-expr-await-of-inline-async-function [hydrate]`.
- Evidence: `track_reactivity_loss` (`reactivity/async.js`), which exists only for the warning `await_reactivity_loss`, calls `unsave()` synchronously. The issue also reports a crash for a nested inline async function; it was not reproduced here.
- Upstream: fixed by sveltejs/svelte#19181 (issue sveltejs/svelte#19180), commit 890f87332, in svelte 5.60.2.

### What an expression evaluates after its last `await` loses its context {#sec-annex-f-await-last}

Violates [[ref:async.expr.context-restored]], [[ref:async.derived.rerun]], [[ref:async.ssr.script]], [[ref:context.in-reaction]]. When an `await` is the last operand of a template expression or `$derived` expression, the context is not restored after it, although the operation that uses the operand is evaluated later. State read by a function that is called with an awaited argument is not tracked, and `getContext` called there throws `lifecycle_outside_component`. The conversion of the operand of `-=` and a chunk of a `style:` value after an awaited chunk are affected in the same way.

Minimal reproduction (test `08-async/expr-call-of-awaited-argument-tracked`):

```svelte
<script>
	let b = $state(10);

	function plus_b(n) {
		return n + b;
	}

	const d = $derived(plus_b(await Promise.resolve(1)));
</script>

<button onclick={() => b++}>b</button>
<p>{d}</p>
<p>{plus_b(await Promise.resolve(2))}</p>
```

- Expected failures: `08-async/expr-call-of-awaited-argument-tracked [client]`, `08-async/expr-call-of-awaited-argument-tracked [hydrate]`, `08-async/expr-compound-assignment-of-awaited-value-tracked [client]`, `08-async/expr-compound-assignment-of-awaited-value-tracked [hydrate]`, `08-async/style-directive-chunk-after-await-tracked [client]`, `08-async/style-directive-chunk-after-await-tracked [hydrate]`, `08-async/ssr-context-after-await-in-derived`.
- Evidence: `is_last_evaluated_expression` (`2-analyze/visitors/AwaitExpression.js`) looks only for operands that follow the `await`, not for the call, conversion or assignment that follows it, and it stops at the expression tag of one chunk.
- Upstream: fixed by sveltejs/svelte#19570, commit 1850784b2, in svelte 5.61.1.

### Declarators after an awaited `$derived` in a declaration tag have no context {#sec-annex-f-decl-await-context}

Violates [[ref:decl.await.context]], [[ref:context.get]]. In a declaration tag with several declarators, the ones that follow an awaited `$derived` are evaluated on the client without component context: `getContext` throws `lifecycle_outside_component`, and the content is not shown. The same holds for the declarators that follow one without a rune whose initializer evaluates nothing after its last `await`: in `{const a = await load(), b = getContext('greeting')}` the second initializer throws `lifecycle_outside_component`, and in `{const a = await load(), b = $derived(await load())}` it throws `async_derived_orphan`. With `await load() + 1`, or with the declarators in separate tags, both work.

Minimal reproduction (test `08-async/declaration-tag-context-after-awaited-derived`; `Child.svelte`, whose parent calls `setContext('greeting', 'world')`):

```svelte
<script>
	import { getContext } from 'svelte';
</script>

{#if true}
	{const a = $derived(await 1), b = getContext('greeting')}
	<p>{a} {b}</p>
{/if}
```

- Expected failures: `08-async/declaration-tag-context-after-awaited-derived [client]`, `08-async/declaration-tag-context-after-awaited-derived [hydrate]`, `10-template-tags/decl-await-context-plain-declarator [client]`, `10-template-tags/decl-await-context-plain-declarator [hydrate]`.
- Evidence: The declarators of a tag are compiled to one async function in which the `await` of the derived does not restore the context. The server renders `1 world`.
- Upstream: fixed by sveltejs/svelte#19570, commit 1850784b2, in svelte 5.61.1.

### `getContext` after an `await` reads the context of another render {#sec-annex-f-ssr-context-leak}

Violates [[ref:context.outside]], [[ref:context.get]], [[ref:reactivity.server.abort-signal]], [[ref:async.ssr.abort-signal-outside-render]]. During asynchronous server rendering, `getContext` called after an `await` in an async function of a component returns the context of whichever render restored its context last, if that render is suspended, instead of throwing `lifecycle_outside_component`. Two concurrent renders can so exchange the values of their contexts, which can hold request data. For the same reason `getAbortSignal()` called outside every render returns the signal of the suspended render, which is aborted when that render ends. The context also stays set after a boundary has handled an asynchronous rejection, while the render waits for later content. It stays set for good when a synchronous render has failed with `await_invalid` and an asynchronous render starts before the `await` of the failed one has settled: the second render takes the context of the first one for the context outside of it, and restores it when it ends.

Minimal reproduction (test `08-async/ssr-context-not-leaked-between-renders`; `Reader.svelte` is rendered with the context `secret: 'reader'` and `Other.svelte` with `secret: 'other'`; `gate` is resolved after `entered` was called and before `second` is resolved, and `Reader` renders `other`):

`Reader.svelte`:

```svelte
<script>
	import { getContext } from 'svelte';

	let { gate } = $props();

	async function read() {
		await gate;
		return getContext('secret');
	}
</script>

<p>{await read()}</p>
```

`Other.svelte`:

```svelte
<script>
	let { first, second, entered } = $props();
</script>

{#if true}
	{@const value = (await first, entered(), await second)}
	<p>{value}</p>
{/if}
```

- Expected failures: `08-async/ssr-context-not-leaked-between-renders`, `07-reactivity/server-abort-signal-outside-while-expression-waits`, `07-reactivity/server-abort-signal-outside-after-handled-rejection`.
- Evidence: `save` (`internal/server/context.js`) sets the module-level `ssr_context` when an expression resumes, and nothing clears it when that expression suspends again. A `$derived` whose last operand is awaited ([[ref:sec-annex-f-await-last]]) reads the foreign context in the same way (reproduced, no test). `#collect_content_async` (`internal/server/renderer.js`) sets the context before it renders the `failed` snippet of a boundary and does not reset it.
- Upstream: fixed by sveltejs/svelte#19570, commit 1850784b2, in svelte 5.61.1.

### The context is lost inside the statement of a top-level await {#sec-annex-f-script-await-context}

Violates [[ref:async.script.context-restored]], [[ref:async.script.effects-after-await]], [[ref:async.ssr.script]], [[ref:async.ssr.abort-signal]]. After a top-level await of the instance script, the component context is restored for the next statement, but not for the rest of the statement that contains the `await`. A function called with the awaited value, the `catch` clause of a rejected await and the later iterations of a loop that awaits cannot call `getContext` or `onMount`. On the server, `getAbortSignal()` called there returns a new signal that is never aborted instead of the signal of the render.

Minimal reproduction (test `08-async/script-context-in-statement-after-await`; `Child.svelte`, whose parent sets the context `key`):

```svelte
<script>
	import { getContext, onMount } from 'svelte';

	function setup(id) {
		onMount(() => console.log(`mounted ${id}`));
		return `${id} ${getContext('key')}`;
	}

	const result = setup(await Promise.resolve(42));
</script>

<p>{result}</p>
```

- Expected failures: `08-async/script-context-in-statement-after-await`, `08-async/ssr-context-in-statement-after-await`, `08-async/script-context-after-rejected-await`, `08-async/script-context-in-loop-after-await`, `08-async/ssr-abort-signal-in-statement-after-await`.
- Evidence: The statements with an `await` are emitted without the code that restores the context after each `await`, which template expressions have.
- Upstream: fixed by sveltejs/svelte#19674 (issue sveltejs/svelte#19665), commit d22aa10ba, in svelte 5.61.1.

### A `style:` shorthand does not wait for the script {#sec-annex-f-style-shorthand-async}

Violates [[ref:style.shorthand]], [[ref:async.script.suspend]]. An element with a `style:` shorthand that names a variable set after a top-level await is created without waiting for the script, and the property is never set, on the client and on the server. The long form (`style:color={color}`) and the `class:` shorthand wait as required.

Minimal reproduction (test `08-async/style-shorthand-waits-for-script-await`):

```svelte
<script>
	let color = await Promise.resolve('red');
</script>

<div style:color></div>
```

- Expected failures: `08-async/style-shorthand-waits-for-script-await`.
- Evidence: The analysis of the shorthand records its binding as a dependency only if the binding is already known to depend on a script step (`2-analyze/visitors/StyleDirective.js`), which is determined later. sveltejs/svelte#19128 reports it. The server defect of [[ref:sec-annex-f-shorthand-server]] is separate, but was corrected by the same pull request.
- Upstream: fixed by sveltejs/svelte#19100 (issue sveltejs/svelte#19128), commit 1bd87db93, in svelte 5.61.1.

### Content does not wait for async bindings read by a synchronous derived {#sec-annex-f-derived-async-later}

Violates [[ref:async.script.suspend]], [[ref:async.derived.value]]. The expression of a `$derived` declaration is evaluated only when the derived is read ([[ref:derived.lazy.expression]]), so it may read an async derived that is declared later. The compiler does not see that dependency: content that reads the synchronous derived is created before the async derived exists, and rendering throws a TypeError on the client and on the server. A template expression that calls the function directly waits as required.

Minimal reproduction (test `08-async/derived-function-reads-later-async-derived`):

```svelte
<script>
	function get() {
		return b;
	}

	const a = $derived(get());
	const b = $derived(await Promise.resolve(42));
</script>

<p>{a}</p>
```

- Expected failures: `08-async/derived-function-reads-later-async-derived`, `08-async/derived-reads-later-async-derived`.
- Evidence: `calculate_blockers` (`2-analyze/index.js`) traces the bindings that functions read after it has determined which bindings are async, but not those of deriveds.
- Upstream: fixed by sveltejs/svelte#19697 (issue sveltejs/svelte#17251), commit 2a6fd9a11, after svelte 5.61.1.

### Components with custom properties that wait for async work do not hydrate {#sec-annex-f-css-props-async-hydrate}

Violates [[ref:async.hydrate.resolved]], [[ref:css.custom-property.wrapper]]. When a component element has a custom property attribute and one of its attributes depends on async work, hydration fails with an uncaught exception. The server puts the wrapper element inside the markers of the async block, whereas the client has the wrapper in the enclosing template and takes the opening marker for it.

Minimal reproduction (test `08-async/hydrate-component-custom-properties`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';

	await Promise.resolve();
	const width = '10rem';
</script>

<Child --width={width} />
```

`Child.svelte`:

```svelte
<p>child</p>
```

- Expected failures: `08-async/hydrate-component-custom-properties [hydrate]`.
- Evidence: The test also fails on 5.55.0.
- Upstream: fixed by sveltejs/svelte#19356 (issue sveltejs/svelte#19355), commit 5a759b415, in svelte 5.60.2.

### Hydration mismatches after an await are not recovered from {#sec-annex-f-hydrate-async-mismatch}

Violates [[ref:api.hydrate.mismatch-async]], [[ref:api.hydrate.mismatch-recover]]. Content that depends on an async expression is hydrated after `hydrate` has returned, outside the code that recovers from a hydration mismatch. A mismatch in it leaves the content half hydrated: it is visible, but its state changes no longer update it.

Minimal reproduction (test `08-async/hydrate-mismatch-after-await-recovers`; `Field.svelte`, hydrated after an element was inserted behind the `input`):

```svelte
<script>
	let count = $state(0);
</script>

{#if await Promise.resolve(true)}
	<input />
	{#if true}
		<button onclick={() => count++}>{count}</button>
	{/if}
{/if}
```

After a click the button still shows `0`.

- Expected failures: `08-async/hydrate-mismatch-after-await-recovers`, `90-formal-pkg-18-ssr-hydration-04/async-mismatch`.
- Evidence: The deferred part of `async` (`dom/blocks/async.js`) does not catch the hydration error. The issue describes a password manager that inserts an element next to an input. The fix renders the affected block again and keeps the hydrated nodes outside it. See also [[ref:sec-annex-f-hydrate-async-element-in-text]].
- Upstream: fixed by sveltejs/svelte#19214 (issue sveltejs/svelte#19213), commit 903985277, in svelte 5.61.1.

### Content created again after async hydration outlives its block {#sec-annex-f-async-hydrate-ownership}

Violates [[ref:async.hydrate.resolved]], [[ref:if.update.switch]]. During hydration, content that waits for async work and is the only content of a block takes the opening marker of the enclosing block as its own start. When that content is removed, the marker goes with it, and content created there later is not removed with the enclosing block.

Minimal reproduction (test `08-async/hydrate-sole-child-replaced-then-parent-removed`; `Home.svelte` has `const value = await 'ready';` in its script; after hydration, `inner` is set to false and to true, then `outer` to false):

```svelte
<script>
	import Home from './Home.svelte';

	let outer = $state(true);
	let inner = $state(true);
</script>

<button onclick={() => (outer = !outer)}>outer</button>
<button onclick={() => (inner = !inner)}>inner</button>

<div>
	{#if outer}
		{#if inner}
			<Home />
		{/if}
	{/if}
</div>
```

- Expected failures: `08-async/hydrate-sole-child-replaced-then-parent-removed [hydrate]`.
- Evidence: The assignment of the marker was added by sveltejs/svelte#18371 (5.56.2).
- Upstream: fixed by sveltejs/svelte#18960 (issue sveltejs/svelte#18959), commit abcc2b688, in svelte 5.60.2.

### A synchronously settled thenable breaks the async expressions after it {#sec-annex-f-await-sync-async-sibling}

Violates [[ref:await.sync-settle]], [[ref:async.expr.value]]. When the thenable of an await block settles inside its `then` method while the enclosing branch is created, an async expression later in that branch throws a TypeError (`Cannot read properties of null (reading 'merged')`) and the branch is not shown.

Minimal reproduction (test `08-async/await-block-sync-thenable-before-async-expression`):

```svelte
<script>
	let open = $state(false);
	const cached = {
		then(resolve) {
			resolve?.('cached');
		}
	};
</script>

<button onclick={() => (open = true)}>open</button>
{#if open}
	{#await cached then value}<p>{value}</p>{/await}
	<output>{await Promise.resolve('child')}</output>
{/if}
```

- Expected failures: `08-async/await-block-sync-thenable-before-async-expression`.
- Evidence: The settlement handler assumed an asynchronous continuation and cleared the current batch and context during rendering. [[ref:sec-annex-f-await-sync]] is about the same handler during hydration.
- Upstream: fixed by sveltejs/svelte#19556 (issue sveltejs/svelte#19555), commit ba40277f3, in svelte 5.60.2.

### A thenable that settles inside `then` leaves its changes unflushed {#sec-annex-f-await-sync-batch}

Violates [[ref:await.sync-settle]], [[ref:await.non-thenable]], [[ref:await.rejected-without-catch]]. When a thenable calls a callback inside `then` while the block is created, the block shows the clause and never changes again: later values of the expression are ignored, and a boundary does not show the reason of a rejection without a catch clause. When the expression changes to such a thenable in a `flushSync` and the block already shows the same clause, the clause keeps the old value. Without a catch clause and without a boundary, the reason of such a rejection is lost: neither `mount` nor the flush throws it.

Minimal reproduction (test `90-formal-pkg-09-control-flow-09/defect-sync-stuck`): after the click the block still shows `a`.

```svelte
<script>
	let p = $state.raw({ then(fulfil) { fulfil?.('a'); } });
</script>

<button onclick={() => (p = 'b')}>b</button>
{#await p}wait{:then v}<b>{v}</b>{/await}
```

- Expected failures: `90-formal-pkg-09-control-flow-09/defect-sync-stuck`, `90-formal-pkg-09-control-flow-09/defect-sync-same-clause`, `90-formal-pkg-09-control-flow-09/defect-sync-uncaught`.
- Evidence: The same changes are rendered when the thenable settles later. The settlement handler (`dom/blocks/await.js`) assumed an asynchronous continuation: it ended with `unset_context`, which cleared the context of the run in progress, and `handle_error` does nothing with an exception when there is no active effect. [[ref:sec-annex-f-await-sync-async-sibling]] is another effect of the same handler, and [[ref:sec-annex-f-await-sync]] is about hydration. Found by the Lean model of package 09-control-flow-09.
- Upstream: fixed by sveltejs/svelte#19556 (issue sveltejs/svelte#19555), commit ba40277f3, in svelte 5.60.2.

### A write while new await content waits hides the content for good {#sec-annex-f-await-offscreen-write}

Violates [[ref:async.batch.commit]], [[ref:reactivity.inv.no-lost-updates]]. When the content of an `{#await}` branch waits for async work and state that a binding in the content reads changes in the meantime, the content is not completed when the work settles, and later changes do not update it either.

Minimal reproduction (test `08-async/await-block-write-while-content-waits`):

```svelte
<script>
	let open_gate;
	let resolve;
	const gate = new Promise((r) => (open_gate = r));
	const second = new Promise((r) => (resolve = r));

	let s = $state('a');
	let count = $state(0);
</script>

<button onclick={() => open_gate()}>gate</button>
<button onclick={() => (s = 'b')}>s</button>
<button onclick={() => count++}>count</button>
<button onclick={() => resolve('second')}>resolve</button>

{#await gate then}
	<input bind:value={() => s, (v) => (s = v)} />
	<p>{await second} {count}</p>
{/await}
```

Clicking `gate`, `s` and `resolve` leaves the paragraph empty.

- Expected failures: `08-async/await-block-write-while-content-waits`.
- Evidence: The traversal of the second batch skips the branch, which is not shown yet, after its path was marked, and the marker stays. A regression of 5.58.1: the test passes on 5.58.0.
- Upstream: fixed by sveltejs/svelte#19646 (issue sveltejs/svelte#19399), commit d404d7ac0, in svelte 5.61.0.

### An async derived in a `failed` snippet misses a held change {#sec-annex-f-failed-async-derived}

Violates [[ref:async.derived.rerun]], [[ref:async.batch.rebase]]. When a boundary fails while another batch waits for async work, an async derived created in the `failed` snippet that reads state changed by that batch keeps the value computed from the old state after the batch is committed, while text that reads the same state is updated.

Minimal reproduction (test `08-async/error-failed-snippet-async-derived-held-change`):

`Child.svelte`:

```svelte
<script>
	let { status } = $props();
	const label = $derived(status === 1 ? await Promise.resolve('new') : 'old');
</script>

<p>{status} {label}</p>
```

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';

	let status = $state(0);
	let broken = $state(false);
	const deferred = Promise.withResolvers();

	function boom() {
		throw new Error('boom');
	}
</script>

<button onclick={() => (status = 1)}>go</button>
<button onclick={() => (broken = true)}>fail</button>
<button onclick={() => deferred.resolve('done')}>resolve</button>
<div>{await (status === 0 ? '' : deferred.promise)}</div>

<svelte:boundary>
	{#if broken}{boom()}{/if}
	{#snippet failed()}<Child {status} />{/snippet}
</svelte:boundary>
```

After `go`, `fail` and `resolve` the paragraph shows `1 old`.

- Expected failures: `08-async/error-failed-snippet-async-derived-held-change`.
- Evidence: The runtime creates the content outside the view of a batch, so the first evaluation records the version of the new state, and the later check takes the older result for current. According to the fix, `reset` during a pending update has the same problem (not reproduced).
- Upstream: fixed by sveltejs/svelte#19683 (issue sveltejs/svelte#19682), commit f8e788f9b, in svelte 5.61.1.

### An effect loops through an unchanged derived while another batch is pending {#sec-annex-f-unchanged-derived-loop}

Violates [[ref:reactivity.inv.no-spurious-reruns]], [[ref:reactivity.inv.equality-cutoff]], [[ref:reactivity.derived.maybe-dirty-check]]. While a batch waits for async work, an effect that reads a derived and then writes, inside `untrack`, a dependency of that derived runs again although the derived keeps an equal value, and the new run does the same, so the effect repeats.

Minimal reproduction (test `08-async/effect-unchanged-derived-while-batch-pending`):

```svelte
<script>
	import { untrack } from 'svelte';

	let count = $state(0);
	let kick = $state(0);
	let wait = $state(false);
	let runs = 0;

	const positive = $derived(count >= 0);

	$effect(() => {
		positive;
		kick;
		if (++runs > 50) return;
		console.log('effect');
		untrack(() => count++);
	});
</script>

<button onclick={() => (wait = true)}>wait</button>
<button onclick={() => kick++}>kick</button>

<svelte:boundary>
	{await (wait ? new Promise(() => {}) : 'done')}
</svelte:boundary>
```

After `wait`, one click on `kick` runs the effect until the test stops it.

- Expected failures: `08-async/effect-unchanged-derived-while-batch-pending`.
- Evidence: The write removes the value of the derived from the cache of the batch's view, and the run then records no version for it, which counts as a change. A regression of 5.58.1: the test passes on 5.58.0.
- Upstream: fixed by sveltejs/svelte#19692 (issue sveltejs/svelte#19494), commit 9482f4714, after svelte 5.61.1.

### `$effect.pending()` causes a false `await_reactivity_loss` {#sec-annex-f-reactivity-loss-pending}

Violates [[ref:async.warn.reactivity-loss]]. In development mode, when an async function called by an async expression continues after an `await` and `$effect.pending()` is updated before the runtime stops tracking that function, the reads that the runtime makes for the update are attributed to the function, and `await_reactivity_loss` is emitted although the function reads no state.

Minimal reproduction (test `08-async/warn-reactivity-loss-not-for-effect-pending`):

```svelte
<script>
	let value = $state('a');

	async function read(value) {
		await Promise.resolve();
		return value;
	}
</script>

<button onclick={() => (value = 'b')}>update</button>

<svelte:boundary>
	<p>{await read(value)}</p>
	{#if $effect.pending() > 0}<span>loading</span>{/if}
	{#snippet pending()}<p>pending</p>{/snippet}
</svelte:boundary>
```

- Expected failures: `08-async/warn-reactivity-loss-not-for-effect-pending`.
- Evidence: The test passes on 5.53.0 and fails on 5.55.0.
- Upstream: fixed by sveltejs/svelte#19653 (issue sveltejs/svelte#19652), commit 88c259bd8, in svelte 5.61.0.

### `$effect.pending()` is updated after the content it counts {#sec-annex-f-pending-commit}

Violates [[ref:async.effect-pending.count]], [[ref:async.batch.atomic]]. When the last runs of a batch settle inside a boundary whose content is already shown, the resolved content is committed while `$effect.pending()` still counts those runs; the count becomes 0 in a later flush. The test observes the DOM with a `MutationObserver`.

Minimal reproduction (test `08-async/effect-pending-commit-with-content`):

```svelte
<script>
	let resolvers = [];

	function load(value) {
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}

	let value = $state(0);
</script>

<button onclick={() => value++}>increment</button>
<button onclick={() => resolvers.splice(0).forEach((fn) => fn())}>resolve</button>

<svelte:boundary>
	<output>
		{#key value}
			{const title = $derived(await load(`title ${value}`))}
			<h2>{title}</h2>
		{/key}
		<p>{$effect.pending()}</p>
	</output>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
```

- Expected failures: `08-async/effect-pending-commit-with-content`.
- Evidence: The flush of the batch is scheduled before the update of the count, which the fix attributes to sveltejs/svelte#19030 (5.58.1).
- Upstream: fixed by sveltejs/svelte#19497 (issue sveltejs/svelte#19496), commit bcdc649a7, in svelte 5.60.0.

### Work of a removed async const tag is still counted {#sec-annex-f-pending-const-destroyed}

Violates [[ref:async.pending.destroyed-work]], [[ref:async.effect-pending.count]]. When a branch is removed while an async const tag in it is pending, `$effect.pending()` keeps counting the tag and the content that waits for it, also after the promise settles. In the same way, a component that is destroyed while its instance script waits for the first value of an async derived keeps the boundary around it on its `pending` snippet for ever (test `08-async/pending-destroyed-script-derived`).

Minimal reproduction (test `08-async/effect-pending-const-tag-branch-destroyed`):

```svelte
<script>
	let show = $state(false);
</script>

<button onclick={() => (show = !show)}>toggle</button>
<span>{$effect.pending()}</span>

{#if show}
	{@const value = await new Promise(() => {})}
	<p>{value}</p>
{/if}
```

After two clicks the count is 2 instead of 0.

- Expected failures: `08-async/effect-pending-const-tag-branch-destroyed`, `08-async/pending-destroyed-script-derived`, `90-formal-pkg-08-async-08/defect-destroyed-derived`.
- Evidence: The teardown of an async expression (`async_expression` in `reactivity/deriveds.js`) rejects its runs but not the promise of its initialization. An await in an expression tag is withdrawn correctly. The number of counted runs of a pending const tag is another defect ([[ref:sec-annex-f-effect-pending-const]]).
- Upstream: fixed by sveltejs/svelte#19353 (issue sveltejs/svelte#19352), commit 9aac31104, in svelte 5.60.2.

### Effects of a pending batch are visible to other batches {#sec-annex-f-pending-batch-effects}

Violates [[ref:async.batch.effects]], [[ref:async.batch.independent]], [[ref:async.batch.merge]]. When code that resumes after an `await` writes state or creates an effect while its batch still has pending work, the affected effects are scheduled at once instead of when the batch is processed. If another batch commits first, an effect that depends on the write runs again without a visible change; an effect created by an async expression is lost when its batch is merged into another one; and in development mode the runtime throws `invariant_violation` ("Batch has scheduled effects"). The last two tests fail only in development mode, with that check.

Minimal reproduction (test `08-async/expr-write-isolated-from-other-batch`):

```svelte
<script>
	import { untrack } from 'svelte';

	let show = $state(false);
	let count = $state(0);
	let other = $state(0);
	let release_1, release_2;
	const p1 = new Promise((resolve) => (release_1 = resolve));
	const p2 = new Promise((resolve) => (release_2 = resolve));

	$effect(() => {
		console.log(`count:${count}`);
	});

	$effect(() => {
		console.log(`other:${other}`);
	});
</script>

<button onclick={() => (show = true)}>show</button>
<button onclick={() => release_1()}>p1</button>
<button onclick={() => other++}>other</button>
<button onclick={() => release_2()}>p2</button>

<output>
	{#if show}
		<p>{(await p1, untrack(() => count++), await p2, 'ready')}</p>
	{/if}
</output>
```

Set `show`, resolve `p1`, then increment `other`: the effect logs `count:0` a second time.

- Expected failures: `08-async/expr-write-isolated-from-other-batch`, `08-async/batch-merge-keeps-created-effect`, `08-async/script-write-isolated-from-other-batch`, `08-async/script-effect-after-await-with-other-write`.
- Evidence: One change upstream corrected all four tests, which follow its samples. sveltejs/svelte#19401 reports another symptom.
- Upstream: fixed by sveltejs/svelte#19572 (issue sveltejs/svelte#19455), commit bf43070d9, in svelte 5.61.0.

### A second update runs the effects of a branch that is being replaced {#sec-annex-f-outgoing-branch}

Violates [[ref:async.batch.new-content]], [[ref:async.batch.wait]], [[ref:async.expr.untaken-branch]]. While an if block keeps its old branch because the update that removes it is pending, a second update of the same state evaluates the expressions of the old branch with the new value. An expression that relies on the condition of the branch throws, and an async expression starts work that nothing needs.

Minimal reproduction (test `08-async/batch-outgoing-branch-second-update`):

```svelte
<script>
	let key = $state('x');
	const detail = $derived(key ? { key } : null);
	const resolvers = [];

	function delay() {
		return new Promise((resolve) => resolvers.push(() => resolve('done')));
	}
</script>

<button onclick={() => (key = null)}>null</button>
<button onclick={() => (key = '')}>empty</button>
<button onclick={() => resolvers.shift()?.()}>resolve</button>

<output>
	{#if detail}
		{#if detail.key}{detail.key}{/if}
	{:else}
		{await delay()}
	{/if}
</output>
```

Clicking `null` and then `empty` before the promise settles throws `TypeError: Cannot read properties of null (reading 'key')`. In the test `08-async/batch-view-removed-branch-not-evaluated` the second update calls the function of an async expression in the removed branch.

- Expected failures: `08-async/batch-outgoing-branch-second-update`, `08-async/batch-view-removed-branch-not-evaluated [client]`.
- Evidence: The batch of the second update includes the writes of the first one, but not the information that the first one skips the old branch (`Batch`, `reactivity/batch.js`).
- Upstream: fixed by sveltejs/svelte#19574 (issue sveltejs/svelte#19109), commit 828af4a17, in svelte 5.61.1.

### Inserted each items with an awaited prop are not shown {#sec-annex-f-each-awaited-component}

Violates [[ref:each.keyed.insert]], [[ref:each.keyed.order]]. When the content of an each block is only a component with an awaited prop, or only a render tag with an awaited argument, an item inserted later is never put into the document, also after its promise has settled.

Minimal reproduction (test `08-async/each-inserted-item-component-awaited-prop`; add an item, reverse the list, resolve):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';

	const items = $state([Promise.resolve('a')]);
	const { promise, resolve } = Promise.withResolvers();
</script>

<button onclick={() => items.push(promise)}>add</button>
<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => resolve('b')}>resolve</button>

<output>
	{#each items as item (item)}
		<Child label={await item} />
	{/each}
</output>
```

`Child.svelte`:

```svelte
<script>
	let { label } = $props();
</script>

<b>{label}</b>
```

- Expected failures: `08-async/each-inserted-item-component-awaited-prop`, `08-async/each-inserted-item-snippet-awaited-argument`.
- Evidence: Such an item has no template of its own; the component is rendered in a separate branch that owns the nodes, so the item has no nodes to move (`dom/blocks/async.js`). The fix attributes the separate branch to sveltejs/svelte#19030.
- Upstream: fixed by sveltejs/svelte#19667 (issue sveltejs/svelte#19666), commit 1aeb1d97d, in svelte 5.61.1.

### Content that is only a component with a waiting prop is shown next to the `pending` snippet {#sec-annex-f-pending-async-prop}

Violates [[ref:async.pending.initial]]. When the content of a boundary is only a component with a prop that waits for the script, and the component has async work of its own, the component is shown together with the `pending` snippet while that work is pending.

Minimal reproduction (test `08-async/pending-component-with-async-prop`; `first` settles, `second` does not):

```svelte
<script>
	import Child from './Child.svelte';

	let { first, second } = $props();

	await first.promise;
	const p = 1;
</script>

<svelte:boundary>
	<Child {p} promise={second.promise} />

	{#snippet pending()}pending{/snippet}
</svelte:boundary>
```

`Child.svelte`:

```svelte
<script>
	let { p, promise } = $props();
</script>

<p>content {p} {await promise}</p>
```

- Expected failures: `08-async/pending-component-with-async-prop [client]`.
- Evidence: Such a component is rendered in a separate branch since sveltejs/svelte#19030, so the content of the boundary has no nodes of its own that could be moved out of the document. The cause is that of [[ref:sec-annex-f-each-awaited-component]].
- Upstream: fixed by sveltejs/svelte#19667, commit 1aeb1d97d, in svelte 5.61.1.

### A pending boundary shows an uncommitted or a stale value {#sec-annex-f-pending-boundary-reveal}

Violates [[ref:async.batch.wait]], [[ref:async.batch.atomic]], [[ref:async.pending.initial]]. A boundary that still shows its `pending` snippet when a batch changes the state its content reads is revealed with a wrong value: with an async expression that calls `getAbortSignal()`, the value of a batch that is not committed; otherwise, after the batch is committed, the result for the value before the commit.

Minimal reproduction (test `08-async/pending-boundary-abort-signal-uncommitted-value`):

```svelte
<script>
	import { getAbortSignal } from 'svelte';

	let count = $state(0);

	const pending = new Map();

	function load(key, value, signal) {
		return new Promise((resolve) => pending.set(key + value, () => resolve(key + value)));
	}

	export function set(value) {
		count = value;
	}
	export function settle(key) {
		pending.get(key)();
	}
</script>

<p>{count} {await load('a', count)}</p>

<svelte:boundary>
	<div>{await load('b', count, getAbortSignal())}</div>

	{#snippet pending()}
		<i>pending</i>
	{/snippet}
</svelte:boundary>
```

- Expected failures: `08-async/pending-boundary-abort-signal-uncommitted-value`, `08-async/pending-boundary-stale-after-commit`.
- Evidence: Found by the Lean model of [[ref:sec-annex-d-async-full]]. The fix reveals boundaries when a batch is committed. The tests also fail on 5.53.0.
- Upstream: fixed by sveltejs/svelte#19490, commit 0dfc773fb, in svelte 5.60.1.

### State proxies lose or show properties of forks and pending batches {#sec-annex-f-fork-proxy}

Violates [[ref:async.fork.discard]], [[ref:async.fork.reverted]], [[ref:async.batch.view]], [[ref:state.proxy.has]], [[ref:state.proxy.ownkeys]]. When the function of a fork assigns or deletes a property of a state proxy that nothing has read before, or truncates an array whose elements nothing has read, the property is missing after the fork is discarded. Conversely, a property that the function adds is not seen by `in` and `Object.keys` in the function itself if a reaction has tested it with `in` before. A property that a pending batch adds is shown by a later independent batch that is committed first.

Minimal reproduction (test `08-async/fork-discard-restores-unread-properties`):

```svelte
<script>
	import { fork } from 'svelte';

	const updated = $state({ x: 1 });
	const deleted = $state({ x: 1 });
	const list = $state([1, 2]);

	function run() {
		fork(() => {
			updated.x = 2;
			delete deleted.x;
			list.length = 0;
		}).discard();
		console.log(JSON.stringify([updated, deleted, list]));
	}
</script>

<button onclick={run}>run</button>
```

- Expected failures: `08-async/fork-discard-restores-unread-properties`, `08-async/fork-proxy-new-key-visible-in-fork`, `08-async/batch-added-property-held`.
- Evidence: The traps of `proxy.js` create the source of an unread property with the value `undefined` or the marker of an absent property instead of the value of the target, and `has`, `ownKeys` and `set` read `source.v`, which does not depend on the view of a batch. sveltejs/svelte#19557 (open) also reports the last case, together with [[ref:sec-annex-f-batch-svelte-map]].
- Upstream: fixed by sveltejs/svelte#19546 (issue sveltejs/svelte#18943), commit 229443e4d, in svelte 5.60.2.

### Each items of an uncommitted batch are shown with its values {#sec-annex-f-offscreen-item}

Violates [[ref:async.batch.wait]], [[ref:async.fork.speculative]], [[ref:async.fork.reverted]]. An item that a pending batch or a fork created for an each block is kept outside the document. If another update reconciles the block without the item, and a later one selects it, the item is inserted as the uncommitted batch rendered it, so the DOM shows state that is not committed.

Minimal reproduction (test `08-async/fork-each-item-shown-outside-fork`):

```svelte
<script>
	import { fork } from 'svelte';

	let list = $state([0, 1]);
	let extra = $state(false);
	let label = $state('real');
	let f;

	const items = $derived([...new Set(extra ? [...list, 2] : list)]);
</script>

<button onclick={() => (f = fork(() => { extra = true; label = 'fork'; }))}>fork</button>
<button onclick={() => (list = [1, 0])}>reorder</button>
<button onclick={() => (list = [1, 0, 2])}>add</button>
<button onclick={() => f.discard()}>discard</button>
<output>{#each items as x (x)}<p>{x} {label}</p>{/each}</output>
```

After the three clicks the last item is `2 fork` instead of `2 real`.

- Expected failures: `08-async/fork-each-item-shown-outside-fork`, `08-async/batch-each-item-of-pending-batch-shown-by-later`.
- Evidence: According to the regression samples of the fix, the reconciliation pauses the item that is outside the document, and adopting a paused item does not bring it up to date in the view of the adopting batch.
- Upstream: fixed by sveltejs/svelte#19672, commit a8fbd4e0f, in svelte 5.61.1.

### A committed fork shows a kept branch with old values {#sec-annex-f-fork-kept-branch}

Violates [[ref:async.fork.commit]], [[ref:async.batch.rebase]]. When a branch that a fork selects is removed outside the fork, it is kept for the fork, but it is not updated any more. If state that it reads changes before the fork is committed, the commit inserts the branch with the old values, and does not wait for the async expressions that depend on the change.

Minimal reproduction (test `08-async/fork-commit-kept-branch-revalidated`):

```svelte
<script>
	import { fork } from 'svelte';

	let a = $state(false);
	let b = $state(false);
	let n = $state(0);
	let f;
	let queued = [];

	function load(v) {
		return new Promise((resolve) => queued.push(() => resolve(v)));
	}
</script>

<button onclick={() => queued.splice(0).forEach((r) => r())}>resolve</button>
<button onclick={() => (b = true)}>show</button>
<button onclick={() => (f = fork(() => (a = true)))}>fork</button>
<button onclick={() => (b = false)}>hide</button>
<button onclick={() => n++}>update</button>
<button onclick={() => f.commit()}>commit</button>
<output>
	{#if a || b}
		<p>{n} {await load(n)}</p>
	{/if}
</output>
```

After `show` (with the first load resolved), `fork`, `hide`, `update` and `commit`, the paragraph shows `0 0` at once instead of waiting for `load(1)`.

- Expected failures: `08-async/fork-commit-kept-branch-revalidated`.
- Evidence: `#commit` in `dom/blocks/branches.js` moves the branch out of the document and leaves it inert after its outro, so later batches do not visit it. The fix resumes the kept branch.
- Upstream: fixed by sveltejs/svelte#19672, commit a8fbd4e0f, in svelte 5.61.1.

### Intros of items restored by a fork run outside the document {#sec-annex-f-fork-intro-detached}

Violates [[ref:transition.fn.timing]]. When a fork that selects an item of an each block is committed after the item was removed from the document, the transition function of the item's intro is called before the element is inserted again, so it measures a detached element.

Minimal reproduction (test `08-async/fork-commit-each-intro-in-document`):

```svelte
<script>
	import { fork } from 'svelte';

	let show = $state(true);
	let keep = $state(false);
	let f;

	function intro(node) {
		console.log(node.textContent + ' ' + node.isConnected);
		return { duration: 0 };
	}
</script>

<button onclick={() => (f = fork(() => (keep = true)))}>fork</button>
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => f.commit()}>commit</button>
<output>{#each keep || show ? [1, 2] : [2] as item (item)}<p in:intro>{item}</p>{/each}</output>
```

The commit logs `1 false` instead of `1 true`.

- Expected failures: `08-async/fork-commit-each-intro-in-document`.
- Evidence: The sample `async-fork-each-intro-connected` of the fix states that the intros "must be able to measure the element in the document".
- Upstream: fixed by sveltejs/svelte#19672, commit a8fbd4e0f, in svelte 5.61.1.

### Updates in nested blocks that are closed and opened in one flush are lost {#sec-annex-f-skipped-branch}

Violates [[ref:reactivity.inv.no-lost-updates]], [[ref:batch.inv.flush-completeness]]. When the user effects of one flush deselect a branch of an inner block, then the enclosing branch, and then select both again, the inner branch stays marked as skipped, and a value written in the same flush is not shown in it. The same happens to an item of an each block that is removed and added again, and to a branch that one user effect deselects and a `pre` effect of the next batch selects again: the user effects in it, which were passed over, do not run with the new value (test `07-reactivity/eager-deselected-branch-selected-in-traversal`).

Minimal reproduction (test `09-control-flow/if-nested-toggle-same-flush`):

```svelte
<script>
	let request = $state(0);
	let outer = $state(true);
	let inner = $state(true);
	let value = $state(0);

	$effect(() => {
		if (request > 0) inner = false;
	});
	$effect(() => {
		if (request > 0) outer = false;
	});
	$effect(() => {
		if (request > 0) inner = true;
	});
	$effect(() => {
		if (request > 0) {
			outer = true;
			value = request;
		}
	});
</script>

<button onclick={() => request++}>toggle</button>
<button onclick={() => value++}>value</button>

<output>{#if outer}<b>{#if inner}{value}{/if}</b>{/if}</output>
```

After an increment of `request`, the output stays `0`.

- Expected failures: `09-control-flow/if-nested-toggle-same-flush`, `09-control-flow/each-nested-toggle-same-flush`, `07-reactivity/eager-deselected-branch-selected-in-traversal`.
- Evidence: The inner block is not run again eagerly because its ancestor is skipped at that time, and its later run did not clear the mark. [[ref:sec-runeagerblocks]] did not say that a branch leaves the list of skipped branches and was completed; [[ref:sec-unskipbranch]] says that its effects are checked again.
- Upstream: fixed by sveltejs/svelte#19656 (issue sveltejs/svelte#19634), commit eebb426e0, in svelte 5.61.0.

### A call in the content of an element with a content binding generates an invalid program {#sec-annex-f-contenteditable-call}

Violates [[ref:bind.content.children-static]]. If an expression tag in the content of a `contenteditable` element with `bind:innerHTML`, `bind:innerText` or `bind:textContent` contains a call, the generated client module does not parse. The server output is correct.

Minimal reproduction (test `11-bindings/contenteditable-children-call`):

```svelte
<script>
	let text = $state();
	const label = (key) => `seed ${key}`;
</script>

<div contenteditable="true" bind:textContent={text}><em>{label('x')}</em></div>
```

- Expected failures: `11-bindings/contenteditable-children-call [client]`, `11-bindings/contenteditable-children-call [hydrate]`.
- Evidence: The text of such an element is set once, outside an effect, but its calls are memoized as if there were an effect to declare them, which leaves the placeholder name `#` in the output (`3-transform/client/visitors/shared/fragment.js`).
- Upstream: fixed by sveltejs/svelte#19297, commit f1826a3a1, in svelte 5.60.1.

### A `reset` event on another element than a form throws {#sec-annex-f-reset-non-form}

Violates [[ref:bind.value.form-reset]]. While a bound input is in the document, a bubbling `reset` event dispatched to an element that is not a form, for example by a custom element, causes an uncaught `TypeError` (`evt.target.elements is not iterable`). [[ref:sec-bind-form-reset]] handles only events dispatched to a form.

Minimal reproduction (test `11-bindings/form-reset-event-on-other-element`; `new Event('reset', { bubbles: true })` is dispatched to the `div`):

```svelte
<script>
	let text = $state('hello');
</script>

<input bind:value={text} />
<div>{text}</div>
```

- Expected failures: `11-bindings/form-reset-event-on-other-element`.
- Evidence: The listener on the document reads `elements` of every event target.
- Upstream: fixed by sveltejs/svelte#19830 (issue sveltejs/svelte#19829), commit a67c13fd0, after svelte 5.61.1.

### Arrays assigned by bindings are not deeply reactive {#sec-annex-f-bind-array-proxy}

Violates [[ref:state.decl.write]], [[ref:bind.group.checkbox]], [[ref:bind.select.multiple]]. The array that a checkbox group or a multiple `select` assigns to a `$state` variable is stored as it is, not as a state proxy. After the first change by the user, mutations of the array such as `push` no longer update its readers.

Minimal reproduction (test `11-bindings/group-checkbox-array-deeply-reactive`):

```svelte
<script>
	let selected = $state([]);
</script>

<input type="checkbox" value="a" bind:group={selected} />
<button onclick={() => selected.push('b')}>push</button>
<output>{selected.join(', ')}</output>
```

After the checkbox is checked and the button is clicked, the output is `a` instead of `a, b`.

- Expected failures: `11-bindings/group-checkbox-array-deeply-reactive`, `11-bindings/select-multiple-array-deeply-reactive`.
- Evidence: The client transform of an assignment (`AssignmentExpression.js`) omits the proxy for every element binding with the comment "if an element binding, we know it's a primitive", which is not true for these two.
- Upstream: fixed by sveltejs/svelte#19751, commit 1ecd7e8a2, after svelte 5.61.1.

### Wheel, pointer and touch handlers are attached after actions {#sec-annex-f-pointer-deferred}

Violates [[ref:event.attach.before-actions]]. Listeners for `wheel` and for event types that start with `pointer` or `touch`, if they are not delegated, are added in a later task callback instead of when the element is created. An event of these types that an action or attachment dispatches during its setup does not reach the handler, while other types do.

Minimal reproduction (test `12-events/wheel-dispatched-by-action`):

```svelte
<script>
	function dispatch(node) {
		node.dispatchEvent(new Event('wheel'));
		node.dispatchEvent(new Event('scroll'));
		node.dispatchEvent(new Event('pointerenter'));
	}
</script>

<div
	onscroll={() => console.log('scroll')}
	onwheel={() => console.log('wheel')}
	onpointerenter={() => console.log('pointerenter')}
	use:dispatch
></div>
```

- Expected failures: `12-events/wheel-dispatched-by-action`.
- Evidence: The deferral in `create_event` (`dom/elements/events.js`) is a workaround for a Chrome bug with elements cloned by `cloneNode`; its comment says "TODO: remove this once Chrome fixes this bug". The order relative to actions is a side effect of it. `touch` types follow from the code and were not tested.
- Upstream: fixed by sveltejs/svelte#19561, commit 801d8cfe7, in svelte 5.60.2.

### Sizes of several removed items are read one after the other {#sec-annex-f-animate-fix-several}

Violates [[ref:animate.fix]]. When one update removes several items of an animated each block, the reference reads the computed size of an item after the items before it have been positioned absolutely. In a layout that shares space between the items, such as a flex container, the remaining items have grown by then, so the later items get a wrong inline size during their outro. The test simulates such a container.

Minimal reproduction (test `13-transitions/animate-fix-several-items`):

```svelte
<script>
	let items = $state([1, 2, 3]);

	function move() {
		return { duration: 100 };
	}

	function out() {
		return { duration: 100 };
	}
</script>

<button onclick={() => (items = [1])}>remove</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" animate:move out:out>{item}</li>
	{/each}
</ul>
```

- Expected failures: `13-transitions/animate-fix-several-items`.
- Evidence: `reconcile` (`dom/blocks/each.js`) calls `fix()` for each removed item, and `fix` (`dom/elements/transitions.js`) reads the computed style and then writes the position. Step 5 of [[ref:sec-animateeachupdate]] had the same order and was corrected.
- Upstream: fixed by sveltejs/svelte#18267 (issue sveltejs/svelte#6733), commit dc0dd306f, in svelte 5.60.0.

### Selecting a removed item again restores the inline styles of an earlier removal {#sec-annex-f-animate-unfix-stale}

Violates [[ref:animate.unfix]], [[ref:animate.fix.positioned]]. An item of an animated each block whose position was fixed at an earlier removal, but not at the last one because its computed `position` is `absolute` or `fixed` by then (or because it is animated), gets the inline styles from before the earlier removal when it is selected again. Styles that were set in between are lost.

Minimal reproduction (test `13-transitions/animate-unfix-stale`):

```svelte
<script>
	let items = $state([1, 2]);
	const move = () => ({ duration: 0 });
	const out = () => ({ duration: 100 });
</script>

<button onclick={() => (items = [2])}>remove</button>
<button onclick={() => (items = [1, 2])}>restore</button>

{#each items as item (item)}
	<p id="i{item}" animate:move out:out>{item}</p>
{/each}
```

Click "remove" and "restore", set the inline styles `position: absolute; width: 50px` of the first item, and click "remove" and "restore" again. The inline styles must be unchanged; in 5.59.2 both are empty.

- Expected failures: `13-transitions/animate-unfix-stale`.
- Evidence: `animation` (`dom/elements/transitions.js`) keeps `original_styles` after `unfix()`, and `fix()` returns without changing it when it does not fix the item, so the next `unfix()` writes the old values. Found by the Lean model of package 13-transitions-10.
- Upstream: fixed by sveltejs/svelte#18267, commit dc0dd306f, in svelte 5.60.0, whose `capture_size` resets `original_styles` (read in the source, not run); the pull request is about [[ref:sec-annex-f-animate-fix-several]] and does not mention this effect.

### Nested changes are applied to a branch that starts its outro in the same flush {#sec-annex-f-outro-deferred-commit}

Violates [[ref:transition.outro.nested-change]], [[ref:if.update.resume-outro]]. When an effect changes a block nested in a branch and a later effect of the same flush removes the branch, which has an outro, the change of the nested block is still applied. An intro is played again in the branch that is being removed, and its parameters read a value that the condition of the branch excludes.

Minimal reproduction (test `13-transitions/outro-parent-nested-change-same-flush`):

```svelte
<script>
	import { fade } from 'svelte/transition';

	let item = $state({ duration: 100 });
	let hide = $state(false);
	let changed = $state(false);

	$effect(() => {
		if (hide) {
			item = { duration: 100 };
			changed = true;
		}
	});

	$effect(() => {
		if (hide) item = null;
	});
</script>

<button onclick={() => (hide = true)}>hide</button>
<button onclick={() => (item = { duration: 100 })}>show</button>

<output>
	{#if item}
		<div out:fade>
			{#key item.duration}
				<p in:fade={{ duration: item.duration }}>{#if changed}new{:else}old{/if}</p>
			{/key}
		</div>
	{/if}
</output>
```

A click on the first button throws `TypeError: Cannot read properties of null (reading 'duration')`.

- Expected failures: `13-transitions/outro-parent-nested-change-same-flush`.
- Evidence: A block that an effect's write runs again queues the insertion of its branch (`dom/blocks/branches.js`), and the queued insertion does not check whether an enclosing branch has been deselected since. The requirement was added with this entry.
- Upstream: fixed by sveltejs/svelte#19588 (issue sveltejs/svelte#19587), commit 75b480ae4, after svelte 5.61.1.

### Action updates run before the DOM changes of blocks {#sec-annex-f-action-update-order}

Violates [[ref:use.update.after-blocks]], [[ref:lib.attachments.from-action.update-after-blocks]]. When a user effect reorders the collection of an each block, the `update` function of an action whose argument is the collection is called with the new collection while the element still contains the old rows, and is not called again afterwards. `fromAction` behaves in the same way.

Minimal reproduction (test `14-element-directives/use-update-after-block-update`):

```svelte
<script>
	let items = $state(['c', 'a', 'b']);

	$effect(() => {
		if (items[0] !== 'a') items = ['a', 'b', 'c'];
	});

	function rows(node) {
		return {
			update(next) {
				console.log(next.join('') + ' ' + node.textContent);
			}
		};
	}
</script>

<ul use:rows={items}>{#each items as item (item)}<li>{item}</li>{/each}</ul>
```

- Expected failures: `14-element-directives/use-update-after-block-update`, `21-stdlib-motion/attachments-from-action-update-after-block-update`.
- Evidence: The fix attributes the order to sveltejs/svelte#19030 (5.58.1); with `experimental.async` the updates already ran after the DOM changes. [[ref:sec-processbatch]] had transcribed the order of the reference and was corrected.
- Upstream: fixed by sveltejs/svelte#19612 (issue sveltejs/svelte#19610), commit d2b6ca29c, in svelte 5.61.1.

### Overriding a non-configurable spread prop throws on the server {#sec-annex-f-spread-non-configurable}

Violates [[ref:component.props.order]], [[ref:component.props.spread]]. Server rendering copies the property descriptors of a spread object to the props object. If a property is not configurable (a frozen object; according to the fix also a module namespace object), a later attribute or spread attribute with the same name throws a TypeError instead of overriding it.

Minimal reproduction (test `15-components/spread-non-configurable-overridden`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';

	const frozen = Object.freeze({ value: 'original' });
</script>

<Child {...frozen} value="attribute" />
<Child {...frozen} {...{ value: 'spread' }} />
```

`Child.svelte`:

```svelte
<script>
	let { value } = $props();
</script>

<p>{value}</p>
```

- Expected failures: `15-components/spread-non-configurable-overridden [server]`, `15-components/spread-non-configurable-overridden [hydrate]`.
- Evidence: `spread_props` (`internal/server/index.js`) defines each descriptor on the merged object unchanged. The client is correct.
- Upstream: fixed by sveltejs/svelte#18820 (issue sveltejs/svelte#17220), commit 2e8b37c4c, after svelte 5.61.1.

### `derived_inert` is emitted after a boundary handled an error {#sec-annex-f-boundary-derived-inert}

Violates [[ref:reactivity.derived.inert]]. When a derived in the content of a boundary throws while the runtime checks whether an effect must run, the boundary destroys the content, but the check goes on with the other deriveds, whose owner is destroyed, so the runtime emits `derived_inert`, in development and in production mode, although no code reads them. The rendered content is correct.

Minimal reproduction (test `16-special-elements/boundary-derived-error-stops-dirty-check`):

```svelte
<script>
	let n = $state(0);
</script>

<svelte:boundary>
	{let a = $derived.by(() => {
		if (n > 0) throw new Error('boom');
		return n;
	})}
	{let b = $derived(a + 1)}
	{let c = $derived(n * 2)}

	<p>{b + c}</p>

	{#snippet failed(e)}<p>{e.message}</p>{/snippet}
</svelte:boundary>
<button onclick={() => n++}>inc</button>
```

- Expected failures: `16-special-elements/boundary-derived-error-stops-dirty-check`.
- Evidence: `is_dirty` (`runtime.js`) continues its loop over the dependencies after one of them has destroyed the effect.
- Upstream: fixed by sveltejs/svelte#19518 (issue sveltejs/svelte#19517), commit 69c15a7e7, in svelte 5.61.1.

### Hydration of a dynamic `textarea` with `defaultValue` fails {#sec-annex-f-element-textarea-hydrate}

Violates [[ref:svelte-element.hydrate]]. Hydrating a `svelte:element` whose tag is `textarea` and that has a `defaultValue` attribute throws an internal `NotFoundError`. By default `hydrate` then discards the server-rendered DOM and mounts the component again, so the element is not claimed.

Minimal reproduction (test `16-special-elements/element-textarea-default-value-hydrate`):

```svelte
<script>
	const existing = typeof document === 'undefined' ? null : document.querySelector('textarea');
</script>

<svelte:element this="textarea" defaultValue="hello" {@attach (node) => console.log(node === existing)} />
```

- Expected failures: `16-special-elements/element-textarea-default-value-hydrate`.
- Evidence: Hydration puts a temporary comment into the element, setting `defaultValue` replaces it, and `removeChild` then throws. The code used `remove()`, which allows this, until sveltejs/svelte#18042 (5.59.0).
- Upstream: fixed by sveltejs/svelte#19792, commit 5732c5a28, after svelte 5.61.1.

### `svelte:head` before a declaration tag reads an internal object {#sec-annex-f-head-declaration-tag}

Violates [[ref:decl.before-use]], [[ref:decl.derived]]. When a `svelte:head` precedes a declaration tag of the same fragment and reads a `$derived` that the tag declares, the client reads the signal object itself: the title is `[object Object] doubled` and never changes. Server rendering is correct.

Minimal reproduction (test `16-special-elements/head-reads-later-declaration-tag`):

```svelte
<script>
	let count = $state(1);
</script>

<svelte:head><title>{doubled} doubled</title></svelte:head>

<button onclick={() => (count += 1)}>{doubled}</button>

{let doubled = $derived(count * 2)}
```

- Expected failures: `16-special-elements/head-reads-later-declaration-tag [client]`, `16-special-elements/head-reads-later-declaration-tag [hydrate]`.
- Evidence: The client transform (`3-transform/client/visitors/Fragment.js`) visits the hoisted nodes in source order, so the head is compiled before the declaration tag has registered how its bindings are read.
- Upstream: fixed by sveltejs/svelte#19420, commit 4e62732af, in svelte 5.60.1.

### Animations break after an exception in the content of a `svelte:element` {#sec-annex-f-animate-after-element-throw}

Violates [[ref:animate.run]]. After the creation of the content of a `svelte:element` has thrown, mounting an element with an `animate:` directive throws a TypeError (`Cannot read properties of null (reading 'a')`), in every component of the process, also when an error boundary handled the exception.

Minimal reproduction (test `13-transitions/animate-after-dynamic-element-throws`; click the buttons in order):

```svelte
<script>
	let broken = $state(false);
	let items = $state([]);
	let o = null;
	const move = () => ({ duration: 100 });
</script>

<button onclick={() => (broken = true)}>break</button>
<button onclick={() => (items = [1, 2])}>show</button>

<svelte:boundary>
	{#if broken}<svelte:element this={'p'}>{o.x}</svelte:element>{/if}
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>

{#each items as item (item)}
	<i animate:move>{item}</i>
{/each}
```

- Expected failures: `13-transitions/animate-after-dynamic-element-throws [client]`, `13-transitions/animate-after-dynamic-element-throws [hydrate]`.
- Evidence: `element` (`internal/client/dom/blocks/svelte-element.js`) sets the module variable `animation_effect_override` (`dom/elements/transitions.js`) before it creates the content and resets it afterwards, but not in a `finally` block. `animation` then takes the effect of the failed element, which is destroyed, for the effect of every item, until the content of another `svelte:element` has been created.
- Upstream: no issue searched for; the code is the same on main at commit b7d22d3f1.

### A nullish `svelte:element` inside an element throws on the server in development mode {#sec-annex-f-element-null-server-dev}

Violates [[ref:svelte-element.falsy]]. In development mode, server rendering throws a TypeError (`Cannot read properties of null (reading 'includes')`) when the tag of a `svelte:element` inside another element is null, instead of rendering nothing.

Minimal reproduction (test `16-special-elements/element-falsy-in-element-server-dev`):

```svelte
<script>
	let tag = null;
</script>

<div><svelte:element this={tag}>child</svelte:element></div>
<svg><svelte:element this={tag} /></svg>
```

- Expected failures: `16-special-elements/element-falsy-in-element-server-dev`.
- Evidence: The check of the element nesting (`push_element` in `internal/server/dev.js`) is performed for an element that is not rendered.
- Upstream: fixed by sveltejs/svelte#19296, commit 25f024e09, after svelte 5.61.1.

### Negative and upper-case An+B expressions are rejected {#sec-annex-f-css-nth-sign}

Violates [[ref:css.syntax.nth]], [[ref:css.syntax.accept]]. The An+B expressions `-1`, `-2n`, `-2n-1`, `2N` and `2N+1`, with or without an `of` clause, are rejected with `css_expected_identifier`, although CSS Syntax defines them as valid. Forms that are also identifiers (`-n`, `-N+3`) are accepted.

Minimal reproduction (test `17-styling/syntax-nth-negative-and-uppercase`):

```svelte
<ul>
	<li>a</li>
	<li class="x">b</li>
</ul>

<style>
	li:nth-child(-1) { color: red; }
	li:nth-child(-2n) { color: red; }
	li:nth-child(-2n-1) { color: red; }
	li:nth-child(-2n - 1) { color: red; }
	li:nth-child(2N) { color: red; }
	li:nth-child(2N+1) { color: red; }
	li:nth-child(-N+3) { color: red; }
	li:nth-child(-2n-1 of .x) { color: red; }
</style>
```

- Expected failures: `17-styling/syntax-nth-negative-and-uppercase`, and the generated tests `90-formal-syntax-full/css-nth-signed`, `90-formal-syntax-full/css-nth-signed-of`, `90-formal-syntax-full/css-nth-upper-case`.
- Evidence: The regular expression `REGEX_NTH_OF` (`1-parse/read/style.js`) accepts a negative coefficient only with a `+` offset, no negative integer, and only a lower-case `n`. The grammar of this document reproduced it and was corrected.
- Upstream: fixed by sveltejs/svelte#18772, commit 70147a3d1, in svelte 5.60.1.

### `url` is matched case-sensitively in style sheets {#sec-annex-f-css-url-case}

Violates [[ref:css.syntax.strings-and-urls]]. In `URL(...)`, or any spelling of `url` that is not in lower case, `;`, `{` and `}` end the value, so a data URL is cut off and the component is usually rejected (`css_empty_declaration`, `css_expected_identifier`).

Minimal reproduction (test `17-styling/syntax-url-case-insensitive`):

```svelte
<div>x</div>

<style>
	div {
		background-image: URL(data:image/svg+xml;charset=utf-8,<svg>{}</svg>);
	}
</style>
```

- Expected failures: `17-styling/syntax-url-case-insensitive`, and the generated tests `90-formal-syntax-full/css-url-upper-case`, `90-formal-syntax-full/css-url-escaped-upper-case`.
- Evidence: CSS function names are ASCII case-insensitive. The grammar of this document had copied the case-sensitive match and was corrected.
- Upstream: fixed by sveltejs/svelte#19195, commit 3f185122c, in svelte 5.60.1.

### Keyframes references next to `!important` or a comment are not scoped {#sec-annex-f-keyframes-important}

Violates [[ref:css.keyframes.reference]]. A reference to a local keyframes name that is directly followed by `!important` or by a comment, or that follows a comment which contains a semicolon, keeps the written name, while the keyframes at-rule is renamed, so no animation runs.

Minimal reproduction (test `17-styling/keyframes-reference-important`):

```svelte
<p class="a">a</p>
<p class="b">b</p>
<p class="c">c</p>

<style>
	@keyframes fade { from { opacity: 0; } }
	.a { animation-name: fade!important; }
	.b { animation-name: other, fade!important; }
	.c { animation-name: fade; }
</style>
```

- Expected failures: `17-styling/keyframes-reference-important [client]`, `17-styling/keyframes-reference-important [hydrate]`, `17-styling/keyframes-reference-comment [client]`, `17-styling/keyframes-reference-comment [hydrate]`, and the generated tests `90-formal-style-full/keyframes-002 [client]`, `90-formal-style-full/keyframes-002 [hydrate]`, `90-formal-style-full/keyframes-003 [client]`, `90-formal-style-full/keyframes-003 [hydrate]`, `90-formal-style-full/keyframes-004 [client]`, `90-formal-style-full/keyframes-004 [hydrate]`, `90-formal-style-full/keyframes-005 [client]`, `90-formal-style-full/keyframes-005 [hydrate]`, `90-formal-style-full/keyframes-006 [client]`, `90-formal-style-full/keyframes-006 [hydrate]`.
- Evidence: Step 4 of [[ref:sec-css-keyframes-effective]] described the same tokenizer and was corrected. The fix treats an unescaped `!` and comments as boundaries of names.
- Upstream: fixed by sveltejs/svelte#19582, commit 09b3f1142, in svelte 5.61.0.

### A keyframes name inside a string is rewritten {#sec-annex-f-keyframes-string}

Violates [[ref:css.keyframes.unknown]]. In an `animation` or `animation-name` declaration, a word inside a string that is equal to a local keyframes name gets the prefix of the scoped names.

Minimal reproduction (test `17-styling/keyframes-reference-string`):

```svelte
<p>p</p>

<style>
	@keyframes fade { from { opacity: 0; } }
	p { animation-name: "a fade b"; }
</style>
```

The value becomes `"a svelte-hash-fade b"`.

- Expected failures: `17-styling/keyframes-reference-string [client]`, `17-styling/keyframes-reference-string [hydrate]`.
- Evidence: The `Declaration` visitor (`phases/3-transform/css/index.js`) splits the value at white space without recognizing strings. Found by the Lean model of package 17-styling-09.
- Upstream: fixed by sveltejs/svelte#19582, commit 09b3f1142, in svelte 5.61.0. (The compiler output was checked on main at commit b7d22d3f1; the test itself was not run there.)

### Custom elements in SVG templates do not receive values through their setters {#sec-annex-f-ce-foreign-object}

Violates [[ref:ce.data.setter]]. A template whose root is an SVG element is cloned with `cloneNode` in an inert document, so a defined custom element inside `foreignObject` is not upgraded when its attributes are applied. Its property setter is not called, and the value does not reach it. In HTML content the template is cloned with `importNode`, which upgrades the element first.

Minimal reproduction (test `19-custom-elements/template-setter-in-foreign-object`):

`main.svelte`:

```svelte
<script module>
	import { define } from './define.js';
	define();
</script>

<script>
	let { value = { a: 1 } } = $props();
</script>

<svg><foreignObject><setter-in-foreign data={value}></setter-in-foreign></foreignObject></svg>
```

`define.js`:

```js
export function define() {
	if (typeof customElements === 'undefined' || customElements.get('setter-in-foreign')) return;
	customElements.define(
		'setter-in-foreign',
		class extends HTMLElement {
			set data(v) {
				this.received = v;
			}
		}
	);
}
```

- Expected failures: `19-custom-elements/template-setter-in-foreign-object`.
- Evidence: The compiler requests `importNode` for templates with custom elements, because otherwise there are "problems when setting properties on the custom element" (`3-transform/client/visitors/RegularElement.js`); `from_namespace` (`dom/template.js`) ignores that request. Reproduced in jsdom, not in a browser.
- Upstream: fixed by sveltejs/svelte#19561, commit 801d8cfe7, in svelte 5.60.2.

### `getOrInsertComputed` accepts a callback that is not callable {#sec-annex-f-map-computed-callback}

Violates [[ref:lib.reactivity.map.getorinsertcomputed-callable]]. `SvelteMap.prototype.getOrInsertComputed` returns the value of a present key without checking the callback, where according to the fix `Map.prototype.getOrInsertComputed` throws a `TypeError`.

Minimal reproduction (test `20-stdlib-reactivity/map-getorinsertcomputed-invalid-callback`):

`new SvelteMap([['present', 1]]).getOrInsertComputed('present', null)` returns 1.

- Expected failures: `20-stdlib-reactivity/map-getorinsertcomputed-invalid-callback`.
- Evidence: The method was added by sveltejs/svelte#18728. The algorithm of this document had no check either.
- Upstream: fixed by sveltejs/svelte#18920, commit e46030419, after svelte 5.61.1.

### `preserveMomentum` is ignored while a `Spring` is moving {#sec-annex-f-spring-momentum}

Violates [[ref:lib.motion.spring.momentum]]. When `set` is called with `preserveMomentum` on a spring that is already moving, the spring turns to the new target in the next frame, as if the option had not been given, because the recovery rate of the inverse mass is computed only when an animation starts.

Minimal reproduction (test `21-stdlib-motion/spring-momentum-while-moving`):

```js
const s = new Spring(0);
s.set(100);
// three frames later
s.set(-100, { preserveMomentum: 1000 });
// the next frame moves towards -100
```

- Expected failures: `21-stdlib-motion/spring-momentum-while-moving`, and the generated tests `90-formal-stdlib-full/spring-000 [client]`, `90-formal-stdlib-full/spring-005 [client]`, `90-formal-stdlib-full/spring-008 [client]`.
- Evidence: The documentation of `set` says that with this option the spring "will continue on its current trajectory for the specified number of milliseconds. This is useful for things like 'fling' gestures", which start while the spring moves. This document had transcribed the behavior and was corrected.
- Upstream: fixed by sveltejs/svelte#18955, commit 262711fa9, in svelte 5.60.1.

### A `Tween` with a nullish current value throws in the first frame {#sec-annex-f-tween-nullish}

Violates [[ref:lib.motion.tween.nullish-current]]. When `current` is `undefined` or `null`, a `set` with a duration starts a movement whose first frame throws in the default interpolator, where the caller cannot catch it, and `current` does not change.

Minimal reproduction (test `21-stdlib-motion/tween-undefined-initial`):

```js
const tween = new Tween(undefined);
tween.set(10);
```

- Expected failures: `21-stdlib-motion/tween-undefined-initial`, and the generated tests `90-formal-stdlib-full/tween-nullish-000 [client]`, `90-formal-stdlib-full/tween-nullish-001 [client]`, `90-formal-stdlib-full/tween-nullish-003 [client]`, `90-formal-stdlib-full/tween-nullish-005 [client]`, `90-formal-stdlib-full/tween-nullish-007 [client]`, `90-formal-stdlib-full/tween-nullish-008 [client]`, `90-formal-stdlib-full/tween-nullish-009 [client]`, `90-formal-stdlib-full/tween-nullish-010 [client]`.
- Evidence: The legacy `tweened` store sets the value at once in this case. This document had described the exception as the behavior of `Tween`.
- Upstream: fixed by sveltejs/svelte#19801, commit 6d0a7281a, after svelte 5.61.1.

### Tweening to an array or object with new entries throws {#sec-annex-f-tween-new-entries}

Violates [[ref:lib.motion.interpolate.new-entries]], [[ref:lib.motion.interpolate.array]], [[ref:lib.motion.interpolate.object]]. When the target of a `Tween` or `tweened` store has an array element or an object property that the current value does not have, the default interpolator compares `undefined` with the target entry and throws an `Error` in the first animation frame. `current` does not change.

Minimal reproduction (test `21-stdlib-motion/interpolate-new-entries`):

```js
const tween = new Tween([40, 80], { duration: 100 });
tween.set([60, 80, 10]);
```

- Expected failures: `21-stdlib-motion/interpolate-new-entries`, and the generated tests `90-formal-stdlib-full/interp-new-000 [client]`, `90-formal-stdlib-full/interp-new-001 [client]`, `90-formal-stdlib-full/interp-new-002 [client]`, `90-formal-stdlib-full/interp-new-003 [client]`, `90-formal-stdlib-full/interp-new-004 [client]`, `90-formal-stdlib-full/interp-new-005 [client]`, `90-formal-stdlib-full/interp-new-006 [client]`, `90-formal-stdlib-full/interp-new-007 [client]`, `90-formal-stdlib-full/interp-new-008 [client]`, `90-formal-stdlib-full/interp-new-009 [client]`, `90-formal-stdlib-full/interp-new-010 [client]`, `90-formal-stdlib-full/interp-new-011 [client]`.
- Evidence: [[ref:sec-getinterpolator]] had the same defect. The fix uses the target value for such entries from the first frame.
- Upstream: fixed by sveltejs/svelte#19782 (issue sveltejs/svelte#19778), commit 9fb5f5cdd, after svelte 5.61.1.

### `let:` on `svelte:element` crashes the compiler {#sec-annex-f-let-svelte-element}

Violates [[ref:legacy.let.named-slot]]. A `svelte:element` with a `let:` directive does not compile for the client: the compiler throws an internal error (`Not implemented: LetDirective`) without an error code.

Minimal reproduction (test `91-legacy/let-svelte-element-named-slot`; `Nested.svelte` renders `<slot name="foo" {count} />`):

`main.svelte`:

```svelte
<script>
	import Nested from './Nested.svelte';
</script>

<Nested>
	<svelte:element this={'p'} on:click={() => console.log(count)} slot="foo" let:count>{count}</svelte:element>
</Nested>
```

`Nested.svelte`:

```svelte
<script>
	let count = 0;
</script>

<button on:click={() => (count += 1)}>+1</button>
<slot name="foo" {count} />
```

- Expected failures: `91-legacy/let-svelte-element-named-slot`.
- Evidence: According to the fix, sveltejs/svelte#16985 changed what the visitor of `let:` directives returns and updated its other callers, but not `SvelteElement.js`.
- Upstream: fixed by sveltejs/svelte#19715, commit a3e905737, after svelte 5.61.1.

### `aria-hidden="false"` suppresses the redundant alt warning {#sec-annex-f-img-alt-aria-hidden-false}

Violates [[ref:a11y.img-redundant-alt]]. The warning `a11y_img_redundant_alt` is not emitted for an image with `aria-hidden="false"`, although the image is exposed to assistive technology.

Minimal reproduction (test `92-diagnostics/img-redundant-alt-aria-hidden-false`):

```svelte
<img src="a" alt="photo of a bar" aria-hidden="false" />
```

- Expected failures: `92-diagnostics/img-redundant-alt-aria-hidden-false`, and the generated test `90-formal-static-a11y/img-alt-001`.
- Evidence: The check tests the static value of the attribute for truthiness. The requirement had described this and was corrected.
- Upstream: fixed by sveltejs/svelte#19161 (issue sveltejs/svelte#19160), commit e75f1f431, in svelte 5.60.1.

### A cancelled native reset still resets the bindings {#sec-annex-f-native-reset-cancel}

Violates [[ref:bind.form-reset.canceled]]. When the user activates a reset button and an `onreset` handler of the form cancels the event, the bindings of the form's controls are reset nevertheless. The runtime listens on the document in the capture phase and reads `defaultPrevented` in a microtask; in an event dispatched by the browser, microtasks run between listeners, so this happens before the handler of the form is called. `form.reset()` called by a script is not affected.

Reproduction (no test, because the test environment runs no microtasks between the listeners of an event):

```svelte
<script>
	let text = $state('');
</script>

<form onreset={(e) => e.preventDefault()}>
	<input bind:value={text} />
	<button type="reset">reset</button>
</form>
```

In a browser, type a text and click the button: the text is cleared.

- Expected failures: none.
- Evidence: Reproduced in Chromium with 5.59.2 during the investigation; the fix was not run in a browser. The requirement described the microtask and was corrected.
- Upstream: fixed by sveltejs/svelte#19056 (issue sveltejs/svelte#19055), commit 8c8965729, after svelte 5.61.1.

### An effect that writes and calls `flushSync()` runs twice in async mode {#sec-annex-f-flushsync-async-rerun}

Violates [[ref:reactivity.inv.no-spurious-reruns]]. With `experimental.async`, a user effect that writes a state it does not read and then calls `flushSync()` runs a second time in the same flush, although nothing it read changed. Without the option it runs once.

Minimal reproduction (test `08-async/flushsync-in-effect-no-rerun`):

```svelte
<script>
	import { flushSync } from 'svelte';
	let count = $state(0);
	let other = $state(0);

	// reads only `count`
	$effect(() => {
		console.log(`run ${count}`);
		if (count > 0) {
			other = count;
			flushSync();
		}
	});
</script>

<button onclick={() => count++}>go</button>
<p>{other}</p>
```

After the click the effect logs `run 1` twice.

- Expected failures: `08-async/flushsync-in-effect-no-rerun`.
- Evidence: The effect runs once without the `flushSync()` call, without the write, and without `experimental.async`. The cause in the runtime was not traced. The change that corrects the symptom makes `flushSync()` in an effect do nothing in async mode, which differs from [[ref:batch.flushsync.nested]].
- Upstream: fixed by sveltejs/svelte#19649, commit 2767e7b00, in svelte 5.61.1.

### A derived that throws when an effect first reads it never updates {#sec-annex-f-derived-error-connect}

Violates [[ref:derived.error]], [[ref:reactivity.inv.no-lost-updates]]. If the first evaluation of a derived happens outside any reaction (for example in an event handler) and throws, an effect that reads the derived afterwards does not subscribe it to its dependencies. While that effect exists, a change of a dependency neither evaluates the derived again nor runs the effect, and every read throws the old exception.

Minimal reproduction (test `05-derived-effects/derived-error-first-read-outside-reaction`):

```js
import { flushSync } from 'svelte';

let x = $state(1);
const d = $derived.by(() => {
	if (x > 0) throw `error ${x}`;
	return x;
});

function read() {
	try {
		return d;
	} catch (e) {
		return e;
	}
}

export function run() {
	const log = [];
	log.push(read());
	const cleanup = $effect.root(() => {
		$effect(() => {
			log.push(['effect', read()]);
		});
	});
	flushSync();
	x = 0;
	log.push(read());
	flushSync();
	cleanup();
	return log;
}
```

The same happens when an earlier evaluation outside a reaction returned a value, a dependency has changed since, and the evaluation that the first read of an effect causes throws (test `05-derived-effects/derived-error-connected-while-dirty`).

- Expected failures: `05-derived-effects/derived-error-first-read-outside-reaction`, `05-derived-effects/derived-error-connected-while-dirty [client]`, `05-derived-effects/derived-error-connected-while-dirty [hydrate]`, `90-formal-pkg-05-derived-effects-02/defect-error-connected`.
- Evidence: Without the first read the derived updates. `get` (`runtime.js`) marks the derived as connected but reconnects its dependencies only if it has the flag `REACTION_RAN`, which `update_reaction` sets only when the function returns. In the second case the flag is set, but the exception of the evaluation leaves `get` before the call of `reconnect`; with that call in a `finally` clause its test passes. The algorithm [[ref:sec-get]] of this document had the second mistake too, and was corrected.
- Upstream: fixed by sveltejs/svelte#19732, commit f916714a4, after svelte 5.61.1.

### A `svelte-ignore` comment in a component applies to all following siblings {#sec-annex-f-ignore-component-children}

Violates [[ref:markup.ignore.not-siblings]]. A `svelte-ignore` comment that is a direct child of a component, `svelte:component` or `svelte:self` element suppresses its codes for every following child of the default slot content, not only for the first node after it. In a regular element or at the top level it applies to one node.

Minimal reproduction (test `02-markup/ignore-not-siblings-component`):

`main.svelte`:

```svelte
<script>
	import Child from './Child.svelte';
</script>

<Child>
	<!-- svelte-ignore a11y_missing_attribute -->
	<img src="a.png" />
	<p>b</p>
	<img src="b.png" />
</Child>
```

- Expected failures: `02-markup/ignore-not-siblings-component`.
- Evidence: `visit_component` (`2-analyze/visitors/shared/component.js`) puts the comments seen so far before each child when it divides the children by slot, and clears the list only after a child of a named slot, so every later child has the comment directly before it.
- Upstream: fixed by sveltejs/svelte#19713 (commit 4782e1130), after svelte 5.61.1. The component of the test was compiled with main at commit b7d22d3f1 and gives the expected warning.

### A comment with a line break in the `style` attribute hides the declaration after it {#sec-annex-f-style-comment-line-feed}

Violates [[ref:style.precedence]], [[ref:style.server]]. On an element with `style:` directives, a comment of the `style` attribute that contains a line break is not removed. The declaration after it then does not count as one of its property, so it stays although a directive replaces or removes that property.

Minimal reproduction (test `14-element-directives/style-precedence-comment-line-feed`):

```svelte
<div style={'/* a\n b */ color: red; width: 1px'} style:color={null}></div>
```

The element has `color: red`; expected is no `color`, as with a comment without a line break.

- Expected failures: `14-element-directives/style-precedence-comment-line-feed`.
- Evidence: `to_style` (`internal/shared/attributes.js`) removes comments with a regular expression in which `.` does not match a line break, and takes the text from the end of the previous declaration as the name of the property. sveltejs/svelte#19791 says that comments are not to be part of the property names, "For example, `/* note */ color` would no longer match `style:color`". Found by the Lean model of package 14-element-directives-10.
- Upstream: fixed by sveltejs/svelte#19791, commit 3edb6cec5, after svelte 5.61.1, which searches for the end of the comment instead (read in the source, not run). The related defect [[ref:sec-annex-f-style-comment]] is only partly fixed by it.

## Unclear items {#sec-annex-f-unclear}

The following behavior is unclear. This document leaves it implementation-defined, and no test asserts it, except where an item says otherwise:

- **Custom property wrapper of custom renderer content in SVG positions** ([[ref:renderer.attr.custom-properties-wrapper]]): in a custom renderer component, a component with custom properties is wrapped in an element created with `createElement('g')`, without `display: contents`, when the compiler infers the SVG namespace from the names of the surrounding elements (inside an element named `svg`, or next to elements with SVG names such as `path`), and in `svelte-css-wrapper` otherwise (`3-transform/client/visitors/shared/component.js`, which does not check for a custom renderer). For a defect: the documentation says that the elements of a custom renderer component "have no special meaning to Svelte", and the author of sveltejs/svelte#18042 wrote that "every special case for the DOM should be skipped in custom renderers" (about runtime special cases). For intent: the same pull request kept the namespace inference for white space, and its custom renderer branch of `css_props` handles a wrapper without a base style, which only the `g` wrapper is. The code is unchanged on main. The test `22-custom-renderers/component-custom-properties-svg-names` checks only that one wrapper carries the custom properties.
- **`svelte:element` whose tag is nullish on the client only** ([[ref:svelte-element.hydrate]]): rendered on the server with a tag and hydrated with a nullish tag, the reference keeps the server-rendered element, which a client-side mount does not create (`svelte-element.js`, `element`, claims the element before it evaluates the tag and never removes it). For a defect: blocks that select a different branch than the server remove the server content ([[ref:if.hydrate.mismatch]]), and the element stays when the tag later becomes truthy, next to the new one (reproduced on 5.59.2). For intent: a Svelte maintainer described keeping the server's element for a different tag as expected (sveltejs/svelte#14272), which the specification leaves implementation-defined. Found by the Lean model of server rendering ([[ref:sec-annex-d-ssr-findings]]). Is a nullish client tag to remove the server-rendered element?
- **`toStore` started after its effect was destroyed** ([[ref:sec-store-tostore]], [[ref:lib.store.tostore.update]]): a store returned by `toStore` inside an effect P and started (subscribed to) for the first time, or again, after P was destroyed creates its effect root as a child of P, which no traversal reaches, so later changes are not delivered (reproduced on 5.59.2, `index-client.js` sets `active_effect` to the captured effect around `effect_root`). For a defect: [[ref:lib.store.tostore.outlives-parent]] keeps a store that was started while P existed. For intent: the captured effect is set on purpose so that the root is traversed with P, and no source speaks of a start after P is gone. Found by the Lean model of [[ref:sec-annex-d-stdlib-ext]] (`tostore_late_start`). Is a store started after P was destroyed to deliver changes?
- **Boolean attribute names on elements whose property does not reflect them** ([[ref:attr.runtime.boolean]]): for `<div disabled={v}>`, the reference client sets the property `disabled`, which creates no attribute on a `div`, while server rendering outputs `disabled=""` for a truthy value and hydration keeps it, so the DOM after hydration differs from the DOM after `mount`. For a defect: Svelte 4 used the property only for the elements to which the attribute applies (`applies_to` in its `attribute_lookup`) and set the attribute otherwise. For intent: Svelte 5 dropped that table from the start (commit fe8a9ce31), and the reference's own tests do not use such attributes. Is the client to set the attribute, or the server to omit it?
- **A value of `transformError` that `JSON.stringify` does not serialize** ([[ref:svelte-boundary.server.failed]], [[ref:sec-svelte-boundary-hydration]]): `render(C, { transformError: () => undefined })` (or a function as the value), where C has a boundary with a `failed` snippet whose content throws, throws `TypeError: Cannot read properties of undefined (reading 'replace')` instead of rendering the `failed` snippet (`#serialize_failed_boundary` in `internal/server/renderer.js` calls `replace` on the result of `JSON.stringify`). For a defect: the crash was introduced by the escaping of the serialization in commit 0298e9793 (a security fix); before it, the comment contained the text `undefined`. For intent: the documentation says that `transformError` "must return a JSON-stringifiable object" (sveltejs/svelte#17672 introduced it with that condition).
- **A const tag referenced from a component nested inside a snippet prop, with `experimental.async`** ([[ref:snippet.props.const-reference-async]]): `<Child>{@const x = f()}{#snippet prop()}<Child>{#snippet t()}{x}{/snippet}</Child>{/snippet}</Child>` is accepted, and server rendering throws a `ReferenceError` (`x is not defined`), as without the option; the reference to the same binding directly in `prop` is rejected. The check in `2-analyze/visitors/Identifier.js` stops at the first component on the path. Its comment limits it to a snippet block "at the same level", but the binding is as unavailable in the nested snippet as in `prop`. Reproduced with 5.59.2.
- **`non_reactive_update` for a reassigned snippet** ([[ref:state.warn.non-reactive-update]]): `{#snippet s()}x{/snippet}<button onclick={() => (s = null)}>b</button>` in runes mode gets `non_reactive_update` at the name of the snippet, whose only mention in the template is its own declaration (the loop over the bindings of the instance scope in `2-analyze/index.js` counts the snippet block as a reference; reproduced on 5.59.2). For a defect: the requirement names plain variables of the scripts, and the snippet is not rendered, so no update is lost. For intent: a reassigned snippet that is rendered does not update the template, which is what the warning reports. Found by the unified check of [[ref:sec-annex-d-static-unified]]; `03-scoping/assign-allowed-global-and-snippet` lists no warnings.
- **A rejection inside a boundary with pending work** ([[ref:sec-annex-d-async-row08-findings]]): when an async expression in a boundary that shows its `pending` snippet is rejected, the reference handles the exception at once if the rest of the pending work is in a nested boundary without a `pending` snippet, and when the content is revealed otherwise (reproduced on 5.59.2 on generated programs). [[ref:async.error.boundary]] requires that it is handled at the latest when the other work has settled, which the test `08-async/error-pending-boundary-other-work-pending` checks without asserting the unclear part. Is the rejection to be handled when it arrives or at the reveal?
- **Deleting an inherited key of a state proxy** ([[ref:state.proxy.delete-inherited-key]]): `delete p.k`, where `k` is only on the prototype of the target, makes `p.k` undefined (`deleteProperty` in `client/proxy.js` tests `prop in target`), unlike on an ordinary object and during server rendering. sveltejs/svelte#18942 reports the related assignment ([[ref:sec-annex-f-inherited-key]]). Unlike the other items, this behavior is specified, as that of the reference, and tested (`04-state/proxy-delete-inherited-key`). Is the inherited value to stay visible?
- **Exceptions of animation functions** ([[ref:sec-animateeachupdate]]): sveltejs/svelte#19779 (open), which reports [[ref:sec-annex-f-outro-error]], also covers the function of an `animate:` directive. Not reproduced here. Is its exception to be handled by the enclosing error boundary?
- **The document after an uncaught exception of an effect** (sveltejs/svelte#19818, open; sveltejs/svelte#19823 proposes a change; not reproduced here): which part of the content of the failed update stays in the document?
- **Setters called by spread attributes** (sveltejs/svelte#19010, open; sveltejs/svelte#19013 proposes a change; not reproduced here): is state that the setter of a custom element reads a dependency of the effect that applies the spread?
- **A fork that runs a reader of `createSubscriber` again** (sveltejs/svelte#19265, open; sveltejs/svelte#19693 proposes a change; not reproduced here): the report describes an endless loop. What is the start function of the subscriber to do in a fork?
- **Declaration tags that await independent values** (sveltejs/svelte#19909, open; sveltejs/svelte#19911 proposes a change; not reproduced here): are their evaluations to run concurrently or one after the other?
- **A component that is mounted twice** (sveltejs/svelte#18554, open): a reduced version shows the behavior without `experimental.async` too. Is this a defect of the reference or of the reported program?
- **Specificity of several scoped pseudo-classes** ([[ref:css.scope.specificity-is]]): `:is(p) :is(span)` becomes `:is(p.S) :is(span.S)`, so scoping adds (0,2,0). For a defect: the documentation says that after the first occurrence the scoping class is added with `:where(...)` "in order to not increase specificity further". For intent: `ComplexSelector` in `3-transform/css/index.js` restores the state on purpose, so that every member of a selector list is bumped (sveltejs/svelte#10730); no source speaks of several pseudo-classes in one selector. Unlike most items, this behavior is specified, as that of the reference, and tested. Is the increase to be counted once?
- **Unscoped nested rules in a global rule** ([[ref:css.global.nested-rules]]): in a component without `em` elements, `:global(.x) { & em { ... } }` is kept and applies to every `em` inside an element with class `x`, whereas with an `em` in the component it applies only to the component's own ones. Specified, as the behavior of the reference, and tested. Is the rule to be scoped, or removed, in the first case?
- **An animate directive in an each block whose key is its index** ([[ref:animate.missing-key]]): `{#each xs as x, i (i)}<p animate:flip>` is accepted, although the block is not keyed and nothing is ever animated. For a defect: the message of `animation_missing_key` asks for a keyed each block. For intent: the check (`2-analyze/visitors/shared/element.js`) tests for a key expression, which the block has. Specified, as the behavior of the reference, and tested (`13-transitions/animate-index-key`). Is the error to be reported?
- **Default values of an each context pattern that name a declaration of the body** ([[ref:scope.each]]): in `{#each xs as { x = a }}{@const a = 2}{x}{/each}` with an outer `a`, the reference resolves `a` to the const tag; on the client `x` is then the internal object of the const tag, and the server output reads it before its declaration (read in the compiled output of 5.59.2). In the patterns of `{:then}` and `{:catch}` and in snippet parameters the outer binding is meant ([[ref:sec-annex-f-pattern-default-scope]]). For the outer binding: consistency. For the inner one: `scope.js` visits the pattern in the scope that also holds the declarations of the body. Which of the two is meant?
- **`state_referenced_locally` for a read before the declaration** ([[ref:state.warn.referenced-locally]], [[ref:derived.referenced-locally]]): `console.log(d); var d = $derived(1);` gives no warning, the other order does (5.59.2). For a defect: the read has the same closest function. For intent: the message says that the reference "only captures the initial value", which such a read does not. Is the warning to be emitted?
- **State that is assigned only by a `for` head** ([[ref:sec-state-variables]]): `export let x = $state(0); export function f() { for (x of [1]); }` in a Svelte module is accepted. If such a head assigns ([[ref:sec-annex-f-for-heads]]), is the variable reassigned for `state_invalid_export`, `state_referenced_locally` and `non_reactive_update`?
- **Direct call of `then` of a render result outside async mode** ([[ref:sec-render-result]], [[ref:api.render.throw]]): `render(App).then(f, g)`, where the rendering throws, throws at the call and never calls `g`; `f` is called synchronously, an exception of `f` is thrown at the call too, and `render(App).then()` throws a `TypeError` (`RenderResult.then` in `internal/server/renderer.js` renders and calls `f` outside a promise; reproduced on 5.59.2, unchanged on main at commit b7d22d3f1). In async mode all of these are rejections, and `await render(App)` rejects in both modes. For a defect: `then` accepts `onrejected` and ignores it, and promise-like objects report failures through it. For intent: the documentation only awaits the result, and the synchronous branch is explicit. Is the call to reject instead of throwing?
- **An exception of a dependency that the derived would catch** ([[ref:derived.read.current]], [[ref:derived.inert]], step 4.a.i of [[ref:sec-isdirty]]): inside an effect root without a boundary, let `e` throw for `s > 0` and let `d` read `e` in a `try` statement whose `catch` returns a value. After `s = 1`, the first read of `d` throws the exception of `e` without calling the function of `d`, and the second returns the caught value (reproduced on 5.59.2 and on main at commit b7d22d3f1). For a defect: two reads of the same state differ, and if `e` has no owner the first read returns the caught value too (`handle_error` then makes the exception the value of `e`). For intent: an exception that no boundary handles is thrown to the code that caused the evaluation. Specified, as the behavior of the reference, and tested (`05-derived-effects/derived-error-dependency-caught`). Is the check to treat the exception as a change?
- **Modules compiled with `experimental.async` alone** ([[ref:derived.deps.created-in-reaction]]): only the code generated for components imports the module that turns the option on in the runtime (`transform-client.js`), so a `.svelte.js` module compiled with the option behaves as without it until such a component is loaded (reproduced on 5.59.2). For a defect: `compileModule` accepts the option. For intent: applications compile their components with the same options. Is a module to turn the option on?
- **`assignment_value_stale` in attributes of components** ([[ref:state.dev.assignment-value-stale]]): with a state proxy `o`, `<B v={() => (o.x = {})} />` does not warn when `B` uses the value of `v()`, but the same component inside a `<div>`, and `<svelte:component this={B} v={() => (o.x = {})} />`, do; `<B v={o.x = {}} />` never does (compiler output of 5.59.2 and main). For a defect: the exemption was added for `bind:this` (sveltejs/svelte#16916) and depends on the parent of the component. For intent: most such functions are callbacks whose result is not used, as for event attributes. In which of the cases is the warning meant?
- **`non_reactive_update` for constants, imports, functions and classes** ([[ref:state.warn.non-reactive-update]]): `const v = {}; export { v };` with `{v}` in the template warns although `v` cannot change, because an export specifier marks the binding as reassigned (sveltejs/svelte#12345); `function g() {} g = 1;` with `{g}` warns too (reproduced on 5.59.2). For a defect: the message says that `v` "is updated". For intent: the second case loses an update. Is the warning to be limited to bindings that are assigned?
- **`non_reactive_update` for the functions of a `bind:this` directive** ([[ref:state.warn.non-reactive-update-handler]]): with a plain variable `x`, `<div bind:this={() => x, (v) => (x = v)}>` in an if block warns, and the same functions in `bind:value` do not (reproduced on 5.59.2). For a defect: `x` is referenced only inside functions. For intent: the element changes with the block, as for `bind:this={x}`, which warns. Is the warning meant for this form?
- **Missing `await_reactivity_loss` warnings** ([[ref:async.warn.reactivity-loss]]): the reference gives no warning for a read that is not tracked when the function that reads is called after an `await` of the expression itself, or after an `await` in a function of a plain JavaScript module, or after an awaited promise that was rejected (reproduced on 5.59.2). For a defect: the read is lost in the same way as in the cases that warn. For intent: a comment in the source accepts that some cases are not found, and sveltejs/svelte#17801 removed a check for that reason. Found by the Lean model of package 08-async-04. Is the warning to be emitted?
- **Parentheses around the collection of an each block without `as`** ([[ref:notation.external.each-expression.no-as-parentheses]]): `{#each (items)}` and `{#each (items), i}` are rejected with `expected_token`, although `{#each (items) as item}` is accepted (reproduced on 5.59.2 and on main at commit b7d22d3f1). For a defect: the parentheses are part of a valid expression, and other blocks accept them; the reader of the block (`1-parse/state/tag.js`) returns to the end of the expression without its parentheses, and a comment there says that for an assertion "we need to jump through this hoop" because of them. For intent: nothing found. Unlike the other items, this behavior is specified, as that of the reference, and tested. Are the parentheses to be accepted?
- **Effects created in the teardown function of a suspended effect** ([[ref:effect.in-teardown]]): when a teardown function is called because the derived that owns its effect is disconnected, `$effect(...)` in it creates an effect instead of throwing `effect_in_teardown` (reproduced on 5.59.2; `freeze_derived_effects` calls the function directly and not through `execute_effect_teardown`). For a defect: the documentation of the error says that the rune cannot be used inside an effect cleanup function. For intent: the direct call also makes the function see the current values, which [[ref:reactivity.derived.disconnect-owned-effects]] specifies. Unlike the other items, this behavior is specified, as that of the reference, and tested (`90-formal-pkg-05-derived-effects-04/in-teardown-suspended`). Is the call to throw?
- **Effects left over from a flush that an exception ended** ([[ref:reactivity.error.effect-no-boundary-ends-flush]]): two new `$effect`s, of which the first reads `s` and throws unless it is 0; `flushSync()` throws and the second does not run. A later `s = 0` runs both, although the second reads nothing (reproduced on 5.59.2 and main). A write to another source that a `pre` effect of the same root reads runs the second effect too, and a write to a source that nothing reads does not (reproduced on 5.59.2 and 5.63.0). For a defect: the second effect was dropped with the batch, and whether it runs later depends on unrelated writes. For intent: the run is one that the effect should have had. Are the remaining effects to run in the next flush, only when they are scheduled again, or in the flush of a batch that writes the same source?
- **When a fork with pending work aborts the signals that it replaces** ([[ref:async.abort.fork-commit]]): `commit()` of such a fork aborts nothing until its batch is committed, so an earlier pending run of the same expression can still finish and be shown (reproduced on 5.59.2). An ordinary write aborts it at once and merges the two batches ([[ref:async.abort.rerun]]). For a defect: the difference to an ordinary write. For intent: the comment of `supersedes` (`runtime.js`) says that forks "stay independent until they're committed or discarded", and nothing wrong is shown.
- **An unsubscriber that throws while a component is destroyed** ([[ref:store.sub.unsubscribe-destroy]]): with `{$a}{$b}` in a component and an unsubscriber of `a` that throws, the destruction of the component does not unsubscribe `b`, also when an error boundary handles the exception (reproduced on 5.59.2; the loop in `setup_stores`, `client/reactivity/store.js`, has no `try`). For a defect: the subscription of `b` stays for ever, and when an error boundary handles the exception of a teardown function, the other teardown functions still run ([[ref:reactivity.error.teardown]]). For intent: without a boundary the remaining teardown functions do not run either ([[ref:reactivity.error.teardown-no-boundary]]), and no source speaks of an unsubscriber that throws. Are the other subscriptions to be ended?
- **Default values of await patterns that refer to a later identifier** ([[ref:await.value-pattern]]): the server throws a `ReferenceError`, the client reads an internal object, in development mode too. For a defect: development mode checks the temporal dead zone of each patterns on purpose (sveltejs/svelte#10714, sveltejs/svelte#15369). For implementation-defined behavior: no documentation or test of the reference mentions await patterns.
- **`[open]` for `svelte:element`** ([[ref:css.analysis.attribute-open]]): `<svelte:element this={tag}>` with `[open]` is reported as unused and the rule is removed, also when `tag` is `details` or `dialog` at runtime, where the user agent sets the attribute (reproduced on 5.59.2). For a defect: a type selector is treated as a possible match of every `svelte:element` because its tag is not known, and the same reason holds here. For intent: `whitelist_attribute_selector` (`css-prune.js`) names the two elements, and nothing mentions `svelte:element`. Unlike the other items, this behavior is specified, as the reference has it. Is such an element to count as a possible `details` or `dialog` element?
- **`:root:has(...)` and `:global(...):has(...)` before a combinator** ([[ref:css.analysis.has]], [[ref:sec-applycombinator]]): with `<b></b><p></p>` as the whole template, `:root:has(b) p` and `:global(body):has(b) p` are reported as unused and removed, although they match the `p`; `:root:has(b)` alone is kept, and `:root:has(b) p` is kept when both elements are in a `div` (reproduced on 5.59.2). For a defect: sveltejs/svelte#15140 (commit 522557559, issue sveltejs/svelte#14910) stopped the removal of `:global(.foo):has(.scoped)` for elements at the root of a component. For intent: that change covers only the compound selector that has the elements of the component as candidates, and the analysis is documented as approximate. Unlike the other items, this behavior is specified, as the reference has it (see the NOTE of [[ref:sec-css-selector-analysis]]). Is a compound selector that can match an element outside the component to be compared with all elements of the component?
- **Store subscriptions of a component whose server rendering throws** ([[ref:store.sub.server]]): the generated server code calls `unsubscribe_stores` as its last statement, so when the rendering of the component throws, its store subscriptions are never ended (reproduced on 5.59.2; the generated call is the same on main at commit b7d22d3f1 (after svelte 5.61.1)). For a defect: a store that outlives the request keeps the subscribers of every failed render, and the `onDestroy` callbacks do run after a failure ([[ref:ssr.render.ondestroy-throw-failed]]). For intent: no source speaks of the case. Are the subscriptions to be ended?
- **`null` as the function of an effect** ([[ref:effect.not-callable]]): outside development mode, `$effect(null)` and `$effect.pre(null)` have no effect, while `undefined`, a number or a string cause a `TypeError` when the effect runs, because `create_effect` (`client/reactivity/effects.js`) uses `null` internally for an effect without a function. In development mode the rune call itself throws a `TypeError` for every argument that is not an object, also for `null` (reproduced on 5.59.2). The types of the runes do not permit such arguments. Is `null` to throw in every mode?
- **Event attributes and bindings of `svelte:window` and `svelte:document`** ([[ref:event.attach.after-bindings]]): the listeners of the event attributes are added before those of the bindings, so with `<svelte:window bind:innerWidth={w} onresize={() => log(w)} />` the handler sees the value from before the event (test `12-events/special-window-before-binding`). This document specifies the reference behavior ([[ref:sec-instantiatewindowelement]]). For a defect: the documentation says that event attributes "always fire after events from bindings", and [[ref:sec-annex-f-attach-order]] is a defect for elements. For intent: the example of the documentation is an `oninput` handler on an element, and Svelte 4 also added the event handlers of `svelte:window` before the listeners of its bindings (`Window.js` of 4.2.9, read and not run). Is the documented order to hold for the special elements too?
- **Upper-case property names in the text of a `css` function** ([[ref:transition.run.css-parse]]): `` css: (t) => `WIDTH: ${100 * t}px` `` has no effect, because the reference passes the name `WIDTH` unchanged to `Element.prototype.animate`, which ignores it. This document leaves it implementation-defined. For a defect: CSS compares property names ASCII case-insensitively, and Svelte 4 inserted the text into an `@keyframes` rule. For intent: the documentation shows only lower-case names, and no issue is known to ask for it.
- **Readers of a bound legacy prop whose value did not change** ([[ref:sec-createlegacyprop]], [[ref:legacy.props.equality]], [[ref:legacy.immutable.props]]): with `let o = { a: 1, b: 1 }` in a legacy parent, `<C bind:p={o.a} />` and `o.b = 2`, the statement `$: console.log(p)` of a legacy child runs again although `p` is still 1; with `p={o.a}` it does not. An immutable child whose prop is bound to `x` runs again after `x.n = 2` in the same way (both reproduced on 5.59.2). For a defect: a comment in `prop` (`client/reactivity/props.js`) says that in legacy mode a derived is always created, because Svelte 4 did not trigger updates when a primitive value was updated to the same value, and a bound prop returns before that. For intent: every read of a bound prop evaluates the expression of the parent ([[ref:bind.component.get]]). Are the readers to run again?
- **Repeated `class:this` and `style:this` directives** ([[ref:attr.duplicate]]): `<div class:this={true} class:this={false}>` and `<div style:this="a" style:this="b">` are accepted, while any other repeated `class:` or `style:` directive is `attribute_duplicate` (reproduced on 5.59.2). For a defect: the comment at the check (`1-parse/state/element.js`) gives `<svelte:element bind:this this=..>` as the only reason for the exemption of the name `this`, and that reason does not hold for these directives. For intent: the exemption is written for the name alone, and an attribute `this` of a regular element, for which the reason does not hold either, is exempt too. Unlike the other items, this behavior is specified, as that of the reference, and tested (`02-markup/attr-duplicate-this-directives`). Is the exemption meant for `bind:this` and `this` only?
- **`$name` in the instance script for a module-script store that a snippet shadows** ([[ref:scope.top-level-snippet]]): when the module script declares a store `foo` and a snippet at the top level of the template is named `foo` too, `$foo` in the instance script compiles without an error, but the generated component subscribes to the function of the snippet and throws a `TypeError` ("store.subscribe is not a function") on the client and on the server (reproduced on 5.59.2 with a snippet that is not hoisted; a hoisted one fails before that, [[ref:sec-annex-f-snippet-module-name]]). The analysis (`2-analyze/index.js`) looks the store name up in the scope of the instance script, where it finds the module declaration, and the generated code uses the name, which is then that of the snippet. Is it to subscribe to the store of the module script, or to be rejected, as `$foo` in the template is?
- **Operators in the key path of `bind:group`** ([[ref:bind.group.identity]]): `<input type="checkbox" bind:group={a[u + 1]}>` and `<input type="checkbox" bind:group={a[u - 1]}>` are in one binding group, so a click on one assigns the values that are checked in both, although they bind different places; the same holds for ``a[`x`]`` and ``a[`y`]`` (`extract_all_identifiers_from_expression` in `compiler/utils/ast.js` collects identifiers, literals and `this` only; reproduced on 5.59.2 and on main at commit b7d22d3f1 for the operators). For a defect: `a[i]` and `a[j]` are in different groups. For intent: no source speaks of operators (the function was added by sveltejs/svelte#10368). Unlike most items, this behavior is specified, as that of the reference, and tested (`11-bindings/group-key-path-operators`). Is the group to depend on the operators?
- **Assignments to `$$props` that change `$$restProps`** ([[ref:legacy.props.dollar-props-write]], [[ref:legacy.props.rest-props-delete]]): with `<Child a={1} />`, after `$$props.a = 'A'` in the child `$$restProps.a` is `'A'` too, and after `delete $$props.a` it is absent; an assignment to `$$restProps.a` does not change `$$props` (reproduced on 5.59.2; `transform-client.js` creates `$$restProps` over the view for `$$props`, also on main at commit b7d22d3f1). For a defect: each view is documented as giving the props that the parent passes. For intent: `$$restProps` is the rest of `$$props`, and sveltejs/svelte#11348, which made both views writable, kept this construction; its tests write each view alone. Is an assignment to `$$props` to be visible in `$$restProps`?
- **An exception of an update of a `pending` snippet** ([[ref:svelte-boundary.catch.update]], [[ref:sec-async-pending-snippet]]): it goes to the next enclosing boundary, although an exception of the first rendering of the snippet is handled by the boundary of the snippet itself, when that boundary has `onerror` or `failed` (both reproduced on 5.59.2; `#render` in `dom/blocks/boundary.js` catches the first one, and the branch of the snippet is not marked as content of the boundary). For a defect: the two cases differ, and an exception of an update of a `failed` snippet is handled by its own boundary. For intent: `$effect.pending()` in the snippet does not count the work of its boundary either ([[ref:async.effect-pending.count]]). Is the boundary of the snippet to handle both?
- **Exported `declare enum`** ([[ref:ts.invalid.enum]]): the reference rejects `declare enum E { A }` with `typescript_invalid_feature`, but erases `export declare enum E { A }` and `export declare const enum E { A }`, because the parser marks an exported `declare` declaration as type-only and `ExportNamedDeclaration` (`1-parse/remove_typescript_nodes.js`) then does not visit it. For a defect: the two differ in `export` only, and `export enum` is rejected. For intent: an ambient enum needs no code, which the documentation gives as the reason for not supporting enums, and sveltejs/svelte#19961 (open) proposes to erase `declare enum` as well. Is an ambient enum to be erased or rejected?
- **Changes of an `autofocus` attribute** ([[ref:attr.runtime.autofocus]]): when `f` changes from false to true, `<input autofocus={f}>` neither gets the `autofocus` property nor the focus, while `<input {...{ autofocus: f }}>` gets both (`RegularElement.js` emits the call for the attribute in the initialization only; `set_attributes` applies every changed key). For a defect: other attributes follow their value. For intent: `autofocus` of HTML acts when the element is inserted. Is a later change to have an effect, and is it to focus the element?
- **Nodes of others between the nodes of a mounted root** ([[ref:component.unmount]]): `unmount` removes every node from the first to the last node of the instance, so it also removes the content of another root that was mounted with a node of the instance as its `anchor`, and nodes that other code inserted there; the other root stays mounted without its nodes (reproduced on 5.59.2; `remove_effect_dom` in `reactivity/effects.js` is the same on main at commit b7d22d3f1). For a defect: these nodes do not belong to the instance, and `mount` accepts any child of the target as `anchor`. For intent: the runtime records the content of every effect as a range of siblings, and a block removes its content in the same way (an `{#if}` also removes a node that other code inserted between its nodes); no source was found that promises anything for such nodes. This document leaves it implementation-defined. Found by the Lean model of package 15-components-09. Is `unmount` to keep these nodes?
- **The `xmlns` expression of a `svelte:element` with a falsy tag** ([[ref:svelte-element.falsy]]): for `<svelte:element this={null} xmlns={f()} />` the client calls `f`, so an exception of `f` is thrown although the element renders nothing (reproduced on 5.59.2; `element` in `dom/blocks/svelte-element.js` calls `get_namespace` before it checks the tag, also on main at commit b7d22d3f1). For a defect: the expressions of the other attributes are not evaluated then, and server rendering does not evaluate this one either. For intent: no source speaks of it. This document leaves it implementation-defined. Found by the Lean model of package 16-special-elements-08. Is the expression to be evaluated only when an element is created?
- **Stop and cleanup functions that use their own store** ([[ref:sec-storesubscribe]], [[ref:lib.store.derived.stopped]]): when the stop function of a `writable` store subscribes to that store, the store is started again, but `set` does not notify the new subscriber and the second stop function is never called; when the cleanup function of a derived store stops the store during a recomputation, the callback is called once more and the cleanup function that it returns is never called (reproduced on 5.59.2; `subscribe` in `store/shared/index.js` sets `stop = null` after `stop()` returned; the file is the same on main at commit b7d22d3f1). For a defect: a subscriber that is never notified, and resources that are never released. For intent: no source speaks of such functions, Svelte 4 has the same code (from reading), and stores are in maintenance mode. Unlike most items, this behavior is specified, as that of the reference, and tested (`20-stdlib-reactivity/writable-stop-subscribes-again`, `20-stdlib-reactivity/derived-cleanup-stops-store`). Is the store to be in the stopped state while its stop function runs?
- **An attribute without a value next to a spread attribute** ([[ref:attr.spread.merge]], [[ref:attr.class.static-empty]]): `<p data-x class {...{}}>` gets `data-x="true"` and `class="true"`, on the client and on the server, while `<p data-x class>` gets two empty attributes. For intent: an attribute without a value is the value `true` of the merged object, as for a component, and both sides agree. For a defect: adding a spread attribute that does not name the attribute changes its value, and the class name `true` is a defect next to a scoping class or a `class:` directive ([[ref:sec-annex-f-class-no-value]]). This document specifies the behavior of the reference, and the test `02-markup/attr-no-value-spread` asserts it.
- **`defaultValue` that disappears from a spread attribute** ([[ref:attr.spread.removed]]): `<input {...o} />` shows the text `null` after `o` changes from `{ defaultValue: 'x' }` to `{}`, because the property is set to null, and `<input defaultValue={undefined} />` shows `undefined`. Server rendering outputs no `value` attribute for a nullish `defaultValue`. For intent: the properties `defaultValue` and `defaultChecked` are assigned as they are, with and without a spread attribute. For a defect: no user wants to see these texts. This document has the steps of the reference (step 9 of [[ref:sec-applyattribute]], step 6.l of [[ref:sec-applyspreadattributes]]); no test asserts it.
- **`toJSON` of a function, and `Date` objects of another realm, in `$state.snapshot`** ([[ref:state.snapshot.uncloneable]], [[ref:state.snapshot.date]]): the documentation says that the snapshot of "a value" with a `toJSON` method clones the value returned from `toJSON`. The reference returns a function with a `toJSON` property itself, and gives the ISO string of a `Date` of another realm, because it tests `typeof value === 'object'` and `value instanceof Date`. This document specifies both; `04-state/snapshot-function-tojson` asserts the first, and no test asserts the second.
- **A reset while a boundary task is in progress** ([[ref:sec-boundaryfail]], [[ref:svelte-boundary.failed]]): the `failed` snippet of a boundary throws in an update, `transformError` returns a thenable that is pending, and the program calls the reset function of the earlier exception, which it has not used yet. The content is created again; when the thenable is fulfilled, `onerror` is called and the `failed` snippet is rendered next to the new content, which stays (reproduced on 5.59.2). For a defect: a boundary otherwise shows its content or its `failed` snippet, not both. For intent: nothing found; the second exception did happen, and no source speaks of the case. Unlike the other items, this behavior is specified, as that of the reference, and tested (`90-formal-pkg-16-special-elements-12/reset-during-task`). Is the reset to cancel the task, or is the task to remove the new content?
- **A second reset function called while the content is shown** ([[ref:sec-boundaryfail]], [[ref:svelte-boundary.reset]]): a boundary handles an exception of its content and then one of an update of its `failed` snippet, so the program has two reset functions, neither of them called. It calls both. Each call creates the content, so it is in the document twice (reproduced on 5.59.2 and on main at commit b7d22d3f1). For a defect: a boundary otherwise shows its content once; sveltejs/svelte#16134 expects that a call made while the content is shown does nothing or renders the content again, and the documentation of `svelte_boundary_reset_noop` says that a click on a reset button while the content is rendered "will _not_ cause the contents to be rendered again". For intent: sveltejs/svelte#16171, which closed that issue, limits each reset function to one call, and the documentation speaks only of a function that was called before. Like the item about a reset while a boundary task is in progress, this behavior is specified, as that of the reference, and tested (`90-formal-pkg-16-special-elements-13/reset-content-shown`). What an exception does afterwards is not open ([[ref:sec-annex-f-boundary-content-twice]]). Is the second call to do nothing, or to replace the content?
- **Objects with an empty String as custom properties of a component** ([[ref:sec-component-custom-properties]]): for `<C --c={[]} />` the server writes the declaration `--c: ;`, and the client, also on hydration, removes the property, because `style.setProperty` does so for an empty String (server output reproduced on 5.59.2; the client was read in `css-props.js`). For a defect of the client: sveltejs/svelte#18634 made the client remove only `null`, `undefined` and the empty String "matching the server and `style:`", and for a `style:` directive this document requires the empty value ([[ref:sec-annex-f-style-empty-object]]). For intent: nothing found. Is the property to have the empty value, or not to be set?
- **Order of attributes and spread attributes of a slot element** ([[ref:sec-renderslotelement]]): in `<slot {...o} b="2" />` a property `b` of `o` wins over the attribute after it, on the client and the server (reproduced on 5.59.2; both `SlotElement` visitors collect all attributes before the spread attributes, since commit fe8a9ce31). For a defect: on elements and components the later one wins, and Svelte 4 kept the source order for slot elements too (`get_slot_data`). For intent: client and server agree, and no source speaks of it. Unlike most items, this behavior is specified, as that of the reference, and tested (`91-legacy/slot-props-spread-precedence`). Is the later attribute to win?
- **A snippet block and other content for the same named slot** ([[ref:sec-legacy-slots-interop]]): `<C>{#snippet item()}s{/snippet}<b slot="item">c</b></C>` is accepted, and `<slot name="item" />` renders the `b` element, in either order (reproduced on 5.59.2; the generated slot map has the key `item` twice). For a defect: the same conflict for the default slot is the compile error `snippet_conflict`, and two elements for one slot are `slot_attribute_duplicate`. For intent: client and server agree, the snippet is still passed as a prop, and sveltejs/svelte#13427, which introduced the interoperability, does not mention the case. Unlike most items, this behavior is specified, as that of the reference, and tested (`91-legacy/slot-interop-snippet-and-content`). Is it to be an error?
- **Missing `assignment_value_stale` warnings** ([[ref:state.dev.assignment-value-stale]]): with a state proxy, `(o.x ??= []).push(1)` warns when `o` is a state variable, a parameter or an ordinary variable, but not when `o` is a prop of the `$props()` pattern, a derived, a store subscription or the item of an each block, nor when the target is `f().x` or `this.x`. The value is discarded in all these cases. For a defect: the documentation of the warning gives no such limit, and the compiler only returns before it reaches the check (`build_assignment` in `client/visitors/AssignmentExpression.js`: `transform.mutate`, or no binding). Against it: later changes made the warning more conservative on purpose (sveltejs/svelte#17574). No issue found. Implementation-defined here (Annex E).
- **A spread `value` of a `select` that stays undefined** ([[ref:html.select.spread]]): with `<select {...{ value: undefined, title }}>`, a change of `title` deselects every option, also one that the user has selected, although the creation of the element leaves the selection to the options. For a defect: an `input` keeps what the user entered in this case ([[ref:attr.spread.input-clear]]). Against it: a defined `value` of a spread is also applied again on every update. No issue found. Implementation-defined here (Annex E).
- **An `await` in the callee of a render tag, in an `on:` directive and in `this` of `svelte:component`** ([[ref:async.suspending.positions]]): with `experimental.async`, `{@render (await load())(x)}`, `<button on:click={h(await p)}>` and `<svelte:component this={await p} />` are accepted, and the client output has the `await` in a function that is not async, so it does not parse; for `svelte:component` the server output does not parse either (reproduced on 5.59.2 and on main at commit b7d22d3f1). For a defect: the documentation allows `await` inside the markup. For intent: the last two are deprecated syntax, and no document names these positions. Are they to be rejected at compile time or supported?
- **A state variable in the head of a `for` statement and the iterations** ([[ref:sec-initializestatevariable]]): ECMA-262 copies the variables of `for (let i = $state(0); i < 3; i++)` for each iteration, so functions created in different iterations see different variables. Is the source copied with its value, or do all iterations share one source? The reference gives no answer: its client output does not transform the variable ([[ref:sec-annex-f-state-for-init]]), and its server output has an ordinary variable, so there functions created in the iterations return 0, 1 and 2. For one source: a state variable is bound to a source, and the copied binding is still that source. For a source per iteration: the server output, and the behavior of the variable without the rune. Found by the Lean model of package 00-front-21, which shares the source.
- **Nestings that the content model table does not list** ([[ref:sec-content-model-table]], [[ref:html.placement.parent]], [[ref:html.placement.ancestor]]): the reference accepts `<p><details>...</details></p>` without a diagnostic, and the same with `dialog`, `figure`, `figcaption`, `search`, `center`, `li` and other elements whose start tag closes a `p` element in the HTML parser; also `<li><span><li>x</li></span></li>`, `<dt><my-e><dd>x</dd></my-e></dt>`, `<ruby><p><rt>x</rt></p></ruby>` and `<nobr>1<nobr>2</nobr></nobr>`. The client template and the server output go through the HTML parser, so the inner element is lost (`<p></p>`, `<nobr>1</nobr>`) or moved out, on the client without a warning, and dynamic content of `details` in `p` throws a `TypeError` (reproduced on 5.59.2 and on main at commit 3e8a77309, svelte 5.63.0). For a defect: the comment at the table (`html-tree-validation.js`) says that it is to contain the elements that close an ancestor, and the optional end tag rules of the HTML standard name `details`, `dialog`, `figcaption`, `figure` and `search` for `p`, which the table omits. For intent: it is based on an older list, and no source says that it is to be complete. This document specifies the table of the reference (test `02-markup/placement-unlisted-accepted`) and leaves the rendering of these nestings implementation-defined. Found by the Lean model of package 00-front-28. Are they to be rejected, or to be rendered as written?

The six items that were listed here earlier were decided by a Svelte maintainer, and this document was updated accordingly:

- **Debug tag in legacy mode** ([[ref:debug.legacy-rerun]]): a defect. The untrack of sveltejs/svelte#13690 was meant only for deep changes; a reassigned argument must be logged again ([[ref:sec-annex-f-debug-legacy]]).
- **String-literal import of `beforeUpdate`** ([[ref:source.import.before-after-update]]): intended. The runtime error `lifecycle_legacy_only` is enough, and no compile error is required ([[ref:sec-annex-f-intended]]).
- **Empty class on the server** ([[ref:attr.class.server]]): a defect. The server must output no class attribute, like the client ([[ref:sec-annex-f-class-empty]]).
- **Content that is only a no-break space next to a `children` snippet** ([[ref:snippet.props.conflict]]): a defect. The content is a `snippet_conflict` ([[ref:sec-annex-f-snippet-conflict-nbsp]]).
- **Holes and undefined elements in the dependency array of a derived store** ([[ref:lib.store.derived.falsy]]): undefined behavior ([[ref:sec-undefined-behavior]]). This document places no requirement on it, lists it in Annex E ([[ref:sec-annex-e-00-front-undefined]]), and no test asserts it.
- **Class components of custom renderers** ([[ref:renderer.mount.class-component-new]], [[ref:renderer.mount.class-component-new-dom-target]]): intended. `new` mounts with the component's own renderer, so a target of that renderer works and a DOM target throws ([[ref:sec-annex-f-intended]]).

For the following confirmed defects only the remedy is unclear:

- [[ref:sec-annex-f-class-expression]]: is a class expression whose name starts with `$` to be rejected or accepted?
- [[ref:sec-annex-f-store-global]]: is a name such as `$1foo` to be rejected, or to be a plain global reference?
- [[ref:sec-annex-f-snippet-module-name]]: is the snippet to shadow the module binding, or is `declaration_duplicate` to be reported?
- [[ref:sec-annex-f-flushsync-throws]]: are the pending changes to be flushed in a microtask, or before the exception propagates?
- [[ref:sec-annex-f-model-lost-deps]]: without `experimental.async`, is an effect to be re-entered by its own nested `flushSync()`, or is the run to be deferred? In async mode the call is ignored on main.
- [[ref:sec-annex-f-pending-untracked]]: is the untracked call to return the count, or to throw `effect_pending_outside_reaction`?
- [[ref:sec-annex-f-group-unresolved]]: is the expression to be accepted or rejected with a code?
- [[ref:sec-annex-f-default-value-server]] and [[ref:sec-annex-f-textarea-hydrate]]: is the server (hydration) to follow mount in full, including the value of the bound variable?
- [[ref:sec-annex-f-attach-order]]: is the code to be corrected, or the documented order to be limited to delegated events?
- [[ref:sec-annex-f-let-destructure]]: are these patterns to be supported or rejected?
- [[ref:sec-annex-f-for-heads]]: is such a head to assign, or to be rejected?
- [[ref:sec-annex-f-state-fields]]: is `['x'] = 1` after `x = $state(0)` to be kept, or to be rejected as a duplicate?
- [[ref:sec-annex-f-each-class]]: is the class to become reactive, as in Svelte 4, or only not to crash?
- [[ref:sec-annex-f-export-implicit]]: is the binding to be a prop or an export of the component?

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
- `$effect.pending()` returns 0 in a derived that was created where there is no current effect ([[ref:effect.pending]], [[ref:effect.pending.outside]]): the message of `effect_pending_outside_reaction` says that the rune can be called inside an effect or derived.
- Mutating a prop that is bound, through the bound prop of a component in between, to a store subscription sets the store ([[ref:bindable.mutation.notify]]): `capture_store_binding` (`client/reactivity/store.js`) is documented to tell whether a getter "reads a prop that is a store binding", at any depth (sveltejs/svelte#13887).
- `ownership_invalid_mutation` is not emitted for a destructuring assignment to a member of a prop ([[ref:props.mutate.warning]], where it is now implementation-defined): sveltejs/svelte#15678 replaced a check that caught more cases by one that warns only "in simple and easy-to-reason-about cases".
- `ownership_invalid_binding` is also emitted when a member of an unbound prop is bound (`bind:value={o.inner}`, [[ref:state.dev.ownership-binding]], [[ref:props.ownership.binding]]): the compiler looks up the innermost object of the bound expression on purpose (`object(attribute.expression)` in `3-transform/client/visitors/shared/component.js`, sveltejs/svelte#15678), and the runtime tests the value of the whole expression. As with the prop itself, the child can change state that the component does not own.
- In a marked legacy component, `{item.v}` is not updated when `item` is an each context or a snippet parameter whose value is a state proxy and its property `v` changes. This document required it and now leaves it implementation-defined ([[ref:sec-readnestedstate]]); the maintainers call it expected that such a component does not follow state created with runes elsewhere (sveltejs/svelte#17677, sveltejs/svelte#16203).

## Observations not investigated {#sec-annex-f-observations}

These were noticed during the review. They have no test, and whether they are defects was not decided.

- Unknown compiler options with the name of a property of `Object.prototype` may not be reported.
- Listeners of custom elements may be registered again when an element is connected again.
- The documentation says that an empty number input yields `undefined`; the runtime gives `null`.
- The executable model isolated further mechanisms in which the reference and the specification, or both and the documentation, differ ([[ref:sec-annex-d-model-open]]). Reproduced, not reviewed:
  - An effect that was invalidated by its own write and read nothing is removed from the tree before it runs again (since 5.58.1); the documentation does not ask for the run.
  - Dirty deriveds are checked against runs that a batch keeps, and batches are merged outside async mode, which changes the order or number of evaluations and runs.

## Later changes {#sec-annex-f-later-changes}

These later changes of the reference implementation alter behavior that this document specifies, without correcting a defect that is listed above. This document describes the pinned version. They are to be considered when the pinned version is updated:

- An unknown modifier of a transition directive is rejected with the new code `transition_invalid_modifier` (sveltejs/svelte#19551, issue sveltejs/svelte#19186, commit e57cbac19, svelte 5.60.1). The tests `13-transitions/modifier-unknown` and `13-transitions/directive-syntax-forms` do not compile there.
- `state_referenced_locally` is also emitted for declaration tags (sveltejs/svelte#19477, issue sveltejs/svelte#18428, commit 26a7166e2, svelte 5.60.0). The issue calls the warning "nice to have".
- A top-level `for await` selects runes mode (sveltejs/svelte#19688, commit 6342deb8f, after svelte 5.61.1).
- `fork().commit()` throws `fork_timing` where the flush is blocked (sveltejs/svelte#19659, commit f46274fa2, svelte 5.61.0). Whether the earlier behavior was a defect was not decided.
- In async mode `flushSync()` in an effect does nothing (sveltejs/svelte#19532, commit b2b4550e2, svelte 5.61.0; sveltejs/svelte#19649, commit 2767e7b00, svelte 5.61.1).
- `$inspect` is rejected with `inspect_invalid_placement` where its value is used (sveltejs/svelte#19524, commit 6d9f90daa, svelte 5.60.1).
- In custom renderers, `bind:this` is supported (sveltejs/svelte#19467, commit 90718c0d8, svelte 5.60.0).
- `$state` and `$derived` are allowed in computed class fields (sveltejs/svelte#19817, commit 11bdefa22, after svelte 5.61.1).
- Some malformed destructuring patterns are rejected with another code, and an unparenthesized sequence after a type annotation in a const tag with `const_tag_invalid_expression` instead of `expected_token` (sveltejs/svelte#19686, commit a3bf48c1c, svelte 5.61.1).
- New deprecation warnings are emitted for legacy syntax (among them sveltejs/svelte#19713, commit 4782e1130, after svelte 5.61.1).
- `{@render f.call(...)}`, `f.apply(...)` and `f.bind(...)` are no longer rejected with `render_tag_invalid_call_expression`; in development mode the runtime checks that the callee is a snippet instead (sveltejs/svelte#19540, commit 11571529c, svelte 5.60.2). The tests of [[ref:render.call-apply-bind]] do not fail to compile there.
- A `svelte-ignore` comment before `<svelte:options>` suppresses the warnings about its attributes, such as `options_deprecated_accessors` and `options_deprecated_immutable` (sveltejs/svelte#19713, commit 4782e1130, after svelte 5.61.1). This document says that it does not ([[ref:legacy.accessors.deprecated]], [[ref:legacy.immutable.deprecated]]). The tests `91-legacy/accessors-deprecated-svelte-ignore`, `91-legacy/immutable-deprecated-svelte-ignore` and `90-formal-pkg-91-annex-b-legacy-03/deprecated-ignored` fail there.
