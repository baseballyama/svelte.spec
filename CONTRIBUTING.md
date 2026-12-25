# Authoring guide

This document is the contract every author of the specification and of the conformance suite follows. If something here conflicts with your intuition, this document wins. If something is missing, follow the closest existing precedent and note it in your report.

## 1. Goals

- Define **Svelte 5** (the language accepted by `svelte@5.x`, reference version pinned in `package.json`) precisely enough that an independent compiler + runtime can be built from this document alone.
- Every normative requirement is **testable** and **tested** by the conformance suite in `tests/suite`.
- The suite passes 100% against the reference implementation (`tests/adapters/reference.js`), except entries listed with a justification in `tests/adapters/reference.expected-failures.json` (reference bugs only; each entry links to the clause and explains why the reference is wrong).
- Grammar is written in a formal, machine-checked notation (section 5). The grammar tooling in `grammar/` extracts every `grammar` block, checks it is well formed, and runs it as a parser against the reference parser.
- Core runtime semantics have formal models in `formal/` (Lean 4 proofs and an executable reference model differentially tested against the reference runtime).

Only Svelte 5 is in scope. Legacy mode (non-runes components) is part of Svelte 5 and is specified in Annex B, the way ECMA-262 specifies legacy web features in its Annex B.

## 2. Normative vs. implementation-defined

The specification defines **observable behavior**:

- whether a source text is accepted or rejected, and the **error code** of a rejection;
- which **warning codes** the compiler emits;
- the DOM produced and mutated by a component at runtime, including timing relative to `flushSync()`, `tick()`, microtasks, and animation frames;
- the order of observable side effects (effects, teardown functions, event handlers, `console.log` calls from user code, lifecycle callbacks);
- the HTML produced by server rendering, modulo comments and insignificant whitespace;
- the behavior of the public runtime modules (`svelte`, `svelte/reactivity`, `svelte/store`, ...);
- runtime error and warning codes.

The following are **implementation-defined** and must never be asserted by a test: generated JavaScript and CSS text, CSS scoping class names and hashes, hydration marker comments, error/warning message wording (codes are normative, messages are not), source map contents, the internal module structure of the runtime (`svelte/internal/*`), and the timing of anything the spec explicitly leaves unspecified. Annex E lists every implementation-defined aspect; when you leave something implementation-defined, add a bullet to `spec/94-annex-e-implementation-defined/` in your chapter's own file (see section 8).

Write the spec from the behavior of the reference implementation (a checkout of sveltejs/svelte at the pinned version, by default `../svelte`, or `SVELTE_REPO`), not from documentation alone. Documentation is informative; source code and observed behavior are the ground truth. When the reference behavior is clearly a bug (contradicts docs, is inconsistent, crashes), specify the intended behavior, add a NOTE explaining the divergence, add an expected-failures entry, and describe the defect in Annex F. Be conservative: "surprising" is not "buggy". Read the history of the code, the pull request that introduced it, the issues, the documentation and the reference's own tests before calling a behavior a bug; when they do not settle the question, specify the reference behavior (or leave it implementation-defined) and record the question in Annex F.

## 3. Repository layout

```
spec/                         normative text (mdsvex markdown), one folder per chapter
  NN-chapter-slug/NN-clause-slug.md
grammar/                      grammar tooling: extract, well-formedness check, PEG interpreter, differential test
formal/lean/                  Lean 4 models and proofs
formal/model/                 executable reference model of the reactivity algorithms
tests/harness/                conformance harness (runner, adapter interface, DOM environment)
tests/adapters/reference.js   adapter for the reference implementation (svelte@pinned)
tests/suite/<area>/<test>/    conformance tests
tools/                        coverage checker and other tooling
src/                          the SvelteKit site that renders spec/ to GitHub Pages
```

## 4. Writing spec text

### 4.1 Files and clause identity

Each `.md` file in `spec/` is one clause and starts with frontmatter:

```yaml
---
id: sec-each-block        # globally unique clause id, prefix sec-
title: The each block     # clause title
---
```

Chapter folders contain an `index.md` (the chapter clause; frontmatter `id` and `title` too) plus clause files. Ordering is by the numeric filename prefix. Clause numbers (like 9.2.3) are assigned by the site automatically; never write clause numbers by hand.

Sub-clauses are markdown headings (`##`, `###`, ...) with an explicit id:

```md
## Static semantics: early errors {#sec-each-block-early-errors}
```

Every heading must have an explicit `{#sec-...}` id. Ids are lower-kebab-case, globally unique, and stable.

### 4.2 Structure of a construct clause

Follow ECMA-262. For a syntactic construct, use these sub-clauses in this order, omitting the ones that do not apply:

1. **Syntax**: one or more `grammar` code blocks (section 5).
2. **Static semantics: early errors**: conditions under which the compiler must reject the program, each with its error code.
3. **Static semantics: warnings**: conditions under which the compiler must emit a warning code.
4. **Static semantics**: other analysis (scoping, mode determination, classification) as named abstract operations.
5. **Runtime semantics: client**: what happens when the construct is instantiated, updated, and destroyed in the browser.
6. **Runtime semantics: server**: what server rendering outputs.
7. **Runtime semantics: hydration**, if it differs from "behaves as if rendered by the client" in an observable way.

Non-syntactic clauses (reactivity model, library modules) are organized however is clearest, still with `{#id}` headings.

### 4.3 Normative requirements

Each testable normative statement is marked with a requirement marker at its start:

```md
- [[req:each.key.reuse]] When the key of an item is equal (SameValueZero) to the key of an item in the previous iteration, the existing item block is reused and moved; it is not recreated.
```

- Requirement ids are lower-case, dot-separated, and globally unique. Prefix with your chapter's area (section 8).
- Every requirement must be covered by at least one test (section 6). Coverage is checked by `pnpm coverage`.
- Use RFC 2119 keywords in upper case: MUST, MUST NOT, SHOULD, MAY. Statements without a marker are explanatory.
- One requirement per marker. Prefer many small requirements to one big one.

Cross references: `[[ref:sec-each-block]]` renders as a link titled with the clause title (works across files). `[[ref:each.key.reuse]]` links to a requirement. Plain markdown links to external specs are fine (link the exact section of HTML, DOM, CSS, ECMA-262).

Notes and examples: use blockquotes starting with `NOTE` or `EXAMPLE` (`> NOTE: ...`). They are informative.

### 4.4 mdsvex pitfalls

Files are compiled by mdsvex, so `{` and `}` in prose are Svelte expressions and `<tag>` in prose is markup. **All Svelte or HTML syntax in prose must be inside inline code or fenced code blocks.** Never write a bare `{#each}`, `{`, `<div>`, or `<script>` outside code. `pnpm build` fails otherwise. Fenced code languages: `svelte`, `js`, `ts`, `css`, `html`, `grammar`, `algorithm`.

### 4.5 Algorithm conventions

Runtime and static semantics are written as named **abstract operations** in the style of ECMA-262, inside fenced `algorithm` blocks or as numbered markdown lists:

```algorithm
EvaluateEachBlock(block, anchor)
1. Let collection be ? Evaluate(block.expression).
2. If collection is null or undefined, set collection to an empty list.
3. ...
4. Return unused.
```

- Abstract operation names are `PascalCase(args)`. Define each in exactly one place, with a heading `### OperationName ( a, b ) {#sec-operationname}`, and reference it with `[[ref:...]]`.
- "Let x be ...", "Set x to ...", "If ..., then", "For each element e of list, do", "Return ...", "Assert: ..." (an invariant, not a check), "Throw a compile error with code `c`", "Throw a runtime error with code `c`", "Emit a warning with code `c`". `?` propagates a thrown JavaScript exception, as in ECMA-262.
- ECMAScript semantics are referenced by their ECMA-262 names (SameValue, ToString, Call, IsCallable, ...). DOM and HTML operations are referenced by the DOM/HTML standard names, with links.

### 4.6 Shared vocabulary

The reactivity chapter (`spec/07-reactivity`) owns the abstract reactivity model. Other chapters MUST use these names (the reactivity chapter defines them precisely; others reference them):

- Signals: **source** (`CreateSource(v)`), **derived** (`CreateDerived(fn)`), with operations `Get(signal)`, `Set(source, value)`, `Untrack(fn)`.
- Effects: `CreateEffect(kind, fn)` where kind is one of `user` (`$effect`), `pre` (`$effect.pre`), `render` (template updates), `block` (control-flow blocks like if/each), `branch` (a block's content), `root` (`$effect.root`, component roots). `DestroyEffect(effect)`, `PauseEffect(effect)` / `ResumeEffect(effect)` (outro/intro handling).
- Scheduling: **batch** (`CurrentBatch()`), `ScheduleEffect(effect)`, `Flush()` (what `flushSync()` does), **microtask flush**.
- Component instantiation: `InstantiateComponent(component, props, anchor)`; component **context** (`CurrentComponentContext()`).
- Proxies: `CreateStateProxy(value)` for deeply reactive `$state`.

If you need an operation that does not exist, define it in your chapter with a clear name and note it in your final report.

## 5. Grammar notation

Grammar is written in `grammar` fenced blocks using a PEG notation (Svelte's reference parser is a hand-written recursive-descent parser whose behavior is ordered-choice). The grammar tooling extracts all blocks from all files and combines them into one grammar.

```grammar
EachBlock ::= EachBlockOpen Fragment EachBlockElse? EachBlockClose
EachBlockOpen ::= "{" _ "#each" __ @Expression __ "as" __ EachItem EachIndex? EachKey? _ "}"
EachIndex ::= _ "," _ Identifier
```

- `Name ::= expression` defines a nonterminal. A definition may continue on following lines indented with whitespace. One nonterminal is defined exactly once across the whole spec.
- `"text"` is a case-sensitive literal; `i"text"` is ASCII case-insensitive.
- `[a-z0-9_]`, `[^<{]` are character classes (with `\n`, `\t`, `\\`, `\]`, `\u{XXXX}` escapes). `.` matches any single code point.
- Juxtaposition is sequence. `/` is ordered choice. `( )` groups. `e?`, `e*`, `e+` are optional, zero-or-more, one-or-more (greedy, possessive, as in PEG). `&e` and `!e` are positive and negative lookahead.
- `_` is a predefined nonterminal for optional white space and `__` for required white space. White space is ECMAScript WhiteSpace and LineTerminator code points, which is what the reference parser skips (see `grammar/EXTERNALS.md`). Both are defined by the notational conventions clause (00-front).
- `$name:e` captures the text matched by `e` under `name`; `$=name` matches exactly the text most recently captured under `name` in the current or an enclosing production invocation (dynamic scope). Use it for matching end-tag names: `"<" $tag:ElementName ... "</" $=tag _ ">"`. `$=name` with no capture in scope fails.
- `@Name` is an **external nonterminal** delegated to another language: `@Expression`, `@Pattern`, `@Program`, `@StyleSheet`, etc. The notational conventions clause defines each external nonterminal precisely (for example, `@Expression` matches the longest prefix that parses as an ECMAScript `Expression`, extended with TypeScript syntax when the component uses `lang="ts"`). Do not invent new external nonterminals; if you need one, define it in your own clause under a heading "External nonterminal @Name" and report it.
- Nonterminal names are PascalCase. Helper nonterminals must be prefixed with the name of the construct they belong to (`EachBlockOpen`, not `Open`) so names never collide across chapters.
- Externals currently implemented by the tooling: `@Expression`, `@EachBlockExpression`, `@Pattern`, `@SnippetParameters`, `@LexicalDeclaration`, `@Program`, `@StyleSheet`, `@UnicodeIDStart`, `@UnicodeIDContinue`, `@UnicodeUppercaseLetter` (definitions in `grammar/EXTERNALS.md`).
- A grammar block may be preceded by a line `<!-- grammar: informative -->` to exclude it from the extracted grammar (use for illustrative fragments only).

Productions describe acceptance only. The abstract syntax (which parts of a match are "the expression", "the context pattern", etc.) is described in prose right after the block. Context-sensitive constraints that PEG cannot express (e.g. matching closing tag names, raw-text elements) are written as early errors or as explicit "Supplemental syntax" notes.

### 5.1 Nonterminal registry

These top-level nonterminals are defined by the chapter indicated. Reference them freely from other chapters; define only the ones assigned to you.

| Nonterminal | Chapter |
|---|---|
| `_`, `__`, `Identifier`, `LineTerminator`, external nonterminals | 00-front (notational conventions) |
| `Component`, `ScriptElement`, `StyleElement`, `SvelteOptionsElement` | 01-source-text |
| `Fragment`, `Node`, `Text`, `Comment`, `Element`, `RegularElement`, `ElementName`, `StartTag`, `EndTag`, `Attribute`, `AttributeValue`, `ExpressionTag`, `SpreadAttribute` | 02-markup |
| `Block` (`IfBlock / EachBlock / AwaitBlock / KeyBlock / SnippetBlock`), `IfBlock`, `EachBlock`, `AwaitBlock`, `KeyBlock` | 09-control-flow |
| `SnippetBlock`, `SpecialTag`, `RenderTag`, `HtmlTag`, `ConstTag`, `DebugTag`, `DeclarationTag` | 10-template-tags |
| `Directive`, `BindDirective`, `OnDirective`, `ClassDirective`, `StyleDirective`, `UseDirective`, `TransitionDirective`, `AnimateDirective`, `LetDirective`, `AttachTag` | 11-directives (OnDirective and LetDirective grammar here; their semantics in Annex B) |
| `Component` element forms (`ComponentElement`), `SvelteElement` names | 12-components / 13-special-elements |

`Node ::= Text / Comment / ExpressionTag / Block / SpecialTag / Element` and `Element ::= SvelteOptionsElement / SpecialElement / ComponentElement / RegularElement` (ordering decided by 02-markup). `SpecialElement` is defined by 13-special-elements.

## 6. Conformance tests

### 6.1 Layout

One test per directory: `tests/suite/<area>/<test-name>/`. `<area>` is your chapter area (section 8). A test directory contains:

- `main.svelte`: the entry component (or `main.svelte.js` for module tests);
- any other `.svelte`, `.svelte.js`, `.svelte.ts`, `.js` files it imports;
- `test.js`: the test definition.

Keep tests small and focused: one behavior per test, named after the behavior (`keyed-reorder-reuses-nodes`, not `test1`). Prefer `<script lang="ts">` only when testing TypeScript; otherwise plain `<script>` keeps tests portable.

### 6.2 test.js

```js
import { defineTest } from '#harness';

export default defineTest({
	// REQUIRED: clause ids and/or requirement ids this test covers (at least one requirement id)
	spec: ['each.key.reuse'],
	description: 'Keyed each reuses DOM nodes when items are reordered',

	// REQUIRED: one of
	//   'runtime'         mount (and by default also SSR + hydrate) and interact
	//   'ssr'             server render only; compare html
	//   'compile'         must compile without errors; optional `warnings` (exact list, [] means none)
	//   'compile-error'   must fail to compile with `error.code`
	//   'compile-warning' must compile and emit exactly `warnings` (list of codes, order-insensitive)
	kind: 'runtime',

	// runtime only: which modes to run. Default ['client', 'server', 'hydrate'].
	//   client  = mount() into an empty target
	//   server  = render() and compare against `ssrHtml ?? html`
	//   hydrate = render() on the server, put the HTML into the target, hydrate(), then run test()
	modes: ['client', 'hydrate'],

	compileOptions: { dev: false },   // only documented compile options; `runes`, `dev`, `namespace`, `customElement`, `css`, `experimental`, ...
	level: 'language',                // lowest conformance level the test applies at (default 'language'; see 6.5)
	isolate: false,                   // run in a worker process of its own (for tests that leave state of the implementation behind, or that such state affects)
	props: {},                        // props passed to main.svelte
	html: '<p>a</p><p>b</p>',         // expected target innerHTML after initial mount + flush (normalized compare)
	ssrHtml: undefined,               // expected server output if it differs from html

	error: { code: 'each_key_without_as' },   // compile-error only
	warnings: ['a11y_missing_attribute'],      // compile / compile-warning: expected warning codes

	// runtime only: expected runtime warning codes emitted during the whole test (dev mode), order-insensitive
	runtimeWarnings: [],
	// runtime only: if mounting or test() is expected to throw a Svelte runtime error with this code
	runtimeError: undefined,

	async test({ target, assert, flushSync, tick, raf, logs, warnings, window, mode, props }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
		assert.deepEqual(logs, ['effect 1']);
	}
});
```

Helpers passed to `test()`:

- `target`: the mount target element (a `<main>` in a jsdom document).
- `assert`: `node:assert/strict` plus `assert.htmlEqual(actual, expected)` (normalizes whitespace, attribute order, and strips comments).
- `flushSync`, `tick`: from the implementation under test.
- `raf.tick(ms)`: advance the fake clock to `ms` milliseconds (absolute) and run animation frames and Web Animations. Time starts at 0. Use for transitions and animations.
- `logs`: array of `console.log` calls made during the test (each entry is the single argument, or an array if several were passed).
- `warnings`: runtime warning codes captured so far.
- `window`: the jsdom window. `mode`: the current mode. `props`: the props object.
- `level`: the conformance level the suite runs at (section 6.5).

Only use the public API of the implementation (`svelte`, `svelte/*` public modules) in tests and components. Never import `svelte/internal/*`, never import `svelte/compiler` in a runtime test, never assert on generated code, class hashes, or hydration comments.

### 6.3 Coverage rules

- Every `[[req:...]]` in the spec has at least one test whose `spec` lists it. Requirements with several branches (each error code, each binding, each a11y rule, each modifier) need a test per branch.
- Every compile error code and every compile warning code of the reference implementation has at least one test that triggers it, and the spec defines when it is emitted.
- Each early error needs a negative test (`compile-error`) and, where meaningful, a near-miss positive test (`compile`) that shows the boundary.
- Runtime behavior tests should run in all three modes unless a mode is meaningless; restrict `modes` only with a reason (put it in `description`).

### 6.4 Running

```
pnpm test                      # whole suite against the reference adapter
pnpm test suite/09-control     # filter by path substring
pnpm test --adapter path/to/adapter.js
pnpm test --level language     # run at a conformance level (language, diagnostic, reference; default reference)
pnpm coverage                  # requirement coverage report; fails on uncovered requirements or unknown ids
```

All tests MUST pass against the reference at every level before you finish (or be listed in the expected-failures file with justification).

### 6.5 Conformance levels

Every requirement belongs to one of three conformance levels (`spec/00-front/02-conformance.md`, `sec-conformance-levels`):

- **language**: syntax, acceptance and rejection of source texts (but not the error code), runtime semantics, and that a runtime error is thrown (but not its code);
- **diagnostic**: error codes, warning codes and the conditions and counts of warnings whose codes the spec defines, and how diagnostics are reported;
- **reference**: what is needed only to match the reference exactly: no warnings whose codes the spec does not define, and requirements a clause assigns to this level explicitly.

The level of a requirement follows from what it requires (the table in `sec-conformance-levels-assignment`); write nothing for that default. An early error ("It is a compile error with code `c` if ...") is automatically split: the rejection is language, the code is diagnostic. When a requirement only exists to match the reference (a warning the reference reports more or fewer times than once per occurrence, or behavior that would otherwise be implementation-defined and is pinned for drop-in compatibility), give it an explicit level by writing `*Level: reference.*` right after its marker, and say in your chapter's Annex E file that the aspect is implementation-defined below the reference level. An explicit level can only raise the default.

Tests:

- The harness relaxes assertions by itself (`tests/harness/README.md`, "Conformance levels"): below `diagnostic` it does not check error codes or warnings; at `diagnostic` it ignores warnings whose codes are not in Annex C. You do not need `level` for ordinary compile-error, warning or runtime-error tests.
- Set `level: 'reference'` on the tests of a requirement with an explicit reference level, and on tests that assert the absence of warnings with codes the spec does not define.
- Set `level: 'diagnostic'` (or guard with `ctx.level`) when `test()` or `testServer()` itself inspects `warnings`, an error's code, or the head script of a development-mode diagnostic; the harness cannot relax assertions made in your own code.
- Do not set `level: 'language'`; it is the default.

## 7. Style

- Language: English, precise, terse. Present tense. "The compiler", "the runtime", "the implementation".
- Prefer exact algorithms to prose for anything ordering-sensitive.
- Link to the HTML, DOM, CSS, and ECMA-262 specifications for behavior they define rather than restating it.
- Do not copy the Svelte documentation; it is a tutorial, this is a specification. You may adapt short examples.

## 8. Chapter ownership

Each chapter owns its `spec/<chapter>/` folder, its `tests/suite/<area>/` folder, and the requirement-id prefix(es) below. Do not edit files owned by other chapters. If another chapter needs a change, describe it in your final report.

| Chapter folder | Test area | Req prefixes |
|---|---|---|
| `00-front` | `00-front` | `notation.`, `conformance.` |
| `01-source-text` | `01-source` | `source.`, `options.`, `mode.` |
| `02-markup` | `02-markup` | `markup.`, `attr.`, `text.`, `ns.`, `html.` |
| `03-scoping` | `03-scoping` | `scope.`, `store.sub.`, `ts.` |
| `04-state` | `04-state` | `state.` |
| `05-derived-effects` | `05-derived-effects` | `derived.`, `effect.` |
| `06-props` | `06-props` | `props.`, `bindable.`, `host.`, `inspect.` |
| `07-reactivity` | `07-reactivity` | `reactivity.`, `batch.`, `untrack.`, `tick.` |
| `08-async` | `08-async` | `async.` |
| `09-control-flow` | `09-control-flow` | `if.`, `each.`, `key.`, `await.` |
| `10-template-tags` | `10-template-tags` | `snippet.`, `render.`, `html-tag.`, `const.`, `debug.`, `decl.` |
| `11-bindings` | `11-bindings` | `bind.` |
| `12-events` | `12-events` | `event.` |
| `13-transitions` | `13-transitions` | `transition.`, `animate.` |
| `14-element-directives` | `14-element-directives` | `use.`, `attach.`, `class.`, `style.` |
| `15-components` | `15-components` | `component.`, `context.`, `lifecycle.` |
| `16-special-elements` | `16-special-elements` | `svelte-window.`, `svelte-document.`, `svelte-body.`, `svelte-head.`, `svelte-element.`, `svelte-boundary.`, `svelte-options.` |
| `17-styling` | `17-styling` | `css.` |
| `18-ssr-hydration` | `18-ssr-hydration` | `ssr.`, `hydrate.`, `api.` |
| `19-custom-elements` | `19-custom-elements` | `ce.` |
| `20-stdlib-reactivity` | `20-stdlib-reactivity` | `lib.reactivity.`, `lib.store.`, `lib.window.` |
| `21-stdlib-motion` | `21-stdlib-motion` | `lib.motion.`, `lib.transition.`, `lib.animate.`, `lib.easing.`, `lib.events.`, `lib.attachments.` |
| `22-custom-renderers` | `22-custom-renderers` | `renderer.` |
| `90-annex-a-grammar` | (generated) | |
| `91-annex-b-legacy` | `91-legacy` | `legacy.` |
| `92-annex-c-diagnostics` | `92-diagnostics` | `diag.`, `a11y.` |
| `94-annex-e-implementation-defined` | none | |
| `93-annex-d-formal` | none | |
| `95-annex-f-reference-defects` | none | |

Annex F (`95-annex-f-reference-defects`) is informative and lists the confirmed defects of the reference implementation. Every entry of `tests/adapters/reference.expected-failures.json` is described there; when you add or remove an entry, update the annex.

Annex E (`94-annex-e-implementation-defined`) is shared: each chapter adds its own file named after the chapter (e.g. `09-control-flow.md`) and touches no other file there.
