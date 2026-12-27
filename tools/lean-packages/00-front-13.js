#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-13) for the two requirements about all compile
 * warnings together (sec-conformance-compiler): every required warning is reported once for each occurrence of
 * its condition, and no other warning with a code of Annex C. Work package 00-front-13; the expected warnings are
 * those of `svelte-model pkg-00-front-13` (formal/lean/SvelteElements/Pkg00Front13*.lean, Annex D), the function
 * `session` of the theorem `session_warnings`.
 *
 * A test compares the multiset of all warnings of a source. The cases have more than one occurrence of a
 * condition, places that nearly have it, and warnings that a comment or `warningFilter` suppresses. The script
 * stops if a case is not accepted, if the model and `svelte/compiler` disagree about one, or if a compile warning of Annex C is in
 * no case, except `options_renamed_ssr_dom` (the harness sets the option `generate`) and
 * `a11y_incorrect_aria_attribute_type_id` (no attribute has this type, sec-diagnostics-reserved). It also
 * compares compiler instances that compile several sources one after another with new instances of the reference,
 * which emits each warning about compile options once; an occurrence counts also when the compilation is rejected
 * or `warningFilter` rejects the warning (sec-compile-options-warnings, `Policy`). `options_renamed_ssr_dom` is
 * compared there.
 *
 * Not generated, because the reference has a defect there: a state variable that is declared and read in a
 * function directly inside an arrow function whose body is an expression (sec-annex-f-parameter-default-depth),
 * `export * as s` of a module with a state variable `s` (sec-annex-f-namespace-export-reference), and a state
 * variable that a second `var` declares again (sec-annex-f-var-redeclared-warning).
 *
 *   node tools/lean-packages/00-front-13.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { run } from '../lean-check/unified-run.js';
import { jobs, fileOf } from './lib/00-front-13-jobs.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-00-front-13';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const SPEC = ['conformance.compiler.warnings', 'conformance.compiler.no-other-warnings'];

/** @typedef {import('./lib/00-front-13-jobs.js').Source & { name: string, what: string }} Case */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string} what @param {string} source @param {Partial<Case>} [more] */
const add = (name, what, source, more = {}) => cases.push({ name, what, source: `${source.trim()}\n`, ...more });

// ---- components -----------------------------------------------------------------------------------
add('a11y', 'accessibility warnings of several elements, several of one element and several for one attribute', `
<script>
	let { f, x } = $props();
</script>

<img /><img alt="a photo of a picture" src="a.png" />
<div accesskey="a" aria-foo="1" aria-bar="2" tabindex="1"></div>
<div role="foo bar"></div>
<div role="checkbox slider" tabindex="0"></div>
<a href="#" accesskey="b">a</a>
<a href="/a" accesskey="c">a</a>
<h2 aria-hidden="true"></h2>
<div onclick={f} onmouseover={f} onmouseout={f}></div>
<button onclick={f} onmouseover={f} onfocus={f}>a</button>
<!-- svelte-ignore a11y_missing_attribute -->
<div><img /><marquee>a</marquee><blink>b</blink></div>
{#if x}<img />{:else}<img alt="a" />{/if}
{#snippet s()}<video src="a.mp4"></video>{/snippet}
{@render s()}
`);
add('a11y-all', 'every accessibility warning', `
<script>
	let { f } = $props();
</script>

<div aria-activedescendant="i"></div>
<meta aria-hidden="true" />
<input type="text" autocomplete="nope" autofocus />
<meta role="button" />
<div onclick={f}></div>
<button></button>
<figure><p>x</p><figcaption>y</figcaption><p>z</p></figure>
<div><figcaption>y</figcaption></div>
<div aria-label></div>
<div aria-hidden="maybe" aria-labelledby></div>
<div role="heading" aria-level="x"></div>
<div aria-live="x" aria-relevant="x"></div>
<div role="checkbox" aria-checked="x" tabindex="0"></div>
<div role="button" onclick={f} onkeydown={f}></div>
<label>x</label>
<div scope="col"></div>
<h2></h2>
<div role="widget"></div>
<button role="article">x</button>
<li onclick={f} onkeydown={f}>x</li>
<h3 role="button" tabindex="0">x</h3>
<div tabindex="0">x</div>
<nav role="navigation">x</nav>
<div role="article" aria-checked="true"></div>
<a href="/" aria-checked="true">x</a>
`);
add('attributes', 'warnings of several attributes of one start tag, of components and of nested elements', `
<script>
	import C from './C.svelte';

	let { x } = $props();
	let onclick = () => {};
</script>

<p is="a-b" className="a" htmlFor="b" a:b="c" d:e={x}>a<b is="c-d">b</b></p>
<C className="a" a:b="1" c="{x}" d='{x}' e="{x} " f={x} g="a" />
<c-d a="{x}" />
<b a="{x}" xlink:href="a" xml:lang="en"></b>
<button {onclick} {onfocus} onblur={onblur} onkeyup={onkeydown}>a</button>
<!-- svelte-ignore attribute_avoid_is, attribute_quoted -->
<p is="e-f" className="b"><C a="{x}" /></p>
<svelte:element this={x} is="g-h" />
`, { options: { runes: true } });
add('elements', 'warnings of elements: two of each kind, in blocks and outside', `
<script>
	import lower from './C.svelte';
	import used from './C.svelte';

	let { C, x, f } = $props();
	used;
</script>

<div /><span /><input /><C /><svg><path /></svg>
<lower></lower><lower>a</lower><used></used>
<svelte:component this={C} />
{#if x}<svelte:component this={C} /><svelte:self />{:else}<svelte:self />{/if}
<svelte:element this="a">a</svelte:element><svelte:element this={'a'}>a</svelte:element><svelte:element this="b{x}" />
<slot></slot><slot name="a">b</slot>
<form>{#if x}<form>a</form>{/if}</form>
<ul><li>a<li>b<li>c</ul>
<!-- svelte-ignore element_implicitly_closed -->
<div><p>a</div>
<!-- svelte-ignore slot_element_deprecated -->
<slot name="c"></slot>
<button on:click={f} on:focus on:click={f}>a</button><C on:click={f} />
`);
add('blocks', 'empty clauses of all blocks and texts with several runs of control characters', `
{#if 1} {:else if 2}	{:else}
{/if}
{#each [1] as i} {:else} {/each}
{#await 1} {:then} {:catch} {/await}
{#key 1} {/key}{#snippet a()} {/snippet}{#snippet b()}{/snippet}
{#if 1}<!-- a -->{/if}{#if 1}&#32;{/if}{#if 1}a{/if}
<!-- svelte-ignore block_empty -->
{#key 2}{#if 1} {/if}{/key}
<p title="\u202aa\u202b\u202cb">\u202aa\u202b</p>
<p>{'\u202aa\u202b'}{\`\u202a\${''}\`}</p>
<!-- svelte-ignore bidirectional_control_characters -->
<p>\u202a</p>
`);
add('comments', 'words of comments that are no warning codes, each time they are evaluated', `
<script>
	// svelte-ignore foo, avoid-is, state_referenced_locally
	let a = 1;
	/* svelte-ignore foo bar */
	let b = a;
	// svelte-ignore baz
</script>

<!-- svelte-ignore foo, foo, a11y-hidden, block_empty, bar -->
<p>{a}{b}</p>
<!-- svelte-ignore qux -->
`, { options: { runes: true } });
add('comments-legacy', 'words of comments that are no warning codes, in legacy mode', `
<!-- svelte-ignore foo avoid-is -->
<p is="a-b" className="a"></p>
<slot></slot>
{#if 1}<svelte:self />{/if}
<button on:click>a</button>
`, { options: { runes: false } });
add('state', 'local reads and plain variables: one warning for each read, one for each variable', `
<script module>
	let shared = $state(0);
	console.log(shared);
	class M {}
	export function m() {
		class N {}
		return [new M(), new N()];
	}
</script>

<script>
	let { p, q = $bindable(), ...rest } = $props();
	let count = $state(0);
	let raw = $state.raw({});
	let object = $state({});
	let double = $derived(count * 2);
	let plain = 1;
	let other = 2;
	let hidden = 3;
	let element;

	console.log(count, count, raw, object, double, double, p, q, rest.a);
	console.log(() => count, $state.snapshot(double));
	$inspect(count);

	function f() {
		class A {}
		let local = $state(1);
		if (local) return new (class {})();
		return () => [new (class {})(), new A(), local];
	}

	function change() {
		count = 1;
		plain = 2;
		hidden = 2;
		f();
	}
	// svelte-ignore state_referenced_locally
	console.log(count, count);
</script>

<p bind:this={element}>{plain}{plain}{other}</p>
<button onclick={() => { change(); return hidden; }}>{count}{object}</button>
`);
add('props-object', 'reads of the object of all props and of a rest binding', `
<script>
	let props = $props();
	let { a } = props;
	console.log(props.b, () => props.c);
</script>

{a}
`);
add('legacy', 'warnings of legacy mode, two of each kind', `
<script context="module">
	let shared = 0;
	let constant = 1;

	export function set(v) {
		shared = v;
	}
</script>

<script>
	export let unused, second, used;
	export const readable = 1;
	let list = [[1, 2]];
	let total, sum;

	$: total = shared + shared + constant;
	$: sum = shared + total;

	if (list) {
		$: list;
	}
	function f() {
		$: list;
	}
	// svelte-ignore export_let_unused
	export let third;
</script>

{#each list as [first, ...others]}
	<input bind:value={others[0]} /><input bind:value={others[1]} /><input bind:value={first} />
{/each}
<button on:click={f} on:focus={f}>{sum} {total} {used}</button>
`);
add('stores', 'subscriptions with the names of runes, and components that are created with new', `
<script>
	import Old from './Old.svelte';
	import { state, derived } from './stores.js';

	const target = document.body;
	const a = $state(1);
	const b = [$state(2), $derived, $state];
	const c = f($derived);
	new Old({ target });
	new Old({ target, props: {} });
	new Old({ props: {} });
	const d = new Old({ target });
</script>

{a}{b}{c}{d}
`);
add('stores-module', 'a rune that is called in the module script, where a store has its name', `
<script module>
	import { state } from './stores.js';

	let count = $state(0);
	console.log(count, () => count);
	export function up() {
		count += 1;
	}
</script>

{count}
`, { options: { runes: true } });
add('scripts', 'the attributes of the script elements', `
<script context="module" foo bar="b">
	export const a = 1;
</script>

<script lang="js" foo>
	let { b } = $props();
</script>

{b}
`);
add('options-element', 'warnings about the attributes of svelte:options', `
<svelte:options customElement="x-y" accessors immutable preserveWhitespace />

<script>
	let props = $props();
</script>

<slot></slot>{props.a}
`);
add('options-element-legacy', 'the attributes of svelte:options in legacy mode', `
<svelte:options accessors immutable={false} />

<slot></slot>
`);
add('custom-element', 'a custom element: an identifier and a rest element take all props, a slot element is not deprecated', `
<svelte:options customElement="x-y" />

<script>
	let { a, ...rest } = $props();
</script>

<slot></slot>{a}{rest.b}
`, { options: { customElement: true } });
add('custom-element-props', 'a custom element with a props configuration', `
<svelte:options customElement={{ tag: 'x-z', props: { a: {} } }} />

<script>
	let { ...rest } = $props();
</script>

{rest.a}
`, { options: { customElement: true } });
add('renderer', 'a component with a custom renderer', `
<div is="a-b" className="c" a:b="c" /><img />
<svelte:element this="a" />
{#if 1} {/if}
`, { options: { runes: true, experimental: { customRenderer: 'my-renderer' } } });

const STYLE = `
<h1>a</h1>
<p>b</p>
COMMENT<style>
	p, q, .a {
		color: red;
	}

	h1 {
		.b & {
			color: red;
		}
	}

	p:is(p, i) u, h1:is(h1, b) {
		color: red;
	}
</style>
`;
add('styles', 'every unused complex selector, once', STYLE.replace('COMMENT', ''));
add('styles-ignored', 'unused complex selectors after a comment that ignores the code', STYLE.replace('COMMENT', '<!-- svelte-ignore css_unused_selector, foo -->\n'), { options: { runes: true } });
add('styles-template', 'the selectors that no element of the template can match, with blocks, snippets, components and values of attributes', `
<script>
	import C from './C.svelte';

	let { a, b, ...rest } = $props();
	let on = $state(false);
</script>

{#snippet row()}<i class="r">1</i>{/snippet}
<ul class={a ? 'x' : 'y'} title={a && 'z'}><li class={['l', on && 'm', { n: on }]}>{@render row()}</li></ul>
<ol class="o" class:p={on}>{#if a}<li>1</li>{:else}<b>2</b>{/if}<u>3</u></ol>
<div style:color="red"><C {a} {row}><em>4</em></C></div>
<section>{#each [1, 2] as n}<s>{n}</s>{/each}{@html b}</section>
<button {...rest} onclick={() => (on = !on)}>5</button>

<style>
	.x, .y, .w { top: 0 }
	[title='z'], [title='false'], [title='v'] { top: 1px }
	.l, .m, .n, .k { top: 2px }
	ul .r, li > i, ol .r, div i, section i { top: 3px }
	.o.p, .o.q { top: 4px }
	li + u, b + u, li + b, u + li { top: 5px }
	div > em, div + em, s + s, s + ul { top: 6px }
	button.any, section.any { top: 7px }
</style>
`);
add('styles-selectedcontent', 'the selectors that can match the clone of an option in a selectedcontent element', `
<select>
	<button><selectedcontent></selectedcontent></button>
	<option value="a"><b>A</b></option>
</select>
<option value="c"><i>C</i></option>

<style>
	selectedcontent b, button b { top: 0 }
	selectedcontent i, button i { top: 1px }
	option > b, option > i { top: 2px }
</style>
`);

// ---- compile options --------------------------------------------------------------------------------
add('options', 'the deprecated and the removed compile options, also with the value false', '<p>a</p>', { options: { accessors: false, immutable: true, loopGuardTimeout: 100, enableSourcemap: false, hydratable: true } });
add('options-undefined', 'the same compile options with the value undefined', '<p>a</p>', { options: { accessors: undefined, immutable: undefined, loopGuardTimeout: undefined, enableSourcemap: undefined, hydratable: undefined } });
add('filter', 'the option warningFilter rejects some codes', '<img /><p is="a-b"></p><p is="c-d" className="a"></p>', { options: { hydratable: true }, filtered: ['attribute_avoid_is', 'options_removed_hydratable'] });

// ---- a component without a condition ------------------------------------------------------------------
add('quiet', 'places that nearly have the condition of a warning', `
<script module>
	export const constant = 1;
	class M {}
	new M();
</script>

<script>
	import Child from './C.svelte';

	let { a, b = $bindable() } = $props();
	let count = $state(0);
	let double = $derived(count * 2);
	let fixed = 1;
	class A {}
	const read = () => [count, a, double, new A()];
	b;
</script>

<!-- svelte-ignore await_waterfall -->
<button onclick={() => count++} class="x{fixed}">{count}{double}{a}{constant}{read()}</button>
<Child {a} b={a} c="x" /><br /><img src="a.png" alt="a" />
{#if a}{count}{/if}
<svelte:element this={a} />
<p>\u200e\u200f</p>
`);

// ---- Svelte modules -----------------------------------------------------------------------------------
add('module', 'a Svelte module', `
import Old from './Old.svelte';

let count = $state(0);
let double = $derived(count * 2);
export const copy = [count, count, double, () => count];

export function make(target) {
	class A {}
	class B {}
	count += 1;
	let local = $state(1);
	new Old({ target });
	new Old({ target });
	return [new (class {})(), new (class {})(), A, B, local];
}
`, { module: true });
add('module-comments', 'the comments of a Svelte module', `
let count = $state(0);
// svelte-ignore state_referenced_locally, foo, avoid-is
export const copy = [count, count];
// svelte-ignore foo
export const other = count;
export function f() {
	// svelte-ignore perf_avoid_inline_class
	return new (class {})();
}
`, { module: true });
// between two literals with such a character there is one without, because of sec-annex-f-bidi
add('module-bidi', 'literals of a Svelte module with bidirectional control characters', `
export const a = 'a\u202eb\u202ec';
export const b = 'plain';
export const c = \`\u2066x\${b}y\${b}\u202a\`;
export const d = [/\u202a/.source, 'plain'];
// svelte-ignore bidirectional_control_characters
export const e = '\u202b';
`, { module: true, isolate: true });
add('module-quiet', 'a Svelte module without a condition of a warning, with options that only components have', `
let count = $state(0);
class A {}
export function up() {
	count += 1;
	return [count, new A()];
}
`, { module: true, options: { accessors: true, hydratable: true } });
add('module-filter', 'the option warningFilter for a Svelte module', `
let count = $state(0);
export const copy = count;
export function f() {
	return new (class {})();
}
`, { module: true, filtered: ['state_referenced_locally'] });

// ---- the model -----------------------------------------------------------------------------------------
const list = await jobs(cases);
list.forEach((j, k) => {
	if (j instanceof Error) throw new Error(`${cases[k].name}: ${j.message}`);
});
/** @param {any} o @param {number} k @returns {string[]} */
function codes(o, k) {
	if (o?.result !== 'accepted') throw new Error(`${cases[k].name}: ${o?.result ?? 'no result'}`);
	return o.warnings.map((/** @type {any} */ w) => w.code).sort();
}
/** @param {any} o @returns {any} */
const fine = (o) => {
	if (o.error) throw new Error(o.error);
	return o;
};
const outs = run('pkg-00-front-13', list.map((j) => ({ once: false, jobs: [j] }))).map((/** @type {any} */ o, /** @type {number} */ k) => codes(fine(o)[0], k));

// ---- the reference ------------------------------------------------------------------------------------
const require = createRequire(import.meta.url);
/** A new instance of the reference, which has not emitted any warning about compile options. */
function reference() {
	const file = require.resolve('svelte/compiler');
	delete require.cache[file];
	return /** @type {typeof import('svelte/compiler')} */ (require(file));
}
/** @param {typeof import('svelte/compiler')} svelte @param {import('./lib/00-front-13-jobs.js').Source} c @returns {string} */
function compiled(svelte, c) {
	const options = { filename: fileOf(c), generate: /** @type {const} */ ('client'), dev: false, ...c.options, ...(c.filtered ? { warningFilter: (/** @type {any} */ w) => !c.filtered?.includes(w.code) } : {}) };
	try {
		return (c.module ? svelte.compileModule : svelte.compile)(c.source, /** @type {any} */ (options)).warnings.map((w) => w.code).sort().join() || 'no warning';
	} catch (e) {
		// an error without a code is no rejection
		if (!/** @type {any} */ (e).code) throw e;
		return 'rejected';
	}
}
/** @param {any} o @returns {string} */
const result = (o) => (o.result === 'accepted' ? o.warnings.map((/** @type {any} */ w) => w.code).sort().join() || 'no warning' : o.result);
/** Compare one compiler instance. @param {string} name @param {import('./lib/00-front-13-jobs.js').Source[]} sources @param {any[]} inputs */
function same(name, sources, inputs) {
	const svelte = reference();
	const model = fine(run('pkg-00-front-13', [{ once: true, counts: true, jobs: inputs }])[0]).map(result);
	const got = sources.map((c) => compiled(svelte, c));
	got.forEach((g, n) => {
		if (g !== model[n]) throw new Error(`${name}, source ${n}: the model and the reference differ\nmodel:     ${model[n]}\nreference: ${g}`);
	});
	return model;
}
same('all cases, twice', [...cases, ...cases], [...list, ...list]);

const OLD = { accessors: true, immutable: false, loopGuardTimeout: 1, enableSourcemap: true, hydratable: true };
const p = '<p is="a">a</p>';
/** @type {Record<string, import('./lib/00-front-13-jobs.js').Source[]>} */
const instances = {
	'once for each code': [{ source: p, options: { accessors: true } }, { source: p, options: OLD }, { source: p, options: OLD }],
	'a module does not read the options': [{ source: 'let a;', module: true, options: OLD }, { source: p, options: OLD }],
	'the old values of generate': [{ source: 'let a;', module: true, options: { generate: 'dom' } }, { source: p, options: { generate: 'ssr' } }],
	'the old values of generate, component first': [{ source: p, options: { generate: 'ssr' } }, { source: 'let a;', module: true, options: { generate: 'dom' } }],
	'invalid options': [{ source: p, options: { accessors: 'yes' } }, { source: p, options: OLD }],
	'a source with an error': [{ source: '<script>const a = 1; a = 2;</script>', options: { hydratable: true } }, { source: p, options: OLD }],
	'a rejected warning': [{ source: p, options: OLD, filtered: ['options_deprecated_accessors', 'options_removed_hydratable'] }, { source: p, options: OLD }]
};
for (const [name, sources] of Object.entries(instances)) {
	const inputs = await jobs(sources);
	for (const j of inputs) if (j instanceof Error) throw new Error(`${name}: ${j.message}`);
	const got = same(name, sources, inputs);
	if (!got.some((g) => g.includes('options_'))) throw new Error(`${name}: no warning about compile options`);
}

const annex = fs.readFileSync(path.join(ROOT, 'spec/92-annex-c-diagnostics/02-catalogue.md'), 'utf8').split('\n');
const first = annex.findIndex((l) => l.startsWith('## ') && l.includes('{#sec-diagnostics-catalogue-compile-warnings}'));
const length = annex.slice(first + 1).findIndex((l) => l.startsWith('## '));
const table = annex.slice(first + 1, first + 1 + length).flatMap((l) => /^\| `([^`]*)` \|/.exec(l)?.[1] ?? []);
const seen = new Set(outs.flat());
const missing = table.filter((c) => !seen.has(c) && !['options_renamed_ssr_dom', 'a11y_incorrect_aria_attribute_type_id'].includes(c));
if (!table.length || missing.length) throw new Error(`no case has the warnings ${missing.join(', ')}`);

// ---- the files ------------------------------------------------------------------------------------------
const js = (/** @type {any} */ v) => (v === undefined ? 'undefined' : JSON.stringify(v));
/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const options = Object.entries(c.options ?? {}).map(([n, v]) => `${n}: ${js(v)}`);
	if (c.filtered) options.push(`warningFilter: (warning) => !${JSON.stringify(c.filtered)}.includes(warning.code)`);
	const lines = [`spec: ${JSON.stringify(SPEC)}`, `description: ${JSON.stringify(`Exactly the required warnings: ${c.what} (generated from the Lean model)`)}`, `kind: '${outs[k].length ? 'compile-warning' : 'compile'}'`];
	// the reference reports a warning about compile options only once, also if warningFilter rejects it
	if (c.filtered?.some((x) => x.startsWith('options_'))) lines.push('isolate: true');
	// svelte 5.59.2 can miss the warning after another compilation (sec-annex-f-bidi)
	if (c.isolate) lines.push('isolate: true');
	if (options.length) lines.push(`compileOptions: { ${options.join(', ')} }`);
	lines.push(`warnings: ${JSON.stringify(outs[k])}`);
	files.set(`${c.name}/${fileOf(c)}`, c.source);
	files.set(`${c.name}/test.js`, `// Generated by tools/lean-packages/00-front-13.js from the Lean model of the compile warnings
// (formal/lean/SvelteElements/Pkg00Front13.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	${lines.join(',\n\t')}
});
`);
});
if (check) {
	const present = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
	const problems = present.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		if (!present.includes(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	cases.forEach((c, k) => console.log(`${c.name}: ${outs[k].join(' ')}`));
}
