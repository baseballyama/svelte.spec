#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-09) for how the runtime reports its
 * warnings and errors (sec-diagnostic-codes-runtime-warnings, sec-diagnostic-codes-runtime-errors), from
 * the scenarios of the Lean models (`svelte-model runtime-reports`,
 * formal/lean/SvelteStatic/Pkg00Front09Scenarios.lean).
 *
 * Every group below is a component whose test performs the operations of some scenarios. It is a test in
 * development mode and one in production mode; the expected warnings are the whole multiset of the codes that
 * the model reports for these scenarios in the mode. So a test fails for a missing warning, for one that is
 * emitted more often, for one with another code or an unknown code, and for a development-only
 * warning in production mode. The harness reads the codes from the arguments of `console.warn` and from the thrown
 * object. The expected warnings are written for each mode of the harness, because it does not check a plain list in
 * the mode `server`. Some scenarios have no warning, for example raw-one, void-empty and equality-same.
 *
 * The scenario `waterfall` has no test: the reference does not emit `await_waterfall` (an expected
 * failure of tests/suite/08-async/warn-await-waterfall, Annex F).
 *
 * The script stops if the codes or the development-only codes of the model differ from the tables of Annex C, if the
 * model cannot read a code again, or if a runtime warning has no scenario.
 *
 *   node tools/lean-packages/00-front-09.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { run } from '../lean-check/unified-run.js';

const KEY = '00-front-09';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

const WARNING = ['conformance.diag.runtime-warning', 'conformance.runtime.warning-code', 'conformance.runtime.no-other-warnings', 'conformance.runtime.no-implementation-warnings'];
const DEV = ['conformance.profile.dev-diagnostics'];
const PROD = ['conformance.diag.runtime-warning.dev-only'];
const ERROR = ['conformance.diag.runtime-error', 'conformance.runtime.error', 'conformance.runtime.error-code'];

// ---- the model and Annex C -------------------------------------------------------------------------
const annex = fs.readFileSync(path.join(ROOT, 'spec/92-annex-c-diagnostics/02-catalogue.md'), 'utf8').split('\n');
/** The codes and modes of a table of Annex C.
 * @param {string} name @returns {[string, string][]} */
const table = (name) => {
	const start = annex.findIndex((l) => l.startsWith('## ') && l.includes(`{#sec-diagnostics-catalogue-${name}}`));
	if (start < 0) throw new Error(`Annex C has no table ${name}`);
	/** @type {[string, string][]} */
	const out = [];
	for (let i = start + 1; i < annex.length && !annex[i].startsWith('## '); i++) {
		const m = /^\| `([^`]*)` \| ([^|]*) \|/.exec(annex[i]);
		if (m) out.push([m[1], m[2]]);
	}
	return out;
};
const warnings = ['client-warnings', 'server-warnings', 'shared-warnings'].flatMap(table);
const errors = ['client-errors', 'server-errors', 'shared-errors'].flatMap(table);

const model = run('runtime-reports', []);
/** @param {string} what @param {string[]} a @param {string[]} b */
const same = (what, a, b) => {
	if (JSON.stringify([...a].sort()) !== JSON.stringify([...b].sort())) throw new Error(`${what} of the model differ from Annex C`);
};
same('the runtime warnings', model.warningCodes, warnings.map(([c]) => c));
same('the development-only warnings', model.devOnly, warnings.filter(([, m]) => m === 'dev').map(([c]) => c));
same('the runtime errors', model.errors.map((/** @type {any} */ e) => e.code), errors.map(([c]) => c));
for (const e of model.errors) {
	if ([...e.dev, ...e.prod].some((c) => c !== e.code)) throw new Error(`the code ${e.code} is not read from the thrown object`);
}
/** @type {Map<string, { dev: string[], prod: string[] }>} */
const scenarios = new Map(model.scenarios.map((/** @type {any} */ s) => [s.name, s]));
{
	const seen = new Set([...scenarios.values()].flatMap((s) => [...s.dev, ...s.prod]));
	same('the codes of the scenarios', [...seen], warnings.map(([c]) => c));
}

// ---- the groups --------------------------------------------------------------------------------------
/** @typedef {{ name: string, description: string, uses: string[], modes: string[], files: Record<string, string>, co?: Record<string, any>, isolate?: boolean, test?: string, error?: Partial<Record<'dev' | 'prod', string>> }} Group */
/** @type {Group[]} */
const groups = [
	{
		name: 'state',
		description: 'operations on state proxies: console.log, the four equality operators, includes, $state.snapshot, an assignment whose value is used, bind: to a property that is not reactive, a mutation of an unbound prop and an unbound prop passed on with bind:',
		uses: ['console', 'equality', 'inequality', 'equality', 'inequality', 'equality-same', 'search', 'snapshot', 'assign', 'check', 'mutation', 'binding'],
		modes: ['client'],
		files: {
			'main.svelte': `<script>
	import Child from './Child.svelte';

	const o = { a: 1 };
	const plain = { a: 'x' };
	const p = $state(o);
	const q = $state({ a: null });
	const list = $state([o]);

	export function all() {
		console.log(p);
		const same = [p === o, p !== o, p == o, p != o, p === p];
		const found = list.includes(o);
		const copy = $state.snapshot(() => {});
		const value = (q.a = {});
		return [...same, found, typeof copy, typeof value];
	}
</script>

<input bind:value={plain.a} />
<Child value={p} />
`,
			'Child.svelte': `<script>
	import Grandchild from './Grandchild.svelte';

	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value.a = 5)}>{value.a}</button>
<Grandchild bind:value />
`,
			'Grandchild.svelte': `<script>
	let { value = $bindable() } = $props();
</script>

<p>{value.a}</p>
`
		},
		test: `	test({ target, instance, assert, flushSync }) {
		assert.deepEqual(instance.all(), [false, true, false, true, true, false, 'function', 'object']);
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '5');
	}`
	},
	{
		name: 'bindings',
		description: 'bind: with a property that has no dependency: of a state proxy, a function binding, one with a svelte-ignore comment, and bind:this on an element outside and inside an if block',
		uses: ['check-proxy', 'check-function', 'check-ignored', 'check-this', 'check-this-block'],
		modes: ['client'],
		files: {
			'main.svelte': `<script>
	const p = $state({ a: 'p' });
	const f = { a: 'f' };
	const ignored = { a: 'i' };
	const outside = { a: null };
	const inside = { a: null };
	let show = $state(true);

	export const names = () => [outside.a.tagName, inside.a.tagName];
</script>

<input bind:value={p.a} />
<input bind:value={() => f.a, (v) => (f.a = v)} />
<!-- svelte-ignore binding_property_non_reactive -->
<input bind:value={ignored.a} />
<p bind:this={outside.a}></p>
{#if show}<b bind:this={inside.a}></b>{/if}
`
		},
		test: `	test({ target, instance, assert, flushSync }) {
		flushSync();
		assert.deepEqual([...target.querySelectorAll('input')].map((i) => i.value), ['p', 'f', 'i']);
		assert.deepEqual(instance.names(), ['P', 'B']);
	}`
	},
	{
		name: 'render',
		description: 'raw snippets with a text, with two elements and with one element, svelte:element with the tags of a void element and of another one, an event attribute whose value is not a function, a select with an invalid value, slide of an inline element, a second unmount and a second reset',
		uses: ['raw-text', 'raw-two', 'raw-one', 'void', 'void-empty', 'void-other', 'handler', 'select', 'slide', 'unmount', 'reset'],
		modes: ['client'],
		files: {
			'main.svelte': `<script>
	import { createRawSnippet, mount, unmount } from 'svelte';
	import { slide } from 'svelte/transition';
	import Empty from './Empty.svelte';

	const text = createRawSnippet(() => ({ render: () => ' x ' }));
	const two = createRawSnippet(() => ({ render: () => '<b></b><i></i>' }));
	const one = createRawSnippet(() => ({ render: () => ' <b></b> ' }));
	let br = $state('br');
	let b = $state('b');
	let s = $state(1);
	let v = $state('x');
	let fails = true;
	let reset;

	function check() {
		if (fails) throw new Error('x');
		return 'ok';
	}

	export function all(node) {
		slide(node);
		const root = mount(Empty, { target: node });
		unmount(root);
		unmount(root);
		fails = false;
		reset();
		reset();
	}
</script>

<div>{@render text()}</div>
<div>{@render two()}</div>
<div>{@render one()}</div>
<svelte:element this={br}>x</svelte:element>
<svelte:element this={br}></svelte:element>
<svelte:element this={b}>x</svelte:element>
<button onclick={(s = undefined)}>{s}</button>
<select multiple bind:value={v}><option>x</option></select>
<svelte:boundary onerror={(e, r) => (reset = r)}><p>{check()}</p></svelte:boundary>
`,
			'Empty.svelte': '<p>empty</p>\n'
		},
		test: `	test({ target, instance, document, assert, flushSync }) {
		target.querySelector('button').click();
		const span = document.body.appendChild(document.createElement('span'));
		instance.all(span);
		flushSync();
		span.remove();
		assert.equal(target.querySelector('p').textContent, 'ok');
	}`
	},
	{
		name: 'derived',
		description: 'reads of a derived whose owner was destroyed, before and after a write to its dependency',
		uses: ['inert-unwritten', 'inert'],
		modes: ['client'],
		isolate: true,
		files: {
			'main.svelte.js': `let n = $state(1);

export function all() {
	let read;
	const destroy = $effect.root(() => {
		const d = $derived(n * 2);
		read = () => d;
		read();
	});
	destroy();
	const before = read();
	n = 2;
	return [before, read()];
}
`
		},
		test: `	test({ module, assert }) {
		assert.deepEqual(module.all(), [2, 2]);
	}`
	},
	{
		name: 'derived-aborted',
		description: 'a read of a derived whose owner was destroyed, after a disconnection that aborted its signal, without a write',
		uses: ['inert-aborted'],
		modes: ['client'],
		isolate: true,
		files: {
			'main.svelte.js': `import { getAbortSignal, flushSync } from 'svelte';

let n = $state(1);

export function all() {
	let read;
	let signal;
	const destroyOwner = $effect.root(() => {
		const d = $derived.by(() => {
			signal = getAbortSignal();
			return n * 2;
		});
		read = () => d;
	});
	const destroyReader = $effect.root(() => {
		$effect(() => {
			read();
		});
	});
	flushSync();
	destroyOwner();
	const before = signal.aborted;
	destroyReader();
	return [before, signal.aborted, read()];
}
`
		},
		test: `	test({ module, assert }) {
		assert.deepEqual(module.all(), [false, true, 2]);
	}`
	},
	{
		name: 'async',
		description: 'a read of state after an await in a function that an async expression calls',
		uses: ['loss'],
		modes: ['client'],
		co: { experimental: { async: true } },
		files: {
			'main.svelte': `<script>
	let a = $state(1);
	let b = $state(10);

	async function f() {
		a;
		await 1;
		return b;
	}
</script>

<button onclick={() => (a++, b++)}>+</button>
<p>{await f()}</p>
`
		},
		test: `	async test({ target, assert, tick }) {
		for (let i = 0; i < 5; i++) await tick();
		assert.equal(target.querySelector('p').textContent, '10');
	}`
	},
	{
		name: 'legacy-run',
		description: 'a run of the function of run that writes the state that it read',
		uses: ['legacy-run'],
		modes: ['client'],
		files: {
			'main.svelte': `<script>
	import { run } from 'svelte/legacy';

	let count = $state(0);
	run(() => {
		if (count % 2 === 1) count += 1;
	});
</script>

<button onclick={() => count++}>{count}</button>
`
		},
		test: `	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.equal(button.textContent, '2');
	}`
	}
];

/** The components of the hydration tests export the API, so that the test hydrates them once more. */
const API = `	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { value = 'a' } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
`;
/** @param {string} html @param {string} props @param {string} after */
const again = (html, props, after) => `	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = ${html};
		document.body.appendChild(d);
		const exports = hydrate(Self, { target: d, props: ${props} });
		flushSync();
		${after}
		await unmount(exports);
		d.remove();
	}`;
groups.push(
	{
		name: 'hydration',
		description: 'an img with another src and an {@html} tag with another value than on the server (hydrate only: hydrates with other props than the server render)',
		uses: ['hydration'],
		modes: ['hydrate'],
		files: { 'main.svelte': `<script>\n${API}</script>\n\n<img alt="" src="/{value}.png" title={value} />\n<p>{@html value}</p>\n` },
		test: again('target.innerHTML', "{ value: 'b' }", "assert.equal(d.querySelector('img').getAttribute('src'), '/a.png');\n\t\tassert.equal(d.querySelector('p').textContent, 'a');")
	},
	{
		name: 'hydration-empty',
		description: 'an img with another src than on the server, and an {@html} tag that is empty on both sides (hydrate only: hydrates with other props than the server render)',
		uses: ['hydration-empty'],
		modes: ['hydrate'],
		files: { 'main.svelte': `<script>\n${API}	const empty = () => '';\n</script>\n\n<img alt="" src="/{value}.png" />\n<p>{@html empty()}</p>\n` },
		test: again('target.innerHTML', "{ value: 'b' }", "assert.equal(d.querySelector('img').getAttribute('src'), '/a.png');\n\t\tassert.equal(d.querySelector('p').textContent, '');")
	},
	{
		name: 'mismatch',
		description: 'a node that the component does not have, before the end of the server output (hydrate only: a crafted target)',
		uses: ['mismatch'],
		modes: ['hydrate'],
		files: { 'main.svelte': `<script>\n${API}</script>\n\n<p>{value}</p>\n` },
		test: again("target.innerHTML.replace('</p>', '</p>tail')", '{}', "assert.equal(d.textContent, 'a');")
	},
	{
		name: 'hydratable',
		description: 'a hydration without the transferred value of hydratable: a warning in production mode, a runtime error in development mode (hydrate only: the harness does not run the script of the head)',
		uses: ['missing'],
		modes: ['hydrate'],
		co: { experimental: { async: true } },
		files: { 'main.svelte': `<script>\n	import { hydratable } from 'svelte';\n\n	const v = hydratable('k', () => 1);\n</script>\n\n<p>{v}</p>\n` },
		error: { dev: 'hydratable_missing_but_required' }
	},
	{
		name: 'server',
		description: 'a hydratable promise that has not settled when the content is ready (server only: the warning belongs to server rendering)',
		uses: ['unresolved'],
		modes: ['server'],
		co: { experimental: { async: true } },
		files: { 'main.svelte': `<script>\n	import { hydratable } from 'svelte';\n\n	hydratable('late', () => new Promise((f) => setTimeout(() => f(1), 10)));\n</script>\n\n<p>x</p>\n` }
	},
	{
		name: 'server-void',
		description: 'svelte:element with the tags of a void element, with and without content, and of another element (server only)',
		uses: ['void', 'void-empty', 'void-other'],
		modes: ['server'],
		files: { 'main.svelte': `<script>\n	let br = 'br';\n	let b = 'b';\n</script>\n\n<svelte:element this={br}>x</svelte:element>\n<svelte:element this={br}></svelte:element>\n<svelte:element this={b}>x</svelte:element>\n` }
	},
	{
		name: 'error-client',
		description: 'a runtime error of the client runtime: duplicate keys (client only)',
		uses: [],
		modes: ['client'],
		files: { 'main.svelte': `<script>\n	let l = $state([1, 1]);\n</script>\n\n{#each l as x (x)}<p>{x}</p>{/each}\n` },
		error: { dev: 'each_key_duplicate', prod: 'each_key_duplicate' }
	},
	{
		name: 'error-shared',
		description: 'a runtime error of the code that the client and the server share: a context that is missing',
		uses: [],
		modes: ['client', 'server'],
		files: { 'main.svelte': `<script>\n	import { createContext } from 'svelte';\n\n	const [get] = createContext();\n	get();\n</script>\n` },
		error: { dev: 'missing_context', prod: 'missing_context' }
	},
	{
		name: 'error-server',
		description: 'a runtime error of the server runtime: an invalid tag name (server only)',
		uses: [],
		modes: ['server'],
		files: { 'main.svelte': `<script>\n	let tag = 'a b';\n</script>\n\n<svelte:element this={tag} />\n` },
		error: { dev: 'dynamic_element_invalid_tag', prod: 'dynamic_element_invalid_tag' }
	}
);

// ---- the files ---------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
const used = new Set(['waterfall']);
let tests = 0;
for (const g of groups) {
	for (const mode of /** @type {const} */ (['dev', 'prod'])) {
		const expected = g.uses.flatMap((name) => {
			const s = scenarios.get(name);
			if (!s) throw new Error(`no scenario ${name}`);
			used.add(name);
			return s[mode];
		});
		const error = g.error?.[mode];
		if (error && !model.errors.some((/** @type {any} */ e) => e.code === error && [...e.dev, ...e.prod].every((c) => c === error))) throw new Error(`no error ${error}`);
		const spec = [...(error ? ERROR : []), ...(g.uses.length ? [...WARNING, ...(mode === 'dev' ? DEV : PROD)] : [])];
		const lines = [
			`	spec: ${JSON.stringify(spec)},`,
			`	description: ${JSON.stringify(`${mode === 'dev' ? 'Development' : 'Production'} mode, the runtime warnings and errors of: ${g.description} (generated from the Lean model)`)},`,
			`	kind: 'runtime',`,
			`	modes: ${JSON.stringify(g.modes)},`,
			// whole multisets of warnings, also of codes that the document does not define
			`	level: 'reference',`,
			`	compileOptions: ${JSON.stringify({ dev: mode === 'dev', ...g.co })},`,
			...(g.isolate ? ['	isolate: true,'] : []),
			// by mode: the harness does not check a plain list in the mode `server`
			`	runtimeWarnings: ${JSON.stringify(Object.fromEntries(g.modes.map((m) => [m, expected])))}${error || g.test ? ',' : ''}`,
			...(error ? [`	runtimeError: ${JSON.stringify(error)}${g.test ? ',' : ''}`] : []),
			...(g.test ? [g.test] : [])
		];
		const dir = `${g.name}-${mode}`;
		tests++;
		for (const [f, text] of Object.entries(g.files)) files.set(`${dir}/${f}`, text);
		files.set(
			`${dir}/test.js`,
			`// Generated by tools/lean-packages/00-front-09.js from the Lean models of the runtime warnings
// (formal/lean/SvelteStatic/Pkg00Front09Scenarios.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
${lines.join('\n')}
});
`
		);
	}
}
const unused = [...scenarios.keys()].filter((n) => !used.has(n));
if (unused.length) throw new Error(`no test for the scenarios ${unused.join(', ')}`);

/** @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? list(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = list(OUT).map((f) => path.relative(OUT, f).split(path.sep).join('/'));
const extra = present.filter((f) => !files.has(f));
if (check) {
	const bad = [...extra.map((f) => `${f}: extra`)];
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) bad.push(`${f}: missing`);
		else if (fs.readFileSync(p, 'utf8') !== text) bad.push(`${f}: different`);
	}
	if (bad.length) {
		console.error(bad.join('\n'));
		process.exit(1);
	}
} else {
	for (const f of extra) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
}
console.log(`90-formal-pkg-${KEY}: ${tests} tests`);
