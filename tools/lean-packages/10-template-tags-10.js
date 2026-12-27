#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-10) for snippets created with
 * `createRawSnippet` from the Lean model `svelte-model raw-snippets`
 * (formal/lean/SvelteSSR/Pkg10TemplateTags10*.lean), whose definitions the theorems of the package are
 * about: the inserted element and its place, the getters, the calls of `render`, `setup` and the functions
 * that it returns, the effects of `setup`, the unmount, the runtime warning, the server output and the hydration.
 *
 * Every expected value is one of the model. The code of each raw snippet logs what is called, in order:
 *
 *   call N                      the function passed to createRawSnippet, with N arguments
 *   render                      `render`
 *   setup HTML NEXT POS VALUE   `setup`: the outerHTML of the element, whether a node follows it, and its
 *                               position among the elements that the target had before the mount (-1: none),
 *                               so that a hydration that creates an element differs from one that adopts it
 *   run VALUE, halt VALUE       an effect that `setup` created, and its teardown
 *   stop VALUE                  the function that `setup` returned
 *
 * and each click checks the HTML, the log, and which elements of the target existed before it (`kept`: their
 * former positions, -1 for a new element).
 *
 * Known defects of the reference (sec-annex-f-raw-snippet-effect, sec-annex-f-raw-snippet-empty) are left to
 * their own tests, and the one that this suite found (sec-annex-f-raw-snippet-item) to the test setup-item: here a raw snippet with effects that a click destroys is also rendered by a click, and no
 * HTML is empty.
 *
 * The abstract syntax of the template is that of `svelte/compiler` `parse`: only the parser is taken from
 * the reference.
 *
 *   node tools/lean-packages/10-template-tags-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-10-template-tags-10';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const q = (/** @type {any} */ v) => JSON.stringify(v);

/** @typedef {{ say: string, text?: string, stop?: string }} Fx */
/** @typedef {Fx & { effects?: Fx[] }} Setup */
/** `none` is the source of a property `setup` that is undefined or null.
 *  @typedef {{ name: string, params?: string[], init?: [string, string], html: string, setup?: Setup, none?: string }} Raw */
/** `unmount`: the component is mounted and unmounted by the component of the test.
 *  @typedef {{ name: string, spec: string[], description: string, dev?: boolean, modes?: string[], state?: Record<string, string>, raws: Raw[], template: string, clicks?: number[], unmount?: boolean }} Case */

const S = {
	render: 'snippet.raw.render',
	getters: 'snippet.raw.getters',
	setup: 'snippet.raw.setup',
	teardown: 'snippet.raw.teardown',
	once: 'snippet.raw.not-reactive',
	single: 'snippet.raw.single-element',
	server: 'snippet.raw.server',
	hydrate: 'snippet.raw.hydrate'
};
/** @param {string} s @param {string} [label] */
const button = (s, label = 'x') => `<button onclick={() => { ${s} }}>${label}</button>`;

/** @type {Case[]} */
const cases = [
	{
		name: 'place', spec: [S.render, S.setup, S.server, S.hydrate, S.getters],
		description: 'the element of the trimmed HTML is at the position of the render tag, among siblings, in blocks and in snippet bodies, and setup gets it there; hydration adopts each one',
		state: { a: "'1'", xs: '[1, 2]' },
		raws: [{ name: 'raw', params: ['p'], html: "' <i title=\"t' + p() + '\">' + p() + '</i>  '", setup: { say: 'p()' } }],
		template: `{#snippet body(q)}<u>{@render raw(q + '!')}</u>{@render raw(q)}{/snippet}
<p>x{@render raw(a)}y</p><p>{@render raw('f')}<b>m</b>{@render raw('l')}</p>{@render raw('r')}{@render raw('s')}<hr />
{#if a}<p>{@render raw('if')}</p>{:else}{@render raw('else')}{/if}{#each xs as x}{@render raw(x)}<br />{/each}{@render body('b')}${button("a = ''")}${button('xs = [1, 2, 3]')}`,
		clicks: [0, 1]
	},
	{
		name: 'getter-count', spec: [S.getters, S.server],
		description: 'one function per argument of the render tag: a parameter without an argument is undefined, and more arguments are passed too',
		state: { n: '1' },
		raws: [{ name: 'raw', params: ['a', 'b'], html: "'<i>' + (a === undefined) + (b === undefined) + '</i>'" }],
		template: `{@render raw()}{@render raw(n)}{@render raw(n, undefined)}{@render raw(1, 2, 3)}`
	},
	{
		name: 'getter-values', spec: [S.getters, S.once, S.setup],
		description: 'a getter returns the current value of its argument, whose scope is that of the render tag; an effect runs again when what its getters read changes, and only then',
		state: { o: '{ x: 1 }', k: '2', other: "'o'" },
		raws: [{
			name: 'raw', params: ['a', 'b'], html: "'<i>' + a() + '/' + b() + '</i>'",
			setup: { say: "a() + '/' + b()", effects: [
				{ say: "'a' + a()", text: "a() + '|' + b()", stop: "'a' + a()" },
				{ say: "'b' + b()" }
			] }
		}],
		template: `{#snippet body(q)}{@render raw(q, 'in body')}{/snippet}
{@render raw(o.x + k, k)}{@render raw(o.x, other)}{#each ['e'] as k}{@render raw(k, o.x)}{/each}{@render body(k)}${button('k += 1')}${button('o = { x: 7 }')}${button("other = 'p'")}`,
		clicks: [0, 1, 2]
	},
	{
		name: 'not-reactive', spec: [S.once, S.getters],
		description: 'render, the function itself and setup read the arguments, and nothing is called again and no element is replaced when the arguments change',
		state: { n: '1' },
		raws: [
			{ name: 'raw', params: ['p'], init: ['first', 'p()'], html: "'<i>' + first + p() + '</i>'", setup: { say: 'first + p()', stop: 'p()' } },
			{ name: 'plain', params: ['p'], html: "'<b>' + p() + '</b>'" }
		],
		template: `{n}{@render raw(n)}{#if n}<p>{n}{@render plain(n)}</p>{/if}{#each [n] as x}{@render raw(x)}{/each}{@render (n > 0 ? plain : raw)(n)}${button('n += 1')}`,
		clicks: [0, 0]
	},
	{
		name: 'setup', spec: [S.setup, S.hydrate, S.server],
		description: 'setup is called once for each render, after the insertion, also inside a branch that is being created, and what it does to the element stays; a setup that is undefined or null is not called',
		state: { on: 'false' },
		raws: [
			{ name: 'edits', params: ['p'], html: "'<i>server</i>'", setup: { say: 'p()', text: "'set ' + p()" } },
			{ name: 'undef', params: [], html: "'<b>u</b>'", none: 'undefined' },
			{ name: 'nul', params: [], html: "'<b>n</b>'", none: 'null' }
		],
		template: `{@render edits(1)}{@render undef()}{@render nul()}{#if on}<div>{@render edits(2)}<p>{@render edits(3)}</p>{@render nul()}</div>{/if}${button('on = !on')}`,
		clicks: [0, 0, 0]
	},
	{
		name: 'teardown', spec: [S.teardown, S.setup],
		description: 'the destruction of a rendered raw snippet stops its effects and calls the function that setup returned, once, and touches no other render; a new render starts anew',
		state: { on: 'false', n: '1' },
		raws: [{
			name: 'raw', params: ['p'], html: "'<i>' + p() + '</i>'",
			setup: { say: 'p()', stop: "'of ' + p()", effects: [{ say: 'p()', stop: 'p()' }] }
		}],
		template: `{@render raw('kept')}{#if on}<div>{@render raw(n)}</div>{@render raw('two')}{/if}${button('on = !on')}${button('n += 1')}`,
		clicks: [0, 1, 0, 1, 0]
	},
	{
		name: 'teardown-each', spec: [S.teardown, S.once],
		description: 'removed items of an each block call the functions of their raw snippets; the elements of the other items stay',
		state: { xs: "['a', 'b', 'c']" },
		raws: [{ name: 'raw', params: ['p'], html: "'<i>' + p() + '</i>'", setup: { say: 'p()', stop: 'p()' } }],
		template: `<ul>{#each xs as x, i}<li>{@render raw(x + i)}</li>{/each}</ul>${button("xs = ['z']")}${button("xs = ['z', 'y']")}`,
		clicks: [0, 1]
	},
	{
		name: 'teardown-unmount', spec: [S.teardown, S.setup], modes: ['client'], unmount: true,
		description: 'unmounting the component stops the effects of every raw snippet that is rendered and calls the function that setup returned, once; one that was destroyed before gets no second call',
		state: { on: 'false', xs: "['a', 'b']" },
		raws: [
			{ name: 'plain', params: ['p'], html: "'<i>' + p() + '</i>'", setup: { say: 'p()', stop: "'of ' + p()" } },
			{ name: 'live', params: ['p'], html: "'<b>' + p() + '</b>'", setup: { say: 'p()', stop: "'of ' + p()", effects: [{ say: 'p()', stop: 'p()' }] } }
		],
		template: `{@render plain('top')}{#if on}<div>{@render live(xs[0])}</div>{@render live('two')}{/if}{#each xs as x}<p>{@render plain(x)}</p>{/each}${button('on = !on')}${button("xs = ['z']")}`,
		clicks: [0, 1, 0, 0]
	},
	{
		// the reference fails: sec-annex-f-raw-snippet-item
		name: 'setup-item', spec: [S.setup],
		description: 'in an item that is added to an each block and has no other content, setup gets the element after its insertion, too',
		state: { xs: '[1]' },
		raws: [{ name: 'raw', params: ['p'], html: "'<i>' + p() + '</i>'", setup: { say: 'p()' } }],
		template: `<p>{#each xs as x}{@render raw(x)}{/each}</p>${button('xs = [1, 2]')}`,
		clicks: [0]
	},
	{
		name: 'callee', spec: [S.teardown, S.render, S.once],
		description: 'when the callee becomes another snippet, or nullish, the raw snippet is destroyed after the creation of the new content and before the effects of the new content run; while it evaluates to the same one, nothing is called',
		state: { n: '1' },
		raws: [
			{ name: 'a', params: ['p'], html: "'<i>a' + p() + '</i>'", setup: { say: 'p()', stop: "'a'" } },
			{ name: 'b', params: ['p'], html: "'<b>b' + p() + '</b>'", setup: { say: 'p()', stop: "'b'", effects: [{ say: 'p()', stop: "'b'" }] } }
		],
		template: `{#snippet c(p)}<u>{p}</u>{/snippet}
{@render (n < 3 ? a : n < 4 ? b : n < 5 ? undefined : n < 6 ? c : a)?.(n)}${button('n += 1')}`,
		clicks: [0, 0, 0, 0, 0]
	},
	{
		name: 'single-element-dev', spec: [S.single, S.render], dev: true, modes: ['client'],
		description: 'in development mode, HTML with something after the element warns once for each render, and only the first node is inserted; one element, with white space around it, does not warn',
		state: { on: 'false' },
		raws: [
			{ name: 'two', html: "'<b>1</b><i>2</i>'", setup: { say: "''" } },
			{ name: 'tail', html: "' <b>1</b> tail'" },
			{ name: 'comment', html: "'<b>1</b><!-- c -->'" },
			{ name: 'one', html: "'\\n<b>1<i>2</i> 3</b> '" }
		],
		template: `<p>{@render two()}</p><p>{@render tail()}</p><p>{@render comment()}</p><p>{@render one()}</p>`
	},
	{
		name: 'single-element-later-dev', spec: [S.single, S.hydrate], dev: true,
		description: 'in development mode, hydration of single elements does not warn, and a later render of two elements does',
		state: { on: 'false' },
		raws: [
			{ name: 'two', html: "'<b>1</b><i>2</i>'" },
			{ name: 'one', params: ['p'], html: "' <b>' + p() + '</b> '", setup: { say: 'p()' } }
		],
		template: `{@render one('x')}{#if on}{@render two()}{:else}{@render one('y')}{/if}${button('on = !on')}`,
		clicks: [0, 0, 0]
	},
	{
		name: 'single-element-prod', spec: [S.single, S.render], modes: ['client'],
		description: 'outside development mode the first node is inserted without a warning',
		raws: [{ name: 'two', html: "'<b>1</b><i>2</i>'", setup: { say: "''" } }, { name: 'text', html: "' lead<b>1</b>'" }],
		template: `<p>{@render two()}</p><p>{@render text()}</p>`
	},
	{
		name: 'first-node-dev', spec: [S.single, S.render], dev: true, modes: ['client'],
		description: 'in development mode, HTML whose first node is a text or a comment warns, and only this node is inserted, not the element after it',
		raws: [
			{ name: 'text', html: "' only text '" },
			{ name: 'lead', html: "'lead <b>1</b>'" },
			{ name: 'comment', html: "'<!-- c --><b>1</b>'" }
		],
		template: `<p>[{@render text()}]</p><p>[{@render lead()}]</p><p>[{@render comment()}]</p>`
	},
	{
		name: 'server-verbatim', spec: [S.server], modes: ['server'],
		description: 'the server outputs the whole trimmed String, with several nodes, verbatim',
		state: { n: "'<&'" },
		raws: [{ name: 'raw', params: ['p'], html: "'\\n\\t <b>' + p() + '&amp;</b> mid <i a=\"1\"></i>tail \\n'", setup: { say: 'p()', stop: "''" } }],
		template: `<p>[{@render raw('v')}]</p>{#each [1, 2] as x}{@render raw(x)}{/each}`
	},
	{
		name: 'hydrate-nested', spec: [S.hydrate, S.setup],
		description: 'the adopted elements keep their attributes and content, wherever the render tag is, and the clicks after the hydration update them',
		state: { n: '1' },
		raws: [
			{ name: 'deep', params: ['p'], html: "'<section class=\"c' + p() + '\"><b>' + p() + '</b> t<i>i</i></section>'", setup: { say: "'deep' + p()" } },
			{ name: 'live', params: ['p'], html: "'<em>' + p() + '</em>'", setup: { say: "'live' + p()", effects: [{ say: 'p()', text: "'n' + p()" }] } }
		],
		template: `<div>{@render deep('a')}<p>t{@render live(n)}</p></div>{#if n}{#each [1, 2] as x}{@render deep(x)}{@render live(x)}{/each}{/if}{@render deep('z')}`
	}
];

// ---- the source ----------------------------------------------------------------------------------
/** @param {Fx} s @param {string} what @param {string} head @param {string} [extra] */
const fxOf = (s, what, head, extra = '') => {
	const out = [head];
	if (s.text) out.push(`el.textContent = ${s.text};`);
	if (extra) out.push(extra);
	if (s.stop) out.push(`const end = ${s.stop};`, `return () => console.log('${what} ' + end);`);
	return out;
};
const rawSource = (/** @type {Raw} */ r) => {
	const lines = [`const ${r.name} = createRawSnippet((...args) => {`, `\tconsole.log('call ' + args.length);`];
	if (r.params?.length) lines.push(`\tconst [${r.params.join(', ')}] = args;`);
	if (r.init) lines.push(`\tconst ${r.init[0]} = ${r.init[1]};`);
	lines.push(`\treturn {`, `\t\trender: () => {`, `\t\t\tconsole.log('render');`, `\t\t\treturn ${r.html};`, `\t\t}${r.setup || r.none ? ',' : ''}`);
	if (r.none) lines.push(`\t\tsetup: ${r.none}`);
	if (r.setup) {
		const s = r.setup;
		const effects = (s.effects ?? []).map((e) => `$effect(() => {\n${fxOf(e, 'halt', `console.log('run ' + (${e.say}));`).map((l) => `\t\t\t\t\t${l}\n`).join('')}\t\t\t\t});`);
		lines.push(`\t\tsetup: (el) => {`);
		for (const l of fxOf(s, 'stop', `inserted(el, ${s.say});`, effects.join('\n\t\t\t\t'))) lines.push(`\t\t\t\t${l}`.replace(/^\t/, ''));
		lines.push(`\t\t}`);
	}
	lines.push(`\t};`, `});`);
	return lines.map((l) => `\t${l}\n`).join('');
};
const sourceOf = (/** @type {Case} */ c) =>
	`<script>\n\timport { createRawSnippet } from 'svelte';\n` +
	(c.raws.some((r) => r.setup)
		? `\tconst before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];\n` +
			`\tconst inserted = (el, v) =>\n\t\tconsole.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);\n`
		: '') +
	Object.entries(c.state ?? {}).map(([n, e]) => `\tlet ${n} = $state(${e});\n`).join('') +
	c.raws.map(rawSource).join('') +
	`</script>\n\n${c.template}\n`;

/** The entry of a test with `unmount`. */
const WRAPPER = `<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	let host;
	let inner;
	export const start = () => {
		inner = mount(Inner, { target: host });
	};
	export const stop = () => unmount(inner);
</script>

<div bind:this={host}></div>
`;

// ---- the model -----------------------------------------------------------------------------------
const inputs = cases.map((c) => ({
	dev: c.dev ?? false,
	fragment: convert(sourceOf(c), { filename: 'main.svelte', runes: true }).component.fragment,
	state: Object.entries(c.state ?? {}),
	raws: c.raws.map(({ none, setup, ...r }) => ({ params: [], ...r, setup: setup && { effects: [], ...setup } })),
	clicks: c.clicks ?? []
}));
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['raw-snippets'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = outs[k];
	const modes = c.modes ?? ['client', 'server', 'hydrate'];
	if (r.error || r.server.error) throw new Error(`${c.name}: ${q(r)}`);
	for (const m of ['client', 'hydrate']) {
		if (!modes.includes(m)) continue;
		for (const s of r[m].steps) if (s.error) throw new Error(`${c.name} [${m}]: ${s.error}`);
	}
	const warns = (/** @type {string} */ m) => Array(r[m].warns).fill('invalid_raw_snippet_render');
	/** The source of the value of the model for the mode in which the test runs. @param {(m: any) => any} f */
	const by = (f) => {
		const [a, b] = [f(r.client), f(r.hydrate)];
		if (!modes.includes('hydrate') || q(a) === q(b)) return q(a);
		return `mode === 'hydrate' ? ${q(b)} : ${q(a)}`;
	};
	const fields = [];
	if (c.modes) fields.push(`modes: ${q(c.modes)}`);
	fields.push(`compileOptions: ${c.dev ? '{ runes: true, dev: true }' : '{ runes: true }'}`);
	if (modes.includes('client')) {
		if (modes.includes('hydrate') && r.client.steps[0].html !== r.hydrate.steps[0].html) throw new Error(`${c.name}: the HTML of the modes differs`);
		fields.push(`html: ${q(c.unmount ? '<div></div>' : r.client.steps[0].html)}`);
		const [a, b] = [warns('client'), modes.includes('hydrate') ? warns('hydrate') : []];
		if (a.length + b.length) fields.push(`runtimeWarnings: ${modes.includes('hydrate') ? q({ client: a, hydrate: b }) : q(a)}`);
	}
	if (modes.includes('server')) {
		fields.push(`ssrHtml: ${q(r.server.html)}`);
		fields.push(`testServer({ assert, logs }) {\n\t\tassert.deepEqual(logs, ${q(r.server.log)});\n\t}`);
	}
	if (modes.includes('client')) {
		const body = [`assert.deepEqual(logs.splice(0), ${by((m) => m.steps[0].log)});`];
		const clicks = c.clicks ?? [];
		if (c.unmount) {
			body.unshift(
				`const root = target.firstElementChild;`,
				`instance.start();`,
				`flushSync();`,
				`assert.htmlEqual(root.innerHTML, ${q(r.client.steps[0].html)});`
			);
		}
		const root = c.unmount ? 'root' : 'target';
		if (clicks.length) {
			body.push(
				`const all = () => [...${root}.querySelectorAll('*')];`,
				`const click = (n, html, kept, log) => {`,
				`\tconst before = all();`,
				`\tflushSync(() => ${root}.querySelectorAll('button')[n].click());`,
				`\tassert.htmlEqual(${root}.innerHTML, html);`,
				`\tassert.deepEqual(all().map((e) => before.indexOf(e)), kept);`,
				`\tassert.deepEqual(logs.splice(0), log);`,
				`};`
			);
			clicks.forEach((n, i) => {
				const kept = by((m) => m.steps[i + 1].ids.map((/** @type {number} */ id) => m.steps[i].ids.indexOf(id)));
				body.push(`click(${n}, ${by((m) => m.steps[i + 1].html)}, ${kept}, ${by((m) => m.steps[i + 1].log)});`);
			});
		}
		if (c.unmount) {
			body.push(`await instance.stop();`, `assert.equal(root.innerHTML, '');`, `assert.deepEqual(logs.splice(0), ${q(r.client.unmount)});`);
		}
		const text = body.join('\n');
		const args = ['assert', ...(clicks.length ? ['target', 'flushSync'] : []), ...(c.unmount ? ['instance'] : []), 'logs', ...(text.includes('mode ===') ? ['mode'] : [])];
		fields.push(`${c.unmount ? 'async ' : ''}test({ ${args.join(', ')} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}`);
	}
	files.set(`${c.name}/${c.unmount ? 'Inner' : 'main'}.svelte`, sourceOf(c));
	if (c.unmount) files.set(`${c.name}/main.svelte`, WRAPPER);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/10-template-tags-10.js from the Lean model \`raw-snippets\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${q(c.spec)},\n` +
			`\tdescription: ${q(`${c.description[0].toUpperCase()}${c.description.slice(1)} (generated from the Lean model)`)},\n\tkind: 'runtime',\n` +
			fields.map((f) => `\t${f}`).join(',\n') +
			`\n});\n`
	);
});

// ---- the files -----------------------------------------------------------------------------------
if (check) {
	const present = new Set(
		fs.existsSync(OUT)
			? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
			: []
	);
	/** @type {string[]} */
	const problems = [];
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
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
	console.log(`${KEY}: ${cases.length} tests`);
}
