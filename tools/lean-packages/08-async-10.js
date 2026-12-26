#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-10) for the hydration of async content, from the Lean
 * model of the package 08-async-10 (Annex D.7). The command `pkg-08-async-10` (SvelteSSR/Pkg08Async10Command.lean) hydrates a
 * template over the browser's nodes for its awaited server output, runs a microtask, and settles the async expressions of the client one
 * after another. It gives the document after each step and which of its elements and Text nodes were there before hydration.
 *
 * - resolved-*: async expressions in texts, attributes, blocks, const tags and scripts, without `pending` snippets: every node is kept;
 * - pending-*: boundaries with a `pending` snippet: the snippet is hydrated, and the content replaces it when its async work has settled;
 * - mixed-*: pseudorandom templates with all of these.
 *
 * Each test hydrates the same output once for each of several orders of settlement. The inputs avoid a defect of the reference that Annex F
 * lists: components with custom properties that wait for async work (sec-annex-f-css-props-async-hydrate).
 * `resolved-html` is not compiled in development mode: the reference then generates a server module for an async `svelte:element` that does not parse.
 *
 *   node tools/lean-packages/08-async-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-08-async-10');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} file name in OUT -> content */
const files = new Map();

/** @param {any} input */
function model(input) {
	const out = JSON.parse(execFileSync(BIN, ['pkg-08-async-10'], { input: JSON.stringify(input), encoding: 'utf8' }));
	if (typeof out.error === 'string') throw new Error(out.error);
	return out;
}

/* ---------- templates: `m` is the node of the model, `s` its source text ---------- */

/** @typedef {{ m: any[], s: string, comps?: Record<string, string> }} T */

/** A name in the source; the name of an item has `${k}`. @param {string} n */
const lit = (n) => (n.includes('${') ? `\`${n}\`` : `'${n}'`);
/** The source of an expression: the awaited value of `n`. @param {string} n */
const aw = (n) => `await q(${lit(n)})`;
/** @param {T[]} l @returns {T} */
const seq = (l) => ({ m: l.flatMap((x) => x.m), s: l.map((x) => x.s).join(''), comps: Object.assign({}, ...l.map((x) => x.comps)) });
/** An async part of a text or an attribute. @param {string} n */
const a = (n) => ({ a: n });
/** @param {any} p */
const partSrc = (p) => (typeof p === 'string' ? p : p.src !== undefined ? `{${p.src}}` : `{${aw(p.a)}}`);
/** @param {any} p */
const partM = (p) => (p.src !== undefined ? { v: p.v } : p);
/** A known value, with its source. @param {string} src @param {any} v */
const known = (src, v) => ({ src, v });
/** @param {any[]} ps @returns {T} */
const text = (...ps) => ({ m: [{ text: ps.map(partM) }], s: ps.map(partSrc).join('') });
/** @param {string} tag @param {Record<string, any[]>} attrs @param {T[]} kids @returns {T} */
const el = (tag, attrs, ...kids) => {
	const c = seq(kids);
	return {
		...c,
		m: [{ el: tag, attrs: Object.entries(attrs).map(([k, ps]) => [k, ps.map(partM)]), kids: c.m }],
		s: `<${tag}${Object.entries(attrs).map(([k, ps]) => ` ${k}="${ps.map(partSrc).join('')}"`).join('')}>${c.s}</${tag}>`
	};
};
/** `{#if await q(n)}`. @param {string} n @param {T[]} yes @param {T[]} no @returns {T} */
const iff = (n, yes, no = []) => {
	const [y, z] = [seq(yes), seq(no)];
	return { m: [{ block: a(n), cases: [[true, y.m]], else: z.m }], s: `{#if ${aw(n)}}${y.s}${no.length ? `{:else}${z.s}` : ''}{/if}`, comps: { ...y.comps, ...z.comps } };
};
/** `{#if true}`: a block whose expression is known. @param {T[]} l @returns {T} */
const always = (...l) => {
	const c = seq(l);
	return { ...c, m: [{ block: { v: true }, else: c.m }], s: `{#if true}${c.s}{/if}` };
};
/** `{#each await q(n) as k}` over the numbers `ks`. @param {string} n @param {number[]} ks @param {(k: any, name: string) => T[]} f @returns {T} */
const each = (n, ks, f) => {
	const src = seq(f(known('k', 0), '${k}'));
	return { m: [{ block: a(n), else: ks.flatMap((k) => seq(f(known('k', k), String(k))).m) }], s: `{#each ${aw(n)} as k}${src.s}{/each}`, comps: src.comps };
};
/** `{#key await q(n)}`. @param {string} n @param {T[]} l @returns {T} */
const key = (n, ...l) => {
	const c = seq(l);
	return { ...c, m: [{ block: a(n), else: c.m }], s: `{#key ${aw(n)}}${c.s}{/key}` };
};
/** `{@html await q(n)}`: a block whose content are the nodes of the HTML. @param {string} n @param {T[]} l the nodes @returns {T} */
const html = (n, ...l) => ({ m: [{ block: a(n), else: seq(l).m }], s: `{@html ${aw(n)}}` });
/** `<svelte:element this={await q(n)}>`. @param {string} n @param {string} tag the value @param {T[]} l @returns {T} */
const dynamic = (n, tag, ...l) => {
	const c = seq(l);
	return { ...c, m: [{ block: a(n), else: el(tag, {}, c).m }], s: `<svelte:element this={${aw(n)}}>${c.s}</svelte:element>` };
};
/** A const tag with an async initializer, in a block. @param {string} n @param {string} v its value @param {(x: any) => T[]} f @returns {T} */
const constant = (n, v, f) => {
	const c = seq(f(known('x', v)));
	return { ...c, m: [{ block: { v: true }, else: [{ block: a(n), else: c.m }] }], s: `{#if true}{@const x = ${aw(n)}}${c.s}{/if}` };
};
/** @param {Record<string, string>} [comps] */
const importsOf = (comps = {}) => Object.keys(comps).filter((c) => !Object.entries(comps).some(([d, s]) => d !== c && s.includes(`import ${c} `))).map((c) => `\timport ${c} from './${c}.svelte';\n`).join('');
/** A component whose script awaits. @param {string} name @param {string} n @param {string} v @param {(x: any) => T[]} f @returns {T} */
const comp = (name, n, v, f) => {
	const c = seq(f(known('x', v)));
	return {
		m: [{ block: a(n), else: c.m }],
		s: `<${name} {q} />`,
		comps: { ...c.comps, [name]: `<script>\n${importsOf(c.comps)}\tlet { q } = $props();\n\tconst x = ${aw(n)};\n</script>\n\n${c.s}\n` }
	};
};
/** A boundary with a `pending` snippet. @param {T[]} snippet @param {T[]} content @returns {T} */
const boundary = (snippet, content) => {
	const [p, c] = [seq(snippet), seq(content)];
	return { m: [{ pending: p.m, content: c.m }], s: `<svelte:boundary>${c.s}{#snippet pending()}${p.s}{/snippet}</svelte:boundary>`, comps: { ...p.comps, ...c.comps } };
};
/** A boundary without one, which is its content. @param {T[]} l @returns {T} */
const plainBoundary = (...l) => {
	const c = seq(l);
	return { ...c, s: `<svelte:boundary>${c.s}{#snippet failed()}failed{/snippet}</svelte:boundary>` };
};

/* ---------- tests ---------- */

/** @param {any} x @returns {string} */
const js = (x) => (typeof x === 'string' ? `'${x.replace(/\\/g, '\\\\').replace(/'/g, "\\'")}'`
	: Array.isArray(x) ? `[${x.map(js).join(', ')}]`
	: x === null || typeof x !== 'object' ? JSON.stringify(x)
	: `{ ${Object.entries(x).map(([k, y]) => `${/^\w+$/.test(k) ? k : js(k)}: ${js(y)}`).join(', ')} }`);

const HEADER = '// Generated by tools/lean-packages/08-async-10.js. Do not edit.\n';
const RESOLVED = 'async.hydrate.resolved';
const PENDING = 'async.hydrate.pending';

/** Choices of the run that settles next, of `n` pending ones. @type {((n: number, i: number) => number)[]} */
const PICKS = [() => 0, (n) => n - 1, (n, i) => (i * 7 + 1) % n];

/**
 * @param {string} name @param {string[]} spec @param {string} description @param {T[]} template
 * @param {Record<string, any>} values the values of the async expressions
 * @param {{ picks?: typeof PICKS, dev?: boolean }} [options]
 */
function test(name, spec, description, template, values, { picks = PICKS, dev = false } = {}) {
	const t = seq(template);
	const before = [{ el: 'nav', attrs: [], kids: [{ text: ['before'] }] }];
	const after = [{ el: 'footer', attrs: [], kids: [{ text: ['after'] }] }];
	const server = Object.fromEntries(Object.entries(values).map(([k, v]) => [k, Array.isArray(v) ? { obj: v.join(',') } : v]));
	const input = { nodes: t.m, server, before, after };
	/** @type {Map<string, any>} */
	const orders = new Map();
	let html = '';
	for (const pick of picks) {
		/** @type {string[]} */
		const settle = [];
		for (;;) {
			const m = model({ ...input, settle });
			if (m.states.some((/** @type {any} */ s) => !s.ok)) throw new Error(`${name}: the model does not hydrate`);
			const { pending } = m.states.at(-1);
			for (const p of pending) if (!(p in values)) throw new Error(`${name}: no value for ${p}`);
			html = m.server;
			if (pending.length === 0) {
				orders.set(settle.join(), { settle: [...settle], states: m.states.map((/** @type {any} */ s) => ({ html: s.html, old: s.old, pending: s.pending, quiet: s.quiet })) });
				break;
			}
			settle.push(pending[pick(pending.length, settle.length)]);
		}
	}
	const comps = t.comps ?? {};
	files.set(`${name}/Root.svelte`, `<script>\n${importsOf(comps)}\tlet { q } = $props();\n</script>\n\n${t.s}\n`);
	for (const [c, s] of Object.entries(comps)) files.set(`${name}/${c}.svelte`, s);
	files.set(`${name}/main.svelte`, `<script>
	import { render } from 'svelte/server';
	import { hydrate, unmount } from 'svelte';
	import Root from './Root.svelte';

	const values = ${js(values)};
	export const api = { hydrate, unmount, values, Root };

	// The harness renders this component on the server before it hydrates it, so the server-side instance runs
	// first and renders Root; the client-side instance skips this.
	globalThis.__pkg08_10 ??= render(Root, { props: { q: async (name) => values[name] } }).then((r) => r.body);
</script>

<p>main</p>
`);
	files.set(`${name}/test.js`, `${HEADER}import { defineTest } from '#harness';

/** For each order in which the async expressions of the client settle: what the model gives when \`hydrate\` returns, after a
 *  microtask, and after each settlement. \`old\` has for each element and Text node its number in the server output, or null
 *  for a new one; \`pending\` are the pending async expressions; \`quiet\` says that no node was added or removed so far. */
const orders = [
${[...orders.values()].map((o) => `\t{\n\t\tsettle: ${js(o.settle)},\n\t\tstates: [\n${o.states.map((/** @type {any} */ s) => `\t\t\t${js(s)}`).join(',\n')}\n\t\t]\n\t}`).join(',\n')}
];

const plain = (html) => html.replace(/<!--.*?-->/gs, '');

export default defineTest({
	spec: ${js(spec)},
	description: ${js(`${description} (hydrate only: the test puts the server output of a component into the document)`)},
	kind: 'runtime',
	compileOptions: { ${dev ? 'dev: true, ' : ''}experimental: { async: true } },
	modes: ['hydrate'],
	html: '<p>main</p>',
	runtimeWarnings: [],
	async test({ instance, assert, tick, document, window }) {
		const { hydrate, unmount, values, Root } = instance.api;
		const body = await globalThis.__pkg08_10;
		delete globalThis.__pkg08_10;
		assert.equal(plain(body), ${js(html)}, 'server output');

		for (const { settle, states } of orders) {
			const target = document.createElement('div');
			target.innerHTML = \`<nav>before</nav>\${body}<footer>after</footer>\`;
			document.body.appendChild(target);

			// elements and Text nodes with data
			const counts = (n) => n.nodeType === 1 || (n.nodeType === 3 && n.data !== '');
			const nodes = (n) => [...n.childNodes].flatMap((c) => (counts(c) ? [c, ...nodes(c)] : []));
			const old = nodes(target);
			const observer = new window.MutationObserver(() => {});
			observer.observe(target, { childList: true, subtree: true });

			const calls = [];
			const started = new Set();
			const q = (name) => new Promise((resolve) => calls.push({ name, resolve }));
			const compare = (i) => {
				const what = \`\${i === 0 ? 'when hydrate returns' : i === 1 ? 'after hydration' : \`after \${settle.slice(0, i - 1)}\`} (order \${settle})\`;
				const now = nodes(target);
				assert.equal(plain(target.innerHTML), states[i].html, what);
				assert.deepEqual(now.map((n) => (old.includes(n) ? old.indexOf(n) : null)), states[i].old, \`nodes \${what}\`);
				// the runs of a removed snippet are withdrawn: their calls stay without an answer
				if (i > 1) started.delete(settle[i - 2]);
				for (const name of states[i].pending) started.add(name);
				assert.deepEqual([...new Set(calls.map((c) => c.name))].sort(), [...started].sort(), \`pending \${what}\`);
				for (const r of observer.takeRecords()) {
					if (states[i].quiet) assert.deepEqual([...r.addedNodes, ...r.removedNodes].filter(counts), [], \`no node is added or removed \${what}\`);
				}
			};
			const wait = async () => {
				for (let i = 0; i < 4; i++) await tick();
			};

			const app = hydrate(Root, { target, props: { q }, recover: false });
			compare(0);
			await wait();
			compare(1);
			for (const [i, name] of settle.entries()) {
				for (const c of calls.filter((c) => c.name === name)) {
					calls.splice(calls.indexOf(c), 1);
					c.resolve(values[name]);
				}
				await wait();
				compare(i + 2);
			}

			observer.disconnect();
			await unmount(app);
			target.remove();
		}
	}
});
`);
}

/* ---------- async.hydrate.resolved ---------- */

test('resolved-elements', [RESOLVED], 'Elements and texts whose attributes and data have async expressions are the server-rendered ones while the expressions are pending and after they settle, in several orders',
	[el('div', { title: ['t ', a('t')], id: ['fixed'] }, text('a ', a('x'), ' b ', a('y')), el('b', {}, text(a('z'))), text(' end ', a('x')))],
	{ t: 'T', x: 'X', y: 2, z: true }, { dev: true });
test('resolved-empty', [RESOLVED], 'An async expression with the value null or an empty string has no server-rendered Text node: only an empty Text node is added, at its place, and the nodes around it are kept',
	[el('b', {}, text(a('n'))), text(a('e')), el('i', {}, text(a('e'))), iff('c', [text(a('n')), el('u', {}, text(a('x')))]), text(a('n'))],
	{ n: null, e: '', c: true, x: 'X' });
test('resolved-blocks', [RESOLVED], 'The branch of an if block, the items of an each block and the content of a key block whose expression is async are the server-rendered nodes: they stay while the expression is pending, and blocks next to each other claim their own nodes in any order',
	[iff('yes', [el('b', {}, text('one'))], [el('i', {}, text('no'))]), iff('no', [el('b', {}, text('yes'))], [el('i', {}, text('two')), el('i', {}, text('three'))]),
		each('l', [1, 2, 3], (k) => [el('span', { title: [k] }, text('item ', k))]), key('k', el('u', {}, text('key'))), iff('no', [text('nothing')]), each('l0', [], (k) => [text(k)]), text('end')],
	{ yes: true, no: false, l: [1, 2, 3], l0: [], k: 1 });
test('resolved-nested', [RESOLVED], 'Async expressions in the content of an async block start when that content is hydrated, and what they give is hydrated at its place in the server output, however deep it is nested',
	[el('div', {}, iff('a', [text('a '), iff('b', [el('b', { title: [a('t')] }, iff('c', [text(a('x'))]))]), each('l', [1, 2], (_, k) => [el('i', {}, text(a(`item${k}`))), iff(`if${k}`, [el('u', {}, text(a('x')))])])]), text(' z')), plainBoundary(iff('b', [el('s', {}, text(a('t')))]))],
	{ a: true, b: true, c: true, t: 'T', x: 'X', l: [1, 2], item1: 'I1', item2: 'I2', if1: true, if2: false });
test('resolved-scripts', [RESOLVED], 'The content after a const tag with an async initializer and the content of components whose script awaits are hydrated over the server-rendered nodes when the value is there',
	[constant('c', 'C', (x) => [el('b', {}, text(x)), text(' ', x, a('t'))]), comp('Child', 's', 'S', (x) => [el('i', { title: [x] }, text(x, ' ', a('t'))), always(el('u', {}, text(x))), comp('Leaf', 'd', 'D', (y) => [text(y), el('s', {}, text(y))])]), el('b', {}, text(a('t')))],
	{ c: 'C', t: 'T', s: 'S', d: 'D' }, { dev: true });

test('resolved-html', [RESOLVED], 'The nodes of an async html tag and the element of a svelte:element with an async tag name are the server-rendered ones, and texts and attributes with characters that HTML escapes are neither changed nor replaced',
	[el('p', { title: [a('t')] }, text(a('t'))), html('h', el('b', {}, text('one ', 'two')), text(' tail')), dynamic('d', 'section', el('i', {}, text(a('x'))), html('h2', el('u', {}, text('deep')))), text(a('x'))],
	{ t: '<a & "b"', h: '<b>one two</b> tail', d: 'section', x: 'X', h2: '<u>deep</u>' });

/* ---------- async.hydrate.pending ---------- */

test('pending-simple', [PENDING, RESOLVED], 'Hydration keeps the server-rendered nodes of a pending snippet until all async expressions of the content have settled; then new nodes with the content replace them, and the nodes before and after the boundary are kept',
	[el('b', {}, text(a('o'))), boundary([el('i', {}, text('wait')), text(' ...')], [el('u', { title: [a('t')] }, text(a('x'))), text(' ', a('y'))]), el('b', {}, text('after'))],
	{ o: 'O', t: 'T', x: 'X', y: 'Y' }, { dev: true });
test('pending-ready', [PENDING], 'When the content has no async expressions, the snippet is hydrated all the same: it is there when hydrate returns, and the content replaces it right after',
	[boundary([el('i', {}, text('wait'))], [el('u', {}, text('content'))]), el('b', {}, boundary([text('sole')], [el('u', {}, text('child'))])), text(a('x'))],
	{ x: 'X' });
test('pending-late', [PENDING], 'The snippet stays until the async expressions that the content starts later, in blocks and components, have settled too',
	[boundary([el('i', {}, text('wait'))], [iff('c', [el('b', {}, text(a('x'))), iff('d', [comp('Child', 's', 'S', (x) => [el('u', {}, text(x))])])]), each('l', [1, 2], (_, k) => [el('s', {}, text(a(`item${k}`)))])])],
	{ c: true, d: true, x: 'X', s: 'S', l: [1, 2], item1: 1, item2: 2 });
test('pending-nested', [PENDING], 'A boundary in the content of another shows its own snippet, which is created, when the outer content is ready first; a boundary in a snippet is hydrated in the snippet and is replaced with it',
	[boundary([el('i', {}, text('outer')), boundary([el('s', {}, text('in snippet'))], [el('s', {}, text(a('p')))])], [el('b', {}, text(a('x'))), boundary([el('i', {}, text('inner'))], [el('u', {}, text(a('y')))])])],
	{ p: 'P', x: 'X', y: 'Y' });
test('pending-in-block', [PENDING, RESOLVED], 'A boundary in the content of an async block keeps its server-rendered snippet while the block is pending; the content of the boundary starts its async work when the block is hydrated',
	[iff('c', [el('b', {}, text(a('x'))), boundary([el('i', {}, text('wait'))], [el('u', {}, text(a('y')))]), el('b', {}, text('end'))]), boundary([el('i', {}, text('other'))], [text(a('z'))])],
	{ c: true, x: 'X', y: 'Y', z: 'Z' });
test('pending-async-snippet', [PENDING, RESOLVED], 'The async expressions of a pending snippet were awaited on the server: its nodes are kept, and the content replaces them also when they are still pending on the client',
	[boundary([el('i', {}, text(a('s'))), iff('c', [el('i', {}, text('shown'))])], [el('u', {}, text(a('x')))]), el('b', {}, text(a('o')))],
	{ s: 'S', c: true, x: 'X', o: 'O' });

test('pending-created-snippets', [PENDING], 'The content that is created on the client waits for the async expressions of a snippet that a boundary in it shows, as long as this snippet is shown, and that boundary shows its own content as soon as the async work of it has settled',
	[boundary([el('i', {}, text('outer'))], [el('b', {}, text(a('x'))), boundary([el('s', {}, text(a('p')))], [el('u', {}, text(a('y')))]), boundary([text('two')], [el('u', {}, text(a('z')))])]), el('b', {}, text('end'))],
	{ x: 'X', p: 'P', y: 'Y', z: 'Z' }, { picks: [...PICKS, (n, i) => (i === 0 ? 2 : 0) % n, (n, i) => (i === 0 ? 1 : n - 1) % n] });

/* ---------- pseudorandom templates ---------- */

/** @param {number} seed */
function random(seed) {
	let s = seed;
	return (/** @type {number} */ n) => {
		s = (s * 1103515245 + 12345) % 2147483648;
		return Math.floor(s / 65536) % n;
	};
}
for (let seed = 1; seed <= 6; seed++) {
	const rnd = random(seed * 7919);
	/** @type {Record<string, any>} */
	const values = {};
	let count = 0;
	/** @param {any} v */
	const name = (v) => {
		const n = `v${++count}`;
		values[n] = v;
		return n;
	};
	const TAGS = ['b', 'i', 'u', 's', 'span'];
	/** @param {number} depth @returns {T[]} */
	const list = (depth) => Array.from({ length: 1 + rnd(2) }, () => gen(depth));
	/** @param {number} depth @returns {T} */
	const gen = (depth) => {
		const tag = TAGS[rnd(TAGS.length)];
		const kind = count > 9 || depth > 3 ? 0 : rnd(7);
		if (kind === 0) return el(tag, {}, text('static'));
		if (kind === 1) return el(tag, { title: [a(name(count))] }, text(a(name(`x${count}`)), ' y'));
		if (kind === 2) return el(tag, {}, ...list(depth + 1));
		if (kind === 3) return iff(name(true), list(depth + 1));
		if (kind === 4) return iff(name(false), [text('no')], list(depth + 1));
		if (kind === 5) return key(name(1), ...list(depth + 1));
		return boundary([el('em', {}, text('wait'))], list(depth + 1));
	};
	const l = [...list(0), boundary([el('em', {}, text('wait'))], list(1)), ...list(0)];
	test(`mixed-${seed}`, [RESOLVED, PENDING], 'A pseudorandom template: at each moment of hydration, the nodes outside boundaries and those of a shown pending snippet are the server-rendered ones, and a boundary shows its content exactly when the async work in it has settled', l, values, { picks: PICKS.slice(1) });
}

/* ---------- write or check ---------- */

/** @param {string} dir @param {string} [prefix] @returns {string[]} */
function list(dir, prefix = '') {
	if (!fs.existsSync(dir)) return [];
	return fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) =>
		e.isDirectory() ? list(path.join(dir, e.name), `${prefix}${e.name}/`) : [prefix + e.name]);
}
const existing = list(OUT);
if (check) {
	const problems = [
		...[...files].filter(([f, c]) => !existing.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== c).map(([f]) => `missing or different: ${f}`),
		...existing.filter((f) => !files.has(f)).map((f) => `extra: ${f}`)
	];
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
} else {
	for (const f of existing) if (!files.has(f)) fs.unlinkSync(path.join(OUT, f));
	for (const [f, c] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), c);
	}
	for (const e of fs.existsSync(OUT) ? fs.readdirSync(OUT, { withFileTypes: true }) : []) {
		if (e.isDirectory() && fs.readdirSync(path.join(OUT, e.name)).length === 0) fs.rmdirSync(path.join(OUT, e.name));
	}
}
console.log(`${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests`);
