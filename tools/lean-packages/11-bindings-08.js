#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-11-bindings-08) for `bind:this` on pages of components, blocks and each
 * items, from the Lean model (formal/lean/SvelteRender/Pkg11Bindings08*.lean, `svelte-model bind-this`, whose definitions the
 * theorems of the package are about).
 *
 * A case is a set of components, the values of their blocks and the places that they bind, and steps: assignments and new block
 * values followed by a flush, or an unmount. The test compares, after the mount and after each step, the elements in the
 * document, the watched places, and the log: the reads of the scripts, `$effect.pre`, `$effect`, their teardowns and `onDestroy`,
 * and the calls of the setters of function bindings. Elements and instances are compared by identity.
 *
 * Usage: node tools/lean-packages/11-bindings-08.js [--check]
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '11-bindings-08';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/* ---------- the notation of the cases ---------- */

/** The variables of the each block at a depth (0 is the outermost one). */
const x = (/** @type {number} */ depth) => ({ x: depth });
const i = (/** @type {number} */ depth) => ({ i: depth });
/** The index, in an expression that also has the value: the place depends on the index only. */
const both = (/** @type {number} */ depth) => ({ x: depth, both: true });
/** An element with bind:this. @param {any} bind @param {any[]} [kids] */
const p = (bind, ...kids) => ({ el: bind, kids });
const when = (/** @type {number} */ v, /** @type {any[]} */ ...kids) => ({ sel: v, kind: 'if', kids });
const key = (/** @type {number} */ v, /** @type {any[]} */ ...kids) => ({ sel: v, kind: 'key', kids });
/** `<svelte:element this={tag}>`. */
const dynamic = (/** @type {number} */ v, /** @type {any} */ bind, /** @type {any[]} */ ...kids) => ({ sel: v, kind: 'element', bind, kids });
const each = (/** @type {number} */ v, /** @type {any[]} */ ...kids) => ({ each: v, keyed: true, kids });
const eachIndex = (/** @type {number} */ v, /** @type {any[]} */ ...kids) => ({ each: v, keyed: false, kids });
/** A component, with bind:this or not, and snippet content. */
const use = (/** @type {string} */ name, /** @type {any[]} */ ...kids) => ({ use: name, kids });
const useBound = (/** @type {string} */ name, /** @type {any} */ bind, /** @type {any[]} */ ...kids) => ({ use: name, bind, kids });
const slot = { slot: true };
/** A function binding: `get` and `set` are places, or null. */
const fn = (/** @type {string} */ tag, /** @type {any} */ get, /** @type {any} */ set = get) => ({ tag, get, set });
/** The reads of a place in a script: in its evaluation, `$effect.pre`, `$effect` with teardown, and `onDestroy`. */
const reads = (/** @type {string} */ label, /** @type {any} */ place) => ({
	init: [[label, place]], pre: [[label, place]], effs: [{ tear: [`${label} destroyed`, place] }, { run: [label, place], tear: [label, place] }]
});
const TAGS = ['div', 'section', 'main'];

/* ---------- JavaScript ---------- */

const keyJs = (/** @type {any} */ k) =>
	typeof k === 'string' ? `.${k}` : typeof k === 'number' ? `[${k}]` : k.both ? `[(x${k.x}, i${k.x})]` : 'x' in k ? `[x${k.x}]` : `[i${k.i}]`;
const place = (/** @type {any[]} */ c) => c[0] + c.slice(1).map(keyJs).join('');
const value = (/** @type {any} */ v) => (v === undefined ? 'undefined' : JSON.stringify(v));
/** @param {any} b */
const directive = (b) => {
	if (Array.isArray(b)) return `bind:this={${place(b)}}`;
	return `bind:this={() => ${b.get ? place(b.get) : 'undefined'}, (v) => { call('${b.tag}', v);${b.set ? ` ${place(b.set)} = v;` : ''} }}`;
};

/** @param {any[]} nodes @param {number} depth @param {string} pad @returns {string} */
const markup = (nodes, depth, pad) => nodes.map((n) => {
	const kids = (/** @type {number} */ d) => (n.kids.length ? `\n${markup(n.kids, d, `${pad}\t`)}${pad}` : '');
	const text = depth ? `{x${depth - 1}}` : '';
	if (n.slot) return `${pad}{@render children?.()}\n`;
	if (n.el) return `${pad}<p class="b" ${directive(n.el)}>${text}</p>\n${markup(n.kids, depth, pad)}`;
	if (n.use) return `${pad}<${n.use} {ctx}${n.bind ? ` ${directive(n.bind)}` : ''}>${kids(depth)}</${n.use}>\n`;
	if ('each' in n) return `${pad}{#each c.lists[${n.each}] as x${depth}, i${depth}${n.keyed ? ` (x${depth})` : ''}}${kids(depth + 1)}{/each}\n`;
	if (n.kind === 'if') return `${pad}{#if c.sel[${n.sel}] !== null}${kids(depth)}{/if}\n`;
	if (n.kind === 'key') return `${pad}{#key c.sel[${n.sel}]}${kids(depth)}{/key}\n`;
	return `${pad}<svelte:element this={c.sel[${n.sel}] === null ? null : ${JSON.stringify(TAGS)}[c.sel[${n.sel}]]} class="b" ${directive(n.bind)}>${kids(depth)}</svelte:element>\n`;
}).join('');

/** @param {any} s the reads of a script @returns {string[]} */
const scriptBody = (s) => {
	const log = (/** @type {string} */ ph, /** @type {any} */ l) => `log('${ph}', '${l[0]}', () => ${place(l[1])})`;
	return [
		...(s.init ?? []).map((/** @type {any} */ l) => `${log('script', l)};`),
		...(s.pre ?? []).map((/** @type {any} */ l) => `$effect.pre(() => ${log('pre', l)});`),
		...(s.effs ?? []).map((/** @type {any} */ e) =>
			!e.run ? `onDestroy(() => ${log('tear', e.tear)});`
			: `$effect(() => {\n\t\t${log('effect', e.run)};${e.tear ? `\n\t\treturn () => ${log('tear', e.tear)};` : ''}\n\t});`)
	];
};

/* ---------- the input of the model ---------- */

/** The objects of the page: `s` is 0 and `r` is 1, and the objects in them are numbered. @param {any} s @param {any} r */
function objects(s, r) {
	/** @type {any[]} */
	const init = [];
	/** @type {string[]} */
	const paths = ['s', 'r'];
	/** @type {number[]} */
	const raw = [1];
	const walk = (/** @type {any} */ o, /** @type {number} */ n, /** @type {boolean} */ plain) => {
		for (const [name, v] of Object.entries(o)) {
			const k = /^\d+$/.test(name) ? +name : name;
			if (v !== null && typeof v === 'object') {
				const m = paths.push(`${paths[n]}.${k}`) - 1;
				if (plain) raw.push(m);
				init.push([n, k, { obj: m }]);
				walk(v, m, plain);
			} else init.push([n, k, v === undefined ? { undef: true } : v]);
		}
	};
	walk(s, 0, false);
	walk(r, 1, true);
	return { init, paths, raw };
}

/** @param {any[]} c a place @param {number} depth the number of each blocks around it */
function chain(c, depth) {
	/** @type {any[]} */
	const refs = [];
	const steps = c.slice(1).map((k) => (typeof k !== 'object' ? k : k.both ? { part: refs.push([depth - 1 - k.x, false], [depth - 1 - k.x, true]) - 1 } : { part: refs.push('i' in k ? [depth - 1 - k.i, true] : [depth - 1 - k.x, false]) - 1 }));
	return { acc: { deep: c[0] === 's', root: c[0] === 's' ? 0 : 1, init: steps.slice(0, -1), last: steps.at(-1) }, refs };
}

/**
 * @typedef {{ comps: Record<string, { script?: any, tpl: any[] }>, s?: any, r?: any, sel?: any[], lists?: number[][], watch: any[][], steps: any[], modes?: string[] }} Case
 * @param {string} name @param {string[]} spec @param {string} description @param {Case} c
 */
function test(name, spec, description, c) {
	const { init, paths, raw } = objects(c.s ?? {}, c.r ?? {});
	const sel = c.sel ?? [];
	const lists = c.lists ?? [];
	const always = sel.length; // the value of the branch of each {@render ...}

	const lookM = (/** @type {any} */ l) => ({ label: l[0], read: chain(l[1], 0).acc });
	const scriptM = (/** @type {any} */ s = {}) => ({
		init: (s.init ?? []).map(lookM), pre: (s.pre ?? []).map(lookM),
		effs: (s.effs ?? []).map((/** @type {any} */ e) => ({ ...(e.run ? { run: lookM(e.run) } : {}), ...(e.tear ? { tear: lookM(e.tear) } : {}) }))
	});
	const bindM = (/** @type {any} */ b, /** @type {boolean} */ inst, /** @type {number} */ up, /** @type {number} */ depth) => {
		if (Array.isArray(b)) {
			const { acc, refs } = chain(b, depth);
			return { bind: { acc, inst, up, refs } };
		}
		const g = b.get ? chain(b.get, depth) : { acc: null, refs: [] };
		const s = b.set ? chain(b.set, depth) : { acc: null, refs: [] };
		// the each parts are those of the getter
		if (b.set && JSON.stringify(g.refs) !== JSON.stringify(s.refs)) throw new Error('the getter and the setter use different variables');
		return { bind: { acc: { get: g.acc, set: s.acc }, inst, up, refs: g.refs, tag: b.tag } };
	};
	/**
	 * The template of the model: components are expanded, and snippet content is where it is rendered. `up` is the number of
	 * components between the content and the one that contains it.
	 * @param {any[]} nodes @param {number} up @param {number} depth @param {any} content @returns {any[]}
	 */
	const tm = (nodes, up, depth, content) => nodes.flatMap((n) => {
		if (n.slot) return [{ sel: always, kids: tm(content.nodes, content.up, content.depth, content.outer) }];
		if (n.el) return [bindM(n.el, false, up, depth), ...tm(n.kids, up, depth, content)];
		if (n.use) {
			const d = c.comps[n.use];
			const kids = tm(d.tpl, 0, 0, { nodes: n.kids, up: up + 1, depth, outer: content });
			return [{ comp: scriptM(d.script), kids }, ...(n.bind ? [bindM(n.bind, true, up, depth)] : [])];
		}
		if ('each' in n) return [{ each: n.each, keyed: n.keyed, kids: tm(n.kids, up, depth + 1, content) }];
		return [{ sel: n.sel, kids: [...(n.bind ? [bindM(n.bind, false, up, depth)] : []), ...tm(n.kids, up, depth, content)] }];
	});

	const state = { sel: [...sel], lists: [...lists] };
	const ctl = () => ({ sel: [...state.sel, 0], lists: state.lists });
	const objOf = (/** @type {any[]} */ pl) => paths.indexOf(pl.slice(0, -1).join('.'));
	const first = structuredClone(ctl());
	const steps = c.steps.map((s) => {
		if (s === 'unmount') return s;
		for (const [k, v] of Object.entries(s.sel ?? {})) state.sel[+k] = v;
		for (const [k, v] of Object.entries(s.lists ?? {})) state.lists[+k] = v;
		return structuredClone({ writes: (s.set ?? []).map((/** @type {any} */ [pl, v]) => [objOf(pl), pl.at(-1), v === undefined ? { undef: true } : v]), ctl: ctl() });
	});
	const input = { init, raw, script: scriptM(c.comps.main.script), tpl: tm(c.comps.main.tpl, 0, 0, null), ctl: first, watch: c.watch.map((pl) => [objOf(pl), pl.at(-1)]), steps };
	/** @type {any[]} */
	const states = JSON.parse(execFileSync(BIN, ['bind-this'], { input: JSON.stringify(input), encoding: 'utf8' })).states;
	if (!states || states.some((s) => s.thrown)) throw new Error(`${name}: the model has an error`);

	// elements and instances get numbers in the order in which the report mentions them
	const ids = new Map();
	const num = (/** @type {number} */ id) => `#${ids.has(id) ? ids.get(id) : (ids.set(id, ids.size + 1), ids.size)}`;
	const show = (/** @type {any} */ v) => (v?.el !== undefined ? num(v.el) : v?.obj !== undefined ? 'object' : v);
	const expected = states.map((s) => ({
		els: s.els.map(num), cells: s.cells.map(show), log: s.log.map((/** @type {any[]} */ e) => `${e[0]} ${e[1]}: ${show(e[2])}`)
	}));

	const unmounts = c.steps.includes('unmount');
	const imports = (/** @type {any} */ nodes) => [...new Set([...JSON.stringify(nodes).matchAll(/"use":"(\w+)"/g)].map((m) => m[1]))].map((n) => `import ${n} from './${n}.svelte';`);
	const used = (/** @type {string} */ text, /** @type {string[]} */ names) => names.filter((n) => new RegExp(`\\b${n}\\b[.(]`).test(text));
	for (const [n, d] of Object.entries(c.comps)) {
		const html = markup(d.tpl, 0, '');
		const body = scriptBody(d.script ?? {});
		const all = [...body, html].join('\n');
		const isMain = n === 'main';
		const lines = [
			...(all.includes('onDestroy(') ? ["import { onDestroy } from 'svelte';"] : []),
			...imports(d.tpl),
			...(isMain ? ["import { makeLog } from './log.js';"] : [])
		];
		if (lines.length) lines.push('');
		if (isMain) {
			lines.push(`const s = $state(${js(c.s ?? {})});`, `const r = ${js(c.r ?? {})};`, `const c = $state(${JSON.stringify({ sel, lists })});`,
				'const { log, call, entries } = makeLog();', 'export const ctx = { s, r, c, log, call, entries };');
		} else {
			lines.push(`let { ctx${html.includes('children') ? ', children' : ''} } = $props();`);
			const names = used(all, ['s', 'r', 'c', 'log', 'call']);
			if (names.length) lines.push(`const { ${names.join(', ')} } = ctx;`);
			lines.push('export const self = () => {};');
		}
		if (body.length) lines.push('', ...body);
		files.set(`${name}/${isMain ? (unmounts ? 'Page' : 'main') : n}.svelte`, `<script>\n${lines.map((l) => (l ? `\t${l}` : '')).join('\n')}\n</script>\n\n${html}`);
	}
	if (unmounts) files.set(`${name}/main.svelte`, `<script>
	import { mount, unmount } from 'svelte';
	import Page from './Page.svelte';

	let target;
	let page;
	export const start = () => (page = mount(Page, { target }));
	export const stop = () => unmount(page);
</script>

<div bind:this={target}></div>
`);
	files.set(`${name}/log.js`, `// Generated by tools/lean-packages/${KEY}.js
import { untrack } from 'svelte';

/** The log of a page: reads of places, and calls of setters (which must find the element in the document). */
export function makeLog() {
	const entries = [];
	return {
		entries,
		log: (phase, label, read) => entries.push([phase, label, untrack(read)]),
		call: (tag, v) => entries.push([v?.isConnected === false ? 'call before insertion' : 'call', tag, v])
	};
}
`);

	const watched = [...new Set(c.watch.map((pl) => pl.slice(0, -1).join('.')))];
	const names = watched.map((w) => (w.includes('.') ? w.replaceAll('.', '_') : w));
	const source = (/** @type {any} */ s) => [
		...(s.set ?? []).map((/** @type {any} */ [pl, v]) => `${place(pl)} = ${value(v)};`),
		...Object.entries(s.sel ?? {}).map(([k, v]) => `c.sel[${k}] = ${value(v)};`),
		...Object.entries(s.lists ?? {}).map(([k, v]) => `c.lists[${k}] = ${JSON.stringify(v)};`)
	];
	files.set(`${name}/test.js`, `// Generated by tools/lean-packages/${KEY}.js from the Lean model of bind:this on a page
// (formal/lean/SvelteRender/Pkg11Bindings08*.lean, Annex D, \`bind-this\`). Do not edit: regenerate.
import { defineTest } from '#harness';

// after the mount and after each step: the elements in the document, the places ${c.watch.map(place).join(', ')}, and what was logged;
// #1, #2, ... are elements and component instances, in the order in which this report mentions them
const expected = [
${expected.map((s) => `\t{\n\t\tels: ${JSON.stringify(s.els)},\n\t\tcells: ${JSON.stringify(s.cells)},\n\t\tlog: [${s.log.map((/** @type {string} */ l) => `\n\t\t\t${JSON.stringify(l)}`).join(',')}${s.log.length ? '\n\t\t' : ''}]\n\t}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${JSON.stringify(unmounts ? ['client'] : (c.modes ?? ['client', 'hydrate']))},

	test({ target, assert, flushSync, instance }) {
		${unmounts ? 'const page = instance.start();\n\t\tflushSync();\n\t\tconst { s, r, c, entries } = page.ctx;' : 'const { s, r, c, entries } = instance.ctx;'}
${watched.map((w, k) => (names[k] === w ? '' : `\t\tconst ${names[k]} = ${w.replace(/\.(\d+)/g, '[$1]')};\n`)).join('')}		const ids = new Map();
		const show = (v) => {
			if (v === undefined || v === null) return String(v);
			if (typeof v !== 'object') return v;
			const id = v.self ?? v; // a component instance may be a state proxy: \`self\` is the same function in both
			if (!v.self && !v.nodeType) return 'object';
			if (!ids.has(id)) ids.set(id, ids.size + 1);
			return \`#\${ids.get(id)}\`;
		};
		const compare = (k, label) => {
			const got = {
				els: [...target.querySelectorAll('.b')].map(show),
				cells: [${c.watch.map((pl) => `${names[watched.indexOf(pl.slice(0, -1).join('.'))]}${keyJs(pl.at(-1))}`).join(', ')}].map(show),
				log: entries.splice(0).map(([phase, name, v]) => \`\${phase} \${name}: \${show(v)}\`)
			};
			assert.deepEqual(got, expected[k], \`\${label}: \${JSON.stringify(got)} instead of \${JSON.stringify(expected[k])}\`);
		};
		compare(0, 'mount');
${c.steps.map((s, k) => (s === 'unmount'
		? `\n\t\tinstance.stop();\n\t\tcompare(${k + 1}, '${k + 1}: unmount');`
		: `\n${source(s).map((l) => `\t\t${l}`).join('\n')}\n\t\tflushSync();\n\t\tcompare(${k + 1}, 'step ${k + 1}');`)).join('\n')}
	}
});
`);
}

/** The JavaScript source of an object. @param {any} v @returns {string} */
function js(v) {
	if (v === null || typeof v !== 'object') return value(v);
	const e = Object.entries(v);
	return e.length ? `{ ${e.map(([k, w]) => `${k}: ${js(w)}`).join(', ')} }` : '{}';
}

/* ---------- cases ---------- */

test('timing', ['bind.this.timing', 'bind.this.element', 'bind.this.destroy-timing'],
	'the script and the first $effect.pre run of a component see the initial value of the places that it binds, its first $effect run sees the elements and the component instance, also when a later flush creates it; a teardown of the component still sees them',
	{
		comps: {
			main: { script: reads('main', ['s', 'el']), tpl: [p(['s', 'el']), useBound('Child', ['s', 'inst']), when(0, use('Late'))] },
			Child: { script: { ...reads('child', ['s', 'child']), init: [['child', ['s', 'child']], ['parent place', ['s', 'el']]] }, tpl: [p(['s', 'child'])] },
			Late: { script: reads('late', ['s', 'late']), tpl: [when(1, p(['s', 'late']))] }
		},
		s: { el: 5, inst: undefined, child: null, late: 'initial'.length }, sel: [null, 0],
		watch: [['s', 'el'], ['s', 'inst'], ['s', 'child'], ['s', 'late']],
		steps: [{ sel: { 0: 0 } }, { sel: { 1: null } }, { sel: { 1: 0 } }, { sel: { 0: null } }]
	});

test('dynamic-element', ['bind.this.element', 'bind.this.destroy-timing'],
	'when the tag of a svelte:element changes, the new element is assigned, also when the tag was nullish; the content of the element is created anew with it; an unrelated update keeps the element',
	{
		comps: { main: { tpl: [dynamic(0, ['s', 'el'], p(['r', 'inner'])), dynamic(1, fn('fn', ['r', 'el'])), key(2, p(['s', 'keyed']))] } },
		s: { el: undefined, keyed: undefined }, r: { inner: undefined, el: undefined }, sel: [0, null, 0],
		watch: [['s', 'el'], ['r', 'inner'], ['r', 'el'], ['s', 'keyed']],
		steps: [{ sel: { 0: 1 } }, { sel: { 1: 0 } }, { sel: { 0: null, 1: 2 } }, { sel: { 0: 2, 2: 1 } }, { sel: { 1: null } }]
	});

test('shared-place', ['bind.this.element', 'bind.this.function'],
	'two blocks of which one replaces the other bind one place: the place holds the element that is there; null is not assigned over a value that the program or another element has put there',
	{
		comps: { main: { tpl: [when(0, p(['s', 'el'])), when(1, p(['s', 'el'])), when(2, p(fn('fn', ['r', 'el'])))] } },
		s: { el: undefined }, r: { el: undefined }, sel: [0, null, 0], watch: [['s', 'el'], ['r', 'el']],
		steps: [
			{ sel: { 0: null, 1: 0 } }, { sel: { 0: 0, 1: null } }, { set: [[['s', 'el'], 7]] }, { set: [[['r', 'el'], 8]], sel: { 2: null } }, { sel: { 0: null } }
		]
	});

const lists = [[2, 1, 3], [3, 2], [4, 3, 5, 2], [2, 5, 3, 4], [], [5, 1]];
test('each-index', ['bind.this.each'],
	'with els[i] in a keyed each block, the place of each index holds the element of the item with this index after items are moved, inserted and removed, for reactive and other objects, and the places that are left hold null',
	{
		comps: { main: { tpl: [each(0, p(['s', 'els', i(0)]), p(['r', 'els', i(0)]))] } },
		s: { els: {} }, r: { els: {} }, lists: [[1, 2, 3]],
		watch: [0, 1, 2, 3].flatMap((n) => [['s', 'els', n], ['r', 'els', n]]),
		steps: lists.map((l) => ({ lists: { 0: l } }))
	});

test('each-value', ['bind.this.each'],
	'with els[x] in an each block without a key, an element whose item gets another value is assigned at the place of the new value, and the old place holds null unless another element took it',
	{
		comps: { main: { tpl: [eachIndex(0, p(['s', 'els', x(0)]), p(['r', 'els', i(0), x(0)]))] } },
		s: { els: {} }, r: { els: { 0: {}, 1: {}, 2: {}, 3: {} } }, lists: [[1, 2, 3]],
		watch: [...[1, 2, 3, 4, 5].map((n) => ['s', 'els', n]), ['r', 'els', 0, 2], ['r', 'els', 0, 1]],
		steps: lists.map((l) => ({ lists: { 0: l } }))
	});

test('each-nested', ['bind.this.each', 'bind.this.element'],
	'a place that uses the variables of two each blocks follows both; the content of a component and of an inner block is moved with the item',
	{
		comps: {
			main: { tpl: [each(0, each(1, p(['s', x(0), i(1)])), useBound('Cell', ['s', 'inst', i(0)], p(['r', 'cell', i(0)])))] },
			Cell: { script: { effs: [{ tear: ['cell 0', ['r', 'cell', 0]] }] }, tpl: [slot] }
		},
		s: { 1: {}, 2: {}, 3: {}, inst: {} }, r: { cell: {} }, lists: [[1, 2], [7, 8]],
		watch: [...[1, 2, 3].flatMap((a) => [0, 1, 2].map((b) => ['s', a, b])), ...[0, 1, 2].flatMap((a) => [['s', 'inst', a], ['r', 'cell', a]])],
		steps: [{ lists: { 0: [2, 3, 1] } }, { lists: { 1: [8, 9, 7] } }, { lists: { 0: [1, 2], 1: [9, 8] } }, { lists: { 0: [3] } }]
	});

test('function', ['bind.this.function', 'bind.this.destroy-timing'],
	'the setter of a function binding is called with the element exactly when the getter does not return it, and with null on destruction exactly when the getter still returns it (also as a state proxy of a component instance), in the opposite order of the creation',
	{
		comps: {
			main: {
				tpl: [when(0, p(fn('place', ['s', 'el'])), p(fn('no getter', null, ['r', 'el'])), p(fn('no assignment', ['r', 'never'], null)),
					p(fn('reads another place', ['s', 'el'], ['r', 'other'])), useBound('Child', fn('instance', ['s', 'inst'])))]
			},
			Child: { tpl: [] }
		},
		s: { el: undefined, inst: undefined }, r: { el: undefined, never: 3, other: undefined }, sel: [0],
		watch: [['s', 'el'], ['r', 'el'], ['r', 'never'], ['r', 'other'], ['s', 'inst']],
		steps: [{ sel: { 0: null } }, { sel: { 0: 0 } }, { set: [[['s', 'el'], null]] }, { sel: { 0: null } }]
	});

test('function-each', ['bind.this.function', 'bind.this.each'],
	'when the variables of the item change, the setter is called with the element for the new place, and with null for the previous place exactly when the getter still returns the element there',
	{
		comps: { main: { tpl: [each(0, p(fn('index', ['r', 'els', i(0)])), p(fn('reads another place', ['r', 'never', i(0)], ['r', 'last', i(0)])))] } },
		r: { els: {}, last: {}, never: {} }, lists: [[1, 2, 3]], watch: [0, 1, 2, 3].map((n) => ['r', 'els', n]),
		steps: lists.map((l) => ({ lists: { 0: l } }))
	});

test('each-same-place', ['bind.this.each', 'bind.this.function'],
	'when the variables of the item change but denote the same place, nothing is assigned if the place holds the element; if the program has assigned another value there, the element is assigned again and null is not (svelte 5.59.2 assigns null, sec-annex-f-bind-this-same-place)',
	{
		comps: { main: { tpl: [eachIndex(0, p(fn('both', ['r', 'els', both(0)])), p(['s', 'els', both(0)]))] } },
		s: { els: {} }, r: { els: {} }, lists: [[1, 2, 3]], watch: [0, 1, 2].flatMap((n) => [['r', 'els', n], ['s', 'els', n]]),
		steps: [{ lists: { 0: [4, 2, 5] } }, { set: [[['r', 'els', 0], null], [['s', 'els', 2], 7]] }, { lists: { 0: [6, 2, 1] } }, { lists: { 0: [7, 2, 8] } }]
	});

test('nullish-object', ['bind.this.nullish-object'],
	'an object of the member chain that is undefined or null when the element is destroyed is read as undefined: nothing is thrown or assigned, and the object that held the element keeps it; if the same batch makes it nullish, the teardown still reads the object and null is assigned',
	{
		comps: {
			main: {
				tpl: [when(0, p(['s', 'a', 'b', 'el']), p(['r', 'a', 'b', 'el'])), when(1, p(['s', 'c', 'el']), p(['r', 'c', 'el'])), each(0, p(['s', 'd', 'els', i(0)])), when(2, p(['s', 'e', 'el']))]
			}
		},
		s: { a: { b: {} }, c: {}, d: { els: {} }, e: {} }, r: { a: { b: {} }, c: {} }, sel: [0, 0, 0], lists: [[1, 2]],
		watch: [['s', 'a', 'b', 'el'], ['r', 'a', 'b', 'el'], ['s', 'c', 'el'], ['r', 'c', 'el'], ['s', 'd', 'els', 0], ['s', 'd', 'els', 1], ['s', 'e', 'el']],
		steps: [
			{ set: [[['s', 'a'], undefined], [['r', 'a', 'b'], null], [['s', 'c'], null], [['s', 'd'], undefined]] },
			{ sel: { 0: null } }, { set: [[['r', 'c'], undefined]], sel: { 1: null } }, { lists: { 0: [1] } }, { set: [[['s', 'e'], undefined]], sel: { 2: null } }
		]
	});

const nested = {
	main: { tpl: [when(0, p(fn('main', ['r', 'main'])), when(1, use('Outer')), use('Sibling'), when(2, p(fn('main inner', ['r', 'mainInner']))))] },
	Outer: { script: reads('outer', ['r', 'outer']), tpl: [p(fn('outer top', ['r', 'outerTop'])), when(3, p(fn('outer', ['r', 'outer'])), use('Inner'))] },
	Inner: { script: reads('inner', ['r', 'inner']), tpl: [when(4, when(5, p(fn('inner', ['r', 'inner']))))] },
	Sibling: { script: { effs: ['main', 'mainInner', 'outerTop', 'outer', 'inner'].map((n) => ({ tear: [`sees ${n}`, ['r', n]] })) }, tpl: [] }
};
const nestedPlaces = { main: undefined, mainInner: undefined, outerTop: undefined, outer: undefined, inner: undefined };
test('destroy-timing', ['bind.this.destroy-timing'],
	'null is assigned in the teardown of the outermost destroyed branch, but not further out than the branch in which the component with the directive was created, after the teardowns of the descendants; so the teardowns of the component see the element, and those of a later sibling see null only for the directives of components in an inner branch',
	{
		comps: nested, r: nestedPlaces, sel: [0, 0, 0, 0, 0, 0], watch: Object.keys(nestedPlaces).map((n) => ['r', n]),
		steps: [{ sel: { 0: null } }, { sel: { 0: 0 } }, { sel: { 1: null } }, { sel: { 1: 0 } }, { sel: { 5: null } }, { sel: { 5: 0 } }, { sel: { 3: null, 2: null } }]
	});

test('unmount', ['bind.this.destroy-timing', 'bind.this.function'],
	'when the page is unmounted, null is assigned after the onDestroy callbacks and $effect teardowns of the component that contains the directive',
	{
		comps: { ...nested, main: { script: reads('page', ['r', 'main']), tpl: nested.main.tpl } }, r: nestedPlaces, sel: [0, 0, 0, 0, 0, 0],
		watch: Object.keys(nestedPlaces).map((n) => ['r', n]),
		steps: ['unmount']
	});

test('defect-snippet-owner', ['bind.this.destroy-timing'],
	'the onDestroy callbacks and $effect teardowns of a component still see an element that a bind:this directive of the component is on when the element is in snippet content that a component in an inner block renders',
	{
		comps: {
			main: { tpl: [when(0, use('Page'))] },
			Page: { script: reads('page', ['s', 'el']), tpl: [when(1, use('Wrapper', p(['s', 'el'])))] },
			Wrapper: { tpl: [slot] }
		},
		s: { el: undefined }, sel: [0, 0], watch: [['s', 'el']], steps: [{ sel: { 0: null } }]
	});

/* ---------- output ---------- */

/** @param {string} dir @returns {string[]} */
const listFiles = (dir) => fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((f) => f.isFile()).map((f) => path.relative(dir, path.join(f.parentPath, f.name))) : [];

if (check) {
	const problems = [];
	for (const [file, content] of files) {
		const at = path.join(OUT, file);
		if (!fs.existsSync(at)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(at, 'utf8') !== content) problems.push(`different: ${file}`);
	}
	for (const file of listFiles(OUT)) if (!files.has(file)) problems.push(`extra: ${file}`);
	if (problems.length) {
		console.error(`${path.relative(ROOT, OUT)}:\n  ${problems.join('\n  ')}\nRun: node tools/lean-packages/${KEY}.js`);
		process.exit(1);
	}
	console.log(`${path.relative(ROOT, OUT)} is up to date (${files.size} files)`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [file, content] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, file)), { recursive: true });
		fs.writeFileSync(path.join(OUT, file), content);
	}
	console.log(`wrote ${files.size} files to ${path.relative(ROOT, OUT)}`);
}
