#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-09) for mount and unmount on targets that have
 * other nodes, the instance exports objects and the promises of unmount (chapter 15, sec-component-mount,
 * sec-component-instance-creation).
 *
 * A case is a list of events of a page (`Input` of formal/lean/SvelteRender/Pkg15Components09Command.lean): nodes that
 * the page inserts and removes, `mount` with and without an anchor, `unmount` of any value, uses of exports,
 * flushes and the end of outros. `svelte-model mount-run` gives the child nodes of the targets, the log and the
 * promises after each event. This script writes the same program as components, and a component whose
 * exported function `step(i)` performs the event i, so that the page is compared directly after each call returns.
 *
 *   node tools/lean-packages/15-components-09.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-15-components-09';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- programs --------------------------------------------------------------------------------------

/** @typedef {any} Op @typedef {any} Stmt @typedef {any} Node @typedef {any} Event @typedef {any} Value */
/** @typedef {{ script: Stmt[], body: Node[], exports?: Record<string, any> }} C */

/** `console.log` of the variable i @param {number} i @returns {Op} */
const read = (i) => ({ read: { i } });
/** xi = v @param {number} i @param {number} v @returns {Op} */
const write = (i, v) => ({ write: { i, v } });

/** @param {number} v @returns {Stmt} */
const state = (v) => ({ state: { v } });
/** @param {number} k @returns {Stmt} */
const prop = (k) => ({ prop: { k } });
/** @param {Op[]} ops @returns {Stmt} */
const now = (...ops) => ({ now: { ops } });
/** With a cleanup. @param {Op[]} body @returns {Stmt} */
const onMount = (...body) => ({ onMount: { body, ret: 'func' } });
/** @type {Stmt} */
const onDestroy = 'onDestroy';
/** With a teardown. @param {Op[]} body @returns {Stmt} */
const effect = (...body) => ({ effect: { body, ret: 'func' } });

/** `export const name = v` @param {number} v */
const constant = (v) => ({ const: { v } });
/** `export function name() { ops }` @param {Op[]} ops */
const fn = (...ops) => ({ fn: { ops } });

/** @param {C} c @param {number[]} props @returns {Node} */
const comp = (c, ...props) => ({ c, props });
/** @type {Node} */
const el = { el: { fade: false, dirs: [] } };
/** An element with a local outro. @type {Node} */
const fading = { el: { fade: true, dirs: [] } };
/** @param {number} i @param {Node[]} thens @param {Node[]} elses @returns {Node} */
const iff = (i, thens, elses = []) => ({ i, thens, elses });

/** The template of the model, and the exports by place. @param {C} c @param {number[]} at @param {any[]} x @returns {Node[]} */
function lower(c, at, x) {
	if (c.exports) x.push([at, Object.entries(c.exports)]);
	/** @param {Node[]} ns @param {number[]} at @returns {Node[]} */
	const nodes = (ns, at) =>
		ns.map((n, j) => {
			const here = [...at, j];
			if (n.c) return { comp: { props: n.props, script: n.c.script, body: lower(n.c, here, x) } };
			if (n.el) return n;
			return { iff: { i: n.i, thens: nodes(n.thens, [...here, 0]), elses: nodes(n.elses, [...here, 1]) } };
		});
	return nodes(c.body, at);
}

/** A node of the page: an element, a Text node or a comment (by i modulo 3). @param {number} i */
const user = (i) => ({ user: { i } });
/** The node of the root k at a place. @param {string} at such as '0:0.1' */
const own = (at) => ({ own: { k: Number(at.split(':')[0]), path: at.split(':')[1].split('.').map(Number) } });
/** @param {number} t @param {number} i @param {any} b @returns {Event} */
const put = (t, i, b = null) => ({ put: { t, x: user(i), b } });
/** @param {number} t @param {number} i @returns {Event} */
const take = (t, i) => ({ take: { t, x: user(i) } });
/** @param {number} k @param {number} t @param {C} c @param {any} a @param {number[]} props @returns {Event} */
const mount = (k, t, c, a = null, props = []) => ({ mount: { k, t, c, a, props } });
/** @param {number} i @returns {Event} */
const plain = (i) => ({ plain: { i } });
/** The value that mount returned. @param {number} k @returns {Value} */
const ret = (k) => ({ ret: { k } });
/** The value that bind:this gives. @param {string} at @returns {Value} */
const inst = (at) => ({ inst: own(at).own });
/** @param {Value} v @param {boolean} outro @returns {Event} */
const unmount = (v, outro = false) => ({ unmount: { v, outro } });
/** @param {Value} v @param {string} name @returns {Event} */
const call = (v, name) => ({ call: { v, name } });
/** @param {Value[]} vs @returns {Event} */
const look = (...vs) => ({ look: { vs } });
const flush = 'flush';
const finish = 'finish';

/** @param {Event} e @returns {any} */
function input(e) {
	if (typeof e === 'string') return e;
	const m = e.mount ?? e.hydrate;
	if (!m) return e;
	/** @type {any[]} */
	const x = [];
	const body = lower(m.c, [0], x);
	const { c, a, ...rest } = m;
	return { [e.mount ? 'mount' : 'hydrate']: { ...rest, ...(e.mount ? { a } : {}), script: c.script, body, x } };
}

/** @typedef {{ kids: any[][], log: any[], proms: boolean[], look: any }} Answer */
/** @param {{ dev?: boolean, targets?: number, events: Event[] }[]} programs @returns {Answer[][]} */
const model = (programs) =>
	JSON.parse(
		execFileSync(BIN, ['mount-run'], {
			input: JSON.stringify(programs.map((p) => ({ dev: !!p.dev, targets: p.targets ?? 1, events: p.events.map(input) }))),
			encoding: 'utf8',
			maxBuffer: 1 << 28
		})
	);

// ---- cases -----------------------------------------------------------------------------------------

/** A component without exports. @type {C} */
const LEAF = { script: [onMount(), onDestroy], body: [el] };
/** Blocks at the start, in the middle and at the end, and functions that switch them. @type {C} */
const BLOCKS = {
	script: [state(1), state(1), onDestroy],
	body: [iff(0, [el, iff(1, [el], [el, el])], [comp(LEAF)]), el, iff(1, [comp(LEAF), el])],
	exports: { off0: fn(write(0, 0)), on0: fn(write(0, 1)), off1: fn(write(1, 0)), on1: fn(write(1, 1)) }
};

/** @typedef {{ name: string, spec: string[], description: string, dev?: boolean, targets?: number, events: Event[] }} Case */

/** @type {Case[]} */
const cases = [
	{
		name: 'target-append',
		spec: ['component.mount.target'],
		description: 'Without an anchor the content is inserted after the existing child nodes of the target (elements, text, comments and the content of other roots); later updates of its blocks keep it between them and the nodes that the page appended afterwards',
		targets: 2,
		events: [put(0, 0), put(0, 1), put(0, 2), mount(0, 0, BLOCKS), put(0, 3), mount(1, 0, BLOCKS), mount(2, 1, LEAF), put(0, 4), flush, call(ret(0), 'off0'), call(ret(1), 'off1'), flush, call(ret(0), 'off1'), call(ret(0), 'on0'), flush]
	},
	{
		name: 'anchor',
		spec: ['component.mount.anchor'],
		description: 'With an anchor the content is inserted immediately before it: before the first, a middle and the last child node (an element, a Text node, a comment), and before a node of the content of another root; also after updates of the blocks of both roots',
		events: [
			put(0, 0), put(0, 1), put(0, 2),
			mount(0, 0, LEAF, user(0)),
			mount(1, 0, BLOCKS, user(1)),
			mount(2, 0, LEAF, user(2)),
			mount(3, 0, BLOCKS, own('1:0.1')),
			mount(4, 0, LEAF, own('0:0')),
			flush,
			call(ret(1), 'off0'), call(ret(3), 'off1'), flush,
			call(ret(1), 'on0'), call(ret(3), 'off0'), flush
		]
	},
	{
		name: 'unmount-keeps-others',
		spec: ['component.unmount'],
		description: 'unmount removes the nodes of the root and calls the teardowns and onDestroy callbacks of the instance and of all its descendants, also in blocks, before it returns; the nodes of the page and of other roots stay, also when a root that was mounted between the nodes of another root is unmounted',
		targets: 2,
		events: [
			put(0, 0),
			mount(0, 0, { script: [state(3), onMount(read(0)), onDestroy, effect(read(0))], body: [comp(BLOCKS), el, comp({ ...LEAF, body: [comp(LEAF)] })] }),
			put(0, 3),
			mount(1, 0, LEAF, own('0:0.1')),
			mount(2, 1, BLOCKS),
			flush,
			unmount(ret(1)),
			mount(3, 0, LEAF, own('0:0')),
			flush,
			unmount(ret(0)),
			call(ret(2), 'off0'), flush,
			unmount(ret(2)),
			unmount(ret(3)),
			flush
		]
	},
	{
		name: 'unmount-before-flush',
		spec: ['component.unmount'],
		description: 'If no flush has run the effects of the content, unmount removes the nodes and calls no teardown and no onDestroy callback; for content that has changed since the last flush it calls those of the instances that exist',
		events: [
			mount(0, 0, LEAF), unmount(ret(0)), flush,
			mount(1, 0, BLOCKS), flush, call(ret(1), 'off0'), unmount(ret(1)), flush,
			mount(2, 0, BLOCKS), flush, call(ret(2), 'off0'), flush, unmount(ret(2))
		]
	},
	{
		name: 'no-residue',
		spec: ['component.unmount.no-residue'],
		description: 'After mounts with and without an anchor, updates of the blocks, nodes that the page inserts and removes, and unmounts in another order, childNodes has exactly the nodes of the page, without a comment or an empty Text node',
		events: [
			put(0, 0), put(0, 1),
			mount(0, 0, BLOCKS), mount(1, 0, BLOCKS, user(1)), put(0, 2), mount(2, 0, BLOCKS), flush,
			call(ret(0), 'off0'), call(ret(1), 'off1'), call(ret(2), 'off0'), take(0, 0), put(0, 3, user(1)), flush,
			unmount(ret(1)), call(ret(0), 'on0'), flush, unmount(ret(0)), unmount(ret(2)),
			mount(3, 0, { script: [state(0)], body: [iff(0, [el])] }), unmount(ret(3)),
			mount(4, 0, { script: [state(0)], body: [iff(0, [el])] }, user(3)), unmount(ret(4))
		]
	},
	{
		name: 'promise',
		spec: ['component.unmount.promise', 'component.unmount.no-residue'],
		description: 'The promise that unmount returns is already resolved with undefined, for content without outros, for content whose outros are not requested, and for outro: true without an outro; while an outro plays it is pending, and the target has no other nodes when it has ended',
		events: [
			put(0, 0),
			mount(0, 0, LEAF), mount(1, 0, { script: [onDestroy], body: [fading] }), mount(2, 0, LEAF), mount(3, 0, { script: [onDestroy], body: [comp({ script: [onDestroy], body: [fading] })] }), flush,
			unmount(ret(0)), unmount(ret(1)), unmount(ret(2), true), unmount(ret(3), true), flush, finish
		]
	},
	...[true, false].map((dev) => ({
		name: dev ? 'not-mounted' : 'not-mounted-prod',
		spec: ['component.unmount.not-mounted', 'component.unmount.promise'],
		description: `unmount of a value that is not the exports of a mounted root does nothing and returns a resolved promise, ${dev ? 'with the warning lifecycle_double_unmount' : 'in production mode without a warning'}: the exports of a child instance, a second call for the same root, also while its outro plays, an object of the page, and undefined; the exports of the root that bind:this gives are those that mount returned`,
		dev,
		events: [
			mount(0, 0, { script: [onDestroy], body: [comp(LEAF), comp(LEAF)] }), mount(1, 0, { script: [onDestroy], body: [fading] }), plain(0), flush,
			unmount(inst('0:0.1')), unmount({ plain: { i: 0 } }), unmount('prim'),
			unmount(ret(0)), unmount(ret(0)), unmount(ret(0), true), unmount(inst('0:0.0')),
			unmount(ret(1), true), unmount(ret(1)), unmount(ret(1), true), flush, finish, unmount(ret(1))
		]
	})),
	(() => {
		/** @type {C} */
		const child = { script: [prop(0), state(5)], body: [iff(1, [el])], exports: { set: fn(write(1, 0), read(0), read(1)) } };
		/** @type {C} */
		const root = {
			script: [state(1), prop(0), onDestroy, effect(read(0))],
			body: [iff(0, [el], [el, el]), comp(child, 7), comp(child, 8)],
			exports: { answer: constant(42), show: fn(read(0), read(1)), hide: fn(write(0, 0), read(0)) }
		};
		return {
			name: 'returns-exports',
			spec: ['component.mount.returns'],
			description: 'mount returns the exports object of the root instance that it has created: its exported functions read and change the state of this instance and of no other, also of another root of the same component and after unmount',
			events: [
				mount(0, 0, root, null, [3]), mount(1, 0, root, null, [4]), flush,
				look(ret(0), ret(1), inst('0:0.1'), inst('1:0.2')),
				call(ret(0), 'answer'), call(ret(0), 'show'), call(ret(1), 'show'), call(ret(1), 'hide'), flush, call(ret(0), 'show'),
				call(inst('0:0.2'), 'set'), flush, unmount(ret(0)), call(ret(0), 'hide'), call(ret(0), 'show'), call(ret(1), 'show'), flush
			]
		};
	})(),
	{
		name: 'exports-objects',
		spec: ['component.instance.exports-object'],
		description: 'Every instance has an exports object, also of a component that exports nothing, and a different one from every other instance: of the same component in the same parent, in another root, and of the instance that a block creates again at the same place',
		events: [
			mount(0, 0, { script: [state(1)], body: [comp(LEAF), comp(LEAF), iff(0, [comp(LEAF), comp(BLOCKS)])], exports: { off: fn(write(0, 0)), on: fn(write(0, 1)) } }),
			mount(1, 0, LEAF), mount(2, 0, LEAF), flush,
			look(ret(0), ret(1), ret(2), inst('0:0.0'), inst('0:0.1'), inst('0:0.2.0.0'), inst('0:0.2.0.1'), inst('0:0.0')),
			call(ret(0), 'off'), flush, call(ret(0), 'on'), flush,
			look(inst('0:0.2.0.0'), inst('0:0.2.0.1'), inst('0:0.0'), ret(0), ret(1)),
			unmount(ret(1)), mount(3, 0, LEAF), flush, look(ret(1), ret(3))
		]
	}
];

// ---- random pages ----------------------------------------------------------------------------------

/** @param {number} seed */
function random(seed) {
	let s = seed * 2654435761;
	const next = () => {
		s = (s + 0x6d2b79f5) | 0;
		let t = Math.imul(s ^ (s >>> 15), 1 | s);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	const below = (/** @type {number} */ n) => Math.floor(next() * n);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[below(xs.length)];
	return { below, pick };
}

/** The event is chosen for the page that the model gives for the events before it. @param {number} seed @returns {Event[]} */
function randomEvents(seed) {
	const { below, pick } = random(seed);
	/** @type {C[]} */
	const pool = [LEAF];
	/** @param {number} depth @returns {Node[]} */
	const nodes = (depth) =>
		Array.from({ length: 1 + below(2) }, () =>
			pick([() => el, () => (below(2) ? fading : el), () => comp(pick(pool), below(2)), () => (depth ? iff(below(2), nodes(depth - 1), below(2) ? nodes(depth - 1) : []) : el), () => (depth ? iff(below(2), nodes(depth - 1), nodes(depth - 1)) : el)])()
		);
	for (let i = 0; i < 2; i++) {
		pool.push({
			script: [state(below(2)), prop(0), ...Array.from({ length: 1 + below(2) }, () => pick([onDestroy, onMount(read(below(2))), effect(read(below(2)))]))],
			body: nodes(2),
			exports: { a0: fn(write(0, 0)), a1: fn(write(0, 1), read(1)), b0: fn(write(1, 0)), b1: fn(write(1, 1)) }
		});
	}
	/** @type {Event[]} */
	const events = [put(0, 0), put(1, 1), put(0, 2)];
	let roots = 0;
	let users = 3;
	const last = () => /** @type {Answer} */ (model([{ targets: 2, events }])[0].at(-1));
	for (let i = 0; i < 13; i++) {
		const t = below(2);
		// Of the nodes of a root, only the first is used as an anchor: 5.59.2 removes foreign nodes that stand between
		// the nodes of a root together with it, which is implementation-defined (component.unmount).
		const seen = last().kids[t].filter((n) => n[0] === 'user' || (n[0] === 'own' && n[2].length === 1));
		const any = () => {
			const n = seen.length && below(3) ? pick(seen) : null;
			return n && (n[0] === 'user' ? user(n[1]) : { own: { k: n[1], path: n[2] } });
		};
		const mine = seen.filter((n) => n[0] === 'user');
		const mounting = () => [mount(roots++, t, pick(pool.slice(1)), any(), [below(2)])];
		const calling = () => {
			if (!roots) return mounting();
			const k = below(roots);
			// a1 reads a prop: what that gives after the destruction is implementation-defined (sec-readpropreference)
			const gone = events.some((e) => e.unmount?.v.ret?.k === k);
			return [call(ret(k), pick(gone ? ['a0', 'b0', 'b1'] : ['a0', 'a1', 'b0', 'b1'])), ...(below(3) ? [flush] : [])];
		};
		events.push(
			...pick([
				mounting, mounting, calling, calling, calling, calling,
				() => [put(t, users++, any())],
				() => (mine.length ? [take(t, pick(mine)[1])] : [flush]),
				() => [unmount(ret(below(roots + 1)), below(2) === 0)],
				() => (roots ? [unmount(ret(below(roots)), below(2) === 0)] : mounting()),
				() => [flush, finish]
			])()
		);
	}
	events.push(flush);
	for (let k = 0; k < roots; k++) events.push(unmount(ret(k), below(2) === 0));
	events.push(flush, finish);
	return events;
}

const EVERY = ['component.mount.target', 'component.mount.anchor', 'component.unmount', 'component.unmount.no-residue', 'component.unmount.promise', 'component.unmount.not-mounted'];
const RANDOM = Number(process.env.RANDOM_CASES ?? 8);
const SEED = Number(process.env.RANDOM_SEED ?? 1);
for (let i = 0; i < RANDOM; i++) {
	cases.push({
		name: `random-${i}`,
		spec: EVERY,
		description: 'Random mounts, with and without anchors, unmounts, updates of blocks, outros, and nodes of the page in two targets; at the end all roots are unmounted',
		targets: 2,
		events: randomEvents(SEED + i)
	});
}

const answers = model(cases);

// ---- the files -------------------------------------------------------------------------------------

const HEADER = `Generated by tools/lean-packages/15-components-09.js from the Lean model\n// (formal/lean/SvelteRender/Pkg15Components09*.lean, Annex D). Do not edit: regenerate.\n`;

const PAGE = `/** The exports objects that bind:this gives for the newest instance at each place. */
export const objects = new Map();

/** The function of \`bind:this\` for the instance at a place. */
export const bound = (at) => (value) => {
	if (value !== null) objects.set(at, value);
};

/** An empty target. */
export const element = () => document.createElement('div');

const nodes = [];

/** The node i of the page: an element, a Text node or a comment. */
export function node(i) {
	return (nodes[i] ??= [() => Object.assign(document.createElement('u'), { id: \`u\${i}\` }), () => document.createTextNode(\`u\${i}\`), () => document.createComment(\`u\${i}\`)][i % 3]());
}

/** The child nodes; without \`all\`, comments of the runtime and empty Text nodes are left out. */
export function children(target, all) {
	return Array.from(target.childNodes, (n) => (n.nodeType === 1 ? n.id : /^u\\d+$/.test(n.data) ? n.data : \`node of type \${n.nodeType}\`)).filter((s) => all || !s.startsWith('node'));
}

/** The node of the content at a place. */
export const at = (target, id) => Array.from(target.children).find((n) => n.id === id);

const seen = [];

/** The number of an object, in the order in which they are seen first, and its names. */
export function describe(value) {
	if (typeof value !== 'object' || value === null) return 'not an object';
	if (!seen.includes(value)) seen.push(value);
	return \`object \${seen.indexOf(value)}: \${Object.keys(value).filter((k) => !k.startsWith('$')).sort().join(' ')}\`;
}
`;

const SLOW = 'export const slow = () => ({ duration: 100, css: () => \'\' });\n';

/** @type {Map<string, string>} */
const files = new Map();

/** @param {Op[]} ops @returns {string[]} */
const opsCode = (ops) => ops.map((o) => (o.read ? `console.log(\`\${at}: x${o.read.i} is \${x${o.read.i}}\`);` : `x${o.write.i} = ${o.write.v};`));

/** The components of a test. @param {string} dir */
function writer(dir) {
	/** @type {Map<string, string>} */
	const names = new Map();
	/** The name of the file of a component. @param {C} c @param {string} [fixed] @returns {string} */
	return function component(c, fixed) {
		const key = JSON.stringify(c);
		const known = names.get(key);
		if (known) return known;
		const name = fixed ?? `C${names.size}`;
		names.set(key, name);
		const svelte = new Set();
		const page = new Set();
		const imports = new Set();
		const props = ['at'];
		/** @type {string[]} */
		const lines = [];
		let vars = 0;
		c.script.forEach((s, r) => {
			const [kind, a] = typeof s === 'string' ? [s, {}] : Object.entries(s)[0];
			if (kind === 'state') lines.push(`let x${vars++} = $state(${a.v});`);
			else if (kind === 'prop') props.push(`p${a.k}: x${vars++}`);
			else if (kind === 'now') lines.push(...opsCode(a.ops));
			else if (kind === 'onDestroy') {
				svelte.add('onDestroy');
				lines.push(`onDestroy(() => console.log(\`\${at}: teardown ${r}\`));`);
			} else {
				if (kind === 'onMount') svelte.add('onMount');
				lines.push(`${kind === 'onMount' ? 'onMount' : '$effect'}(() => {`, ...[`console.log(\`\${at}: callback ${r}\`);`, ...opsCode(a.body), `return () => console.log(\`\${at}: teardown ${r}\`);`].map((l) => `\t${l}`), '});');
			}
		});
		for (const [name, x] of Object.entries(c.exports ?? {})) {
			if (x.const) lines.push(`export const ${name} = ${x.const.v};`);
			else lines.push(`export function ${name}() {`, ...opsCode(x.fn.ops).map((l) => `\t${l}`), '}');
		}
		/** @param {Node[]} ns @param {string} at @returns {string[]} */
		const nodes = (ns, at) =>
			ns.flatMap((n, j) => {
				const place = `${at}.${j}`;
				if (n.c) {
					const child = component(n.c);
					imports.add(child);
					page.add('bound');
					return [`<${child} at="{at}${place}"${n.props.map((/** @type {number} */ v, /** @type {number} */ k) => ` p${k}={${v}}`).join('')} bind:this={() => null, bound(\`\${at}${place}\`)} />`];
				}
				if (n.el) {
					if (n.el.fade) page.add('slow');
					return [`<i id="{at}${place}"${n.el.fade ? ' out:slow' : ''}></i>`];
				}
				return [`{#if x${n.i}}`, ...nodes(n.thens, `${place}.0`).map((l) => `\t${l}`), ...(n.elses.length ? ['{:else}', ...nodes(n.elses, `${place}.1`).map((l) => `\t${l}`)] : []), '{/if}'];
			});
		const template = ['<b id={at}></b>', ...nodes(c.body, '')];
		const head = [
			...(svelte.size ? [`import { ${[...svelte].sort().join(', ')} } from 'svelte';`] : []),
			...(page.size ? [`import { ${[...page].sort().join(', ')} } from './page.js';`] : []),
			...[...imports].sort().map((i) => `import ${i} from './${i}.svelte';`)
		];
		const script = [...head, ...(head.length ? [''] : []), `let { ${props.join(', ')} } = $props();`, ...lines];
		files.set(`${dir}/${name}.svelte`, `<svelte:options runes={true} />\n\n<script>\n${script.map((l) => (l ? `\t${l}` : '')).join('\n')}\n</script>\n\n${template.join('\n')}\n`);
		return name;
	};
}

/** @param {any[]} l The lines of the log. */
function line([what, k, at, i, v]) {
	if (what === 'got') return `constant ${k}`;
	const place = `${k}:${at.join('.')}`;
	return what === 'read' ? `${place}: x${i} is ${v}` : `${place}: ${what === 'run' ? 'callback' : 'teardown'} ${i}`;
}

/** @param {any[]} n A child node. */
const label = (n) => (n[0] === 'user' ? `u${n[1]}` : `${n[1]}:${n[2].join('.')}`);

/** The descriptions of the objects of all `look` events. @param {Answer[]} answer */
function descriptions(answer) {
	/** @type {number[]} */
	const seen = [];
	return answer.map((a) =>
		a.look?.map((/** @type {any} */ o) => {
			if (!o) return 'not an object';
			if (!seen.includes(o.ref)) seen.push(o.ref);
			return `object ${seen.indexOf(o.ref)}: ${[...o.names].sort().join(' ')}`;
		})
	);
}

cases.forEach((t, c) => {
	const component = writer(t.name);
	const answer = answers[c];
	const looks = descriptions(answer);
	const targets = t.targets ?? 1;
	const used = new Set(['children', 'element']);
	const svelte = new Set();
	const roots = new Set();
	const place = (/** @type {any} */ n) => `${n.k}:${n.path.join('.')}`;
	/** @param {any} n @param {number} t */
	const nodeCode = (n, t) => {
		used.add(n.user ? 'node' : 'at');
		return n.user ? `node(${n.user.i})` : `at(targets[${t}], '${place(n.own)}')`;
	};
	/** @param {Value} v */
	const valueCode = (v) => {
		if (v === 'prim') return 'undefined';
		if (v.ret) return `apps[${v.ret.k}]`;
		if (v.plain) return `plain[${v.plain.i}]`;
		// bind:this gives no value for the root: its object is the one that mount returned
		if (v.inst.path.length === 1) return `apps[${v.inst.k}]`;
		used.add('objects');
		return `objects.get('${place(v.inst)}')`;
	};
	/** @type {string[]} */
	const steps = [];
	/** @type {string[]} */
	const calls = [];
	/** @type {string[]} */
	const expected = [];
	/** The callbacks of the promises, in the order in which they are called. @type {string[]} */
	const order = [];
	let time = 0;
	let warnings = 0;
	t.events.forEach((e, i) => {
		const a = answer[i];
		const before = i ? answer[i - 1].proms : [];
		const [kind, x] = typeof e === 'string' ? [e, {}] : Object.entries(e)[0];
		if (kind === 'flush') calls.push('flushSync();');
		else if (kind === 'finish') calls.push(`raf.tick(${(time += 1000)});`);
		else {
			calls.push(`instance.step(${steps.length});`);
			if (kind === 'put') steps.push(`targets[${x.t}].insertBefore(${nodeCode(x.x, x.t)}, ${x.b ? nodeCode(x.b, x.t) : 'null'})`);
			else if (kind === 'take') steps.push(`${nodeCode(x.x, x.t)}.remove()`);
			else if (kind === 'mount') {
				const name = component(x.c);
				roots.add(name);
				svelte.add('mount');
				const props = [`at: '${x.k}:0'`, ...x.props.map((/** @type {number} */ v, /** @type {number} */ k) => `p${k}: ${v}`)];
				steps.push(`(apps[${x.k}] = mount(${name}, { target: targets[${x.t}],${x.a ? ` anchor: ${nodeCode(x.a, x.t)},` : ''} props: { ${props.join(', ')} } }))`);
			} else if (kind === 'plain') steps.push(`(plain[${x.i}] = {})`);
			else if (kind === 'unmount') {
				svelte.add('unmount');
				steps.push(`settle(${before.length}, unmount(${valueCode(x.v)}${x.outro ? ', { outro: true }' : ''}))`);
				if (a.proms.at(-1)) order.push(`promise ${before.length}: undefined`);
				order.push(`after ${before.length}`);
			} else if (kind === 'call') {
				const constant = a.log.some((l) => l[0] === 'got');
				steps.push(constant ? `console.log(\`constant \${${valueCode(x.v)}.${x.name}}\`)` : `${valueCode(x.v)}.${x.name}()`);
			} else {
				used.add('describe');
				steps.push(`console.log([${x.vs.map(valueCode).join(', ')}].map(describe).join('; '))`);
			}
		}
		if (kind === 'finish') a.proms.forEach((p, j) => p && !before[j] && order.push(`promise ${j}: undefined`));
		const warned = a.log.filter((l) => l[0] === 'warn').length;
		warnings += warned;
		// the lines of each root, one root after the other, as in the test
		const root = (/** @type {any[]} */ l) => (l[0] === 'got' ? -1 : l[1]);
		const log = [...a.log.filter((l) => l[0] !== 'warn').sort((l, m) => root(l) - root(m)).map(line), ...(looks[i] ? [looks[i].join('; ')] : [])];
		// where no root is mounted, every child node is compared, also comments and empty Text nodes
		const all = a.kids.map((ns) => ns.every((n) => n[0] === 'user'));
		const title = typeof e === 'string' ? (e === 'flush' ? 'flushSync()' : 'the outros end') : steps.at(-1);
		expected.push(
			`\t// ${title}\n\t{ log: ${JSON.stringify(log)}, warnings: ${warned}, targets: ${JSON.stringify(a.kids.map((ns) => ns.filter((n) => n[0] !== 'extra').map(label)))}, all: ${JSON.stringify(all)} }`
		);
	});

	const lines = [
		...(svelte.size ? [`import { ${[...svelte].sort().join(', ')} } from 'svelte';`] : []),
		`import { ${[...used].sort().join(', ')} } from './page.js';`,
		...[...roots].sort().map((n) => `import ${n} from './${n}.svelte';`),
		'',
		`const targets = [${Array.from({ length: targets }, () => 'element()').join(', ')}];`,
		'const apps = [];',
		...(t.events.some((e) => e.plain) ? ['const plain = [];'] : []),
		...(order.length
			? [
					'const order = [];',
					'',
					'// the second callback is registered last, so it is called first exactly if the promise is still pending',
					'function settle(i, promise) {',
					'\tpromise.then((value) => order.push(`promise ${i}: ${value}`));',
					'\tPromise.resolve().then(() => order.push(`after ${i}`));',
					'}'
				]
			: []),
		'const steps = [',
		...steps.map((s, i) => `\t() => ${s}${i + 1 < steps.length ? ',' : ''}`),
		'];',
		'',
		'export const step = (i) => void steps[i]();',
		'export const show = (all) => targets.map((t, i) => children(t, all[i]));',
		...(order.length ? ['export const settled = () => order;'] : [])
	];
	files.set(`${t.name}/main.svelte`, `<svelte:options runes={true} />\n\n<script>\n${lines.map((l) => (l ? `\t${l}` : '')).join('\n')}\n</script>\n`);
	files.set(`${t.name}/page.js`, `// ${HEADER}\n${PAGE}${JSON.stringify(t.events).includes('"fade":true') ? `\n${SLOW}` : ''}`);
	files.set(
		`${t.name}/test.js`,
		`// ${HEADER}import { defineTest } from '#harness';

/** The lines of each root, one root after the other: in which order a flush visits the roots is not tested here. */
const byRoot = (lines) => {
	const root = (line) => Number(/^\\d+(?=:)/.exec(line)?.[0] ?? -1);
	return lines.sort((a, b) => root(a) - root(b));
};

/** For each step: what is logged, the number of warnings, and the child nodes of the targets; \`all\`: also comments and empty text. */
const expected = [
${expected.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(t.spec)},
	description: ${JSON.stringify(`${t.description} (generated from the Lean model; client mode only: the roots are mounted by calls of mount)`)},
	kind: 'runtime',
	modes: ['client'],
${t.dev ? '\tcompileOptions: { dev: true },\n' : ''}${warnings ? `\truntimeWarnings: Array(${warnings}).fill('lifecycle_double_unmount'),\n` : ''}
	${order.length ? 'async ' : ''}test({ instance, assert, logs, warnings, flushSync${calls.some((l) => l.startsWith('raf')) ? ', raf' : ''} }) {
		let i = 0;
		let warned = 0;
		const check = () => {
			const { all, ...rest } = expected[i];
			const actual = { log: byRoot(logs.splice(0)), warnings: warnings.length - warned, targets: instance.show(all) };
			warned = warnings.length;
			assert.deepEqual({ step: i, ...actual }, { step: i++, ...rest });
		};
${calls.map((l) => `\t\t${l}\n\t\tcheck();`).join('\n')}
${order.length ? `\t\tawait new Promise((resolve) => setTimeout(resolve));\n\t\tassert.deepEqual(instance.settled(), ${JSON.stringify(order)});\n` : ''}	}
});
`
	);
});

// ---- mount and hydrate by the harness ----------------------------------------------------------------

{
	/** @type {C} */
	const child = { script: [prop(0), onDestroy], body: [el], exports: { tell: fn(read(0)) } };
	/** @type {C} */
	const main = {
		script: [state(1), now(read(0)), effect(read(0))],
		body: [comp(child, 6), iff(0, [el, comp(child, 7)], [el])],
		exports: { answer: constant(42), hide: fn(write(0, 0), read(0)), show: fn(write(0, 1), read(0)) }
	};
	const uses = [look(ret(0)), call(ret(0), 'answer'), call(ret(0), 'hide'), flush, call(ret(0), 'show'), flush];
	const name = 'returns-exports-hydrate';
	// the harness flushes after mount and hydrate; the server output is adopted
	const [mounted, hydrated] = model([
		{ events: [mount(0, 0, main), flush, ...uses] },
		{ events: [{ put: { t: 0, x: { srv: { i: 0 } }, b: null } }, { hydrate: { k: 0, t: 0, c: main, props: [] } }, flush, ...uses] }
	]);
	const visible = (/** @type {Answer} */ a) => a.kids[0].filter((n) => n[0] !== 'extra').map(label);
	const result = (/** @type {Answer[]} */ as) => descriptions(as).map((d, i) => ({ log: [...as[i].log.map(line), ...(d ?? []).map((/** @type {string} */ l) => l.replace('object 0: ', ''))], target: visible(as[i]) }));
	if (JSON.stringify(result(mounted)) !== JSON.stringify(result(hydrated.slice(1)))) throw new Error('mount and hydrate differ in the model');
	const [first, second, ...rest] = result(mounted);
	writer(name)(main, 'main');
	files.set(`${name}/page.js`, `// ${HEADER}\n${PAGE}`);
	const code = ['console.log(Object.keys(instance).sort().join(" "));', 'console.log(`constant ${instance.answer}`);', 'instance.hide();', 'flushSync();', 'instance.show();', 'flushSync();'];
	files.set(
		`${name}/test.js`,
		`// ${HEADER}import { defineTest } from '#harness';
import { children } from './page.js';

/** What is logged by each step, and the elements in the target after it. */
const expected = [
${[{ log: [...first.log, ...second.log], target: second.target }, ...rest].map((e, i) => `\t// ${i ? code[i - 1] : 'mount or hydrate, and a flush'}\n\t${JSON.stringify(e)}`).join(',\n')}
];

export default defineTest({
	spec: ["component.mount.returns"],
	description: "mount and hydrate return the exports object of the root instance: the constants and functions that the component exports, and the functions act on the state of the instance whose nodes are in the target (generated from the Lean model)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	props: { at: '0:0' },

	test({ instance, target, assert, logs, flushSync }) {
		let i = 0;
		const check = () => assert.deepEqual({ step: i, log: logs.splice(0), target: children(target, false) }, { step: i, ...expected[i++] });
		check();
${code.map((l) => `\t\t${l}\n\t\tcheck();`).join('\n')}
	}
});
`
	);
}

// ---- write or compare --------------------------------------------------------------------------------

/** @param {string} dir @param {string} prefix @returns {string[]} */
function list(dir, prefix = '') {
	if (!fs.existsSync(dir)) return [];
	return fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? list(path.join(dir, e.name), `${prefix}${e.name}/`) : [`${prefix}${e.name}`]));
}

const count = new Set([...files.keys()].map((f) => f.split('/')[0])).size;
if (check) {
	const problems = [];
	for (const [name, text] of files) {
		const file = path.join(OUT, name);
		if (!fs.existsSync(file)) problems.push(`missing: ${name}`);
		else if (fs.readFileSync(file, 'utf8') !== text) problems.push(`different: ${name}`);
	}
	for (const name of list(OUT)) if (!files.has(name)) problems.push(`extra: ${name}`);
	if (problems.length) {
		console.error(`${NAME}: not up to date\n${problems.map((p) => `  ${p}`).join('\n')}`);
		process.exit(1);
	}
	console.log(`${NAME}: ${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		const file = path.join(OUT, name);
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, text);
	}
	console.log(`${NAME}: wrote ${count} tests`);
}
