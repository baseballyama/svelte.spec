#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-06) for `svelte:head` and title
 * elements on the client from the Lean model (formal/lean/SvelteRender/Pkg16SpecialElements06*.lean,
 * `svelte-model head-title`).
 *
 * A test mounts and hydrates a page and performs steps: assignments, flushes, mounts and unmounts of other
 * components into the same target, and insertions of elements into `document.head` by the test. After each flush it checks
 * - all elements of `document.head`, in order, and the elements of the target;
 * - `document.title`, and every assignment to it since the last flush.
 *
 * Whether the effect of a title element runs when state that it reads changes and its text does not is
 * implementation-defined (svelte-head.title.client-unchanged), and so is the order in which a flush traverses the
 * effect trees of different mounts (sec-resolveroots, Annex E). So the model runs each case with every
 * expression of a title read directly and with every one read through a derived, and for each with the
 * trees in the order of the mounts, in the reverse order, and rotated, so that each one is once the last. What differs
 * is not checked.
 *
 *   node tools/lean-packages/16-special-elements-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-16-special-elements-06';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');
const q = JSON.stringify;

/** @typedef {any} Expr */
/** @typedef {any} Node */
/** @typedef {any[]} Step */
/** @typedef {{ name: string, spec: string[], what: string, variables: any[], templates: Node[][], steps: Step[] }} Case */

// ---- shorthands for the input of the model -------------------------------------------------------
const UNDEF = { undefined: true };
const v = (/** @type {number} */ i) => ['var', i];
const item = ['item'];
const lit = (/** @type {any} */ x) => ['lit', x];
const eq = (/** @type {Expr} */ a, /** @type {Expr} */ b) => ['eq', a, b];
const cond = (/** @type {Expr} */ c, /** @type {Expr} */ a, /** @type {Expr} */ b) => ['cond', c, a, b];
const mod2 = (/** @type {Expr} */ a) => ['mod2', a];
const el = (/** @type {string} */ l, /** @type {Node[]} */ ...cs) => ['el', l, cs];
/** A title: strings and expressions. @param {any[]} ps */
const title = (...ps) => ['title', ps.map((p) => (typeof p === 'string' ? p : ['tag', p]))];
const iff = (/** @type {Expr} */ e, /** @type {Node[]} */ a, /** @type {Node[]} */ b = []) => ['if', e, a, b];
const each = (/** @type {Expr} */ e, /** @type {Node[]} */ ...cs) => ['each', e, cs];
const key = (/** @type {Expr} */ e, /** @type {Node[]} */ ...cs) => ['key', e, cs];
const comp = (/** @type {Node[]} */ ...cs) => ['comp', cs];
const dyn = (/** @type {Expr} */ e, /** @type {Node[][]} */ ...cs) => ['dyn', e, cs];
const head = (/** @type {Node[]} */ ...cs) => ['head', cs];
const FLUSH = ['flush'];
const set = (/** @type {number} */ i, /** @type {any} */ x) => ['set', i, x];

// ---- cases -----------------------------------------------------------------------------------------
const T = 'svelte-head.title.';
const H = 'svelte-head.client.';
const [CLIENT, SEVERAL, UNCHANGED, NULLISH, NO_RESET] = ['client', 'client-several', 'client-unchanged', 'nullish', 'no-reset'].map((x) => T + x);
const [INSERT, ORDER, DESTROY] = ['insert', 'order', 'destroy'].map((x) => H + x);

/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string[]} spec @param {string} what @param {any[]} variables @param {Node[][]} templates @param {Step[]} steps */
const add = (name, spec, what, variables, templates, steps) => void cases.push({ name, spec, what, variables, templates, steps });

add('nullish', [NULLISH, CLIENT], 'an expression tag of a title contributes nothing when its value is undefined or null, at first and after a change, and its String otherwise, also false, 0 and an object', [UNDEF, null, false, 'z'],
	[[head(title('a', v(0), 'b', v(1), 'c', v(2), v(3)))]],
	[set(0, 1), set(1, UNDEF), FLUSH, set(0, null), set(1, 0), set(2, null), FLUSH, set(0, false), set(1, ''), set(2, { object: 'obj' }), FLUSH, set(3, UNDEF), set(2, UNDEF), set(0, UNDEF), set(1, null), FLUSH]);
add('nullish-only', [NULLISH, CLIENT, UNCHANGED], 'a title whose only content is an expression tag is the empty String for undefined and null', [null, 0], [[head(title(v(0))), el('t')]],
	[set(0, 'x'), FLUSH, set(0, UNDEF), FLUSH, set(1, 1), FLUSH, set(0, 7), FLUSH, set(0, null), FLUSH]);
add('unchanged', [UNCHANGED, CLIENT, SEVERAL], 'the effect of a title does not run when only state that it does not read changes: state of another title, of a block next to it, and of the branch of its expression that is not evaluated; an assignment of the same value is not a change', [1, 'a', 'b', 'c', 1],
	[[head(title('one ', cond(v(0), v(1), v(2))), iff(v(4), [el('m')]), title('two ', v(3))), el('t')]],
	[set(2, 'B'), FLUSH, set(1, 'A'), FLUSH, set(4, 0), FLUSH, set(3, 'C'), FLUSH, set(1, 'A'), FLUSH, set(0, 0), FLUSH, set(1, 'x'), FLUSH, set(2, 'y'), set(4, 1), FLUSH]);
add('several', [SEVERAL, CLIENT], 'title elements of a svelte:head, of its blocks, and of nested components first run in the order of instantiation, the title elements of a fragment after its other nodes and svelte:head before the rest of a component; later the one that ran last wins', ['0', '0', '0', '0', 'pq'],
	[[
		comp(comp(head(title('D', v(3)))), head(title('C', v(2)), el('c')), el('p')),
		each(v(4), comp(head(title('E', item, v(1))))),
		head(title('A', v(0)), each(v(4), title('B', item, v(1))), el('a'))
	]],
	[set(0, '1'), FLUSH, set(2, '1'), FLUSH, set(0, '2'), set(3, '2'), FLUSH, set(1, '3'), FLUSH, set(1, '4'), set(0, '4'), set(2, '4'), FLUSH, set(4, 'prq'), FLUSH]);
add('several-in-head', [SEVERAL, ORDER], 'the title of the svelte:head of the main component comes after those of the components and blocks in that svelte:head, and before those of the other components', [1, 'x'],
	[[head(title('main ', v(1)), comp(head(title('inner'), el('i'))), iff(v(0), [title('block'), el('b')]), el('m')), iff(v(0), [], [comp(head(title('late ', v(1))))])]],
	[set(0, 0), FLUSH, set(1, 'y'), FLUSH, set(0, 1), FLUSH]);
add('mounts', [SEVERAL, INSERT, ORDER, DESTROY, NO_RESET], 'mounts into one target: each svelte:head comes after everything that document.head has at the time, also after elements of other programs; unmounting removes the head content of that instance only, and leaves document.title', [1, 'u'],
	[[head(el('a1'), title('main ', v(1)), el('a2')), el('ta')], [head(iff(v(0), [el('b1')], [el('b2'), el('b3')]), title('second')), el('tb')], [el('tc'), comp(head(el('c1')))]],
	[['host', 'h1'], ['mount', 1], FLUSH, ['host', 'h2'], ['host-first', 'h0'], ['mount', 2], FLUSH, set(0, 0), FLUSH, ['unmount', 1], FLUSH, ['mount', 1], ['mount', 2], FLUSH, set(1, 'w'), ['unmount', 2], FLUSH, ['unmount', 3], ['unmount', 4], FLUSH]);
add('pending-title', [NO_RESET, CLIENT, DESTROY], 'an instance that is destroyed before a flush never assigns its title, neither a first one nor a changed one', ['a', 1],
	[[head(title('main'))], [head(title('gone ', v(0)), el('m'))]],
	[['mount', 1], ['unmount', 1], FLUSH, ['mount', 1], FLUSH, set(0, 'b'), ['unmount', 2], FLUSH, set(0, 'c'), FLUSH]);
add('pending-blocks', [SEVERAL, CLIENT, UNCHANGED, NO_RESET], 'state changes between a mount and its first flush: a title element that the flush instantiates in a block runs when the traversal is at the block, so before a title element of the mount that comes after the block; one that the change destroys never runs; those of the mount that are left run in the order of instantiation', [0, 'a', 'p'],
	[[el('t')], [head(title('last ', v(1)), iff(v(0), [title('on ', v(1))], [title('off ', v(1))]), each(v(2), title('item ', item)), el('m'))]],
	[['mount', 1], set(0, 1), FLUSH, ['unmount', 1], FLUSH, ['mount', 1], set(1, 'b'), FLUSH, ['unmount', 2], ['mount', 1], set(2, 'qp'), set(0, 0), FLUSH, set(1, 'c'), FLUSH, ['unmount', 3], ['mount', 1], set(2, 'pq'), FLUSH, set(1, 'd'), FLUSH]);
add('in-place', [ORDER, INSERT, UNCHANGED], 'the content of each svelte:head stays between the content before and after it when its blocks change: an if block, a keyed each block that is reordered, a key block and an html element at the start and at the end', [0, 'abc', 1, 1],
	[[
		head(iff(v(0), [el('i1'), el('i2')]), el('x'), each(v(1), el('e'), iff(eq(item, v(3)), [el('sel')])), key(v(2), el('k')), title('T')),
		comp(head(each(v(1), iff(v(0), [el('n')], [el('o'), el('o2')])))),
		comp(head(el('last'), iff(v(0), [el('end')])))
	]],
	[set(0, 1), FLUSH, set(1, 'cab'), FLUSH, set(3, 'a'), set(2, 2), FLUSH, set(1, 'dbea'), set(0, 0), FLUSH, set(1, ''), FLUSH, set(1, 'a'), set(0, 1), FLUSH]);
add('destroy', [DESTROY, ORDER, NO_RESET], 'the head content of a component instance is removed when a block destroys it, with that of the components in it and in its svelte:head, also when it is in an element of the target; a new instance comes last; document.title stays', [1, 'ab', 0, 1],
	[[
		head(el('main'), title('main')),
		el('div', iff(v(0), [comp(el('t1'), head(el('p1'), comp(el('q'), head(el('q1')))), comp(head(el('r1')))), el('u')])),
		each(v(1), comp(head(title('item ', item), el('it'), iff(v(3), [el('in')])))),
		dyn(v(2), [head(el('d0'))], [el('d'), head(el('d1'), title('dyn'))])
	]],
	[set(0, 0), FLUSH, set(0, 1), FLUSH, set(1, 'b'), FLUSH, set(2, 1), FLUSH, set(2, 5), FLUSH, set(1, 'bca'), set(3, 0), FLUSH, set(0, 0), set(1, ''), set(2, 0), FLUSH]);
add('nested-heads', [ORDER, INSERT, DESTROY], 'components in svelte:head: their other nodes are in the content of that svelte:head, and their own svelte:head comes after it', [1, 1],
	[[head(el('a'), comp(el('b'), head(el('c'), comp(head(el('d')), el('e'))), el('f')), iff(v(0), [comp(head(el('g')), el('h'))]), el('i')), el('t', comp(head(el('j')), el('k')))]],
	[set(0, 0), FLUSH, set(0, 1), FLUSH]);
add('new-title-first-run', [SEVERAL, CLIENT, UNCHANGED], 'a title element that a later update instantiates runs then; a title that is still there does not run again, and the title that a destroyed branch had assigned stays', [0, 'a', 1],
	[[head(title('main ', v(1)), iff(v(0), [title('on ', v(1))], [title('off')])), key(v(2), comp(head(title('key ', v(2)))))]],
	[set(0, 1), FLUSH, set(0, 0), FLUSH, set(2, 2), FLUSH, set(1, 'b'), FLUSH, set(0, 1), set(2, 3), FLUSH, set(1, 'c'), FLUSH]);
add('text-change', [CLIENT, UNCHANGED, SEVERAL], 'a title is assigned again whenever its text changes, through a condition, a comparison and the item of an each block', [1, 'a', 'ab'],
	[[head(title(cond(eq(mod2(v(0)), lit(0)), lit('even '), lit('odd ')), v(1)), el('m')), each(v(2), el('p'))]],
	[set(0, 2), FLUSH, set(1, 'b'), FLUSH, set(0, 3), set(1, 'c'), FLUSH, set(2, 'ba'), FLUSH, set(1, UNDEF), FLUSH]);

// ---- random cases ----------------------------------------------------------------------------------
/** @param {number} seed */
function rng(seed) {
	let s = seed >>> 0;
	return () => {
		s = (s + 0x6d2b79f5) >>> 0;
		let t = s;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
const RANDOM = Number(process.env.RANDOM_CASES ?? 8);
/** @param {number} seed @returns {Case} */
function randomCase(seed) {
	const r = rng(seed * 15485863);
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const pick = (/** @type {any[]} */ xs) => xs[int(xs.length)];
	// variables: 0-1 conditions, 2-3 lists, 4 the key of a key block and of a dynamic component, 5-7 texts
	const LISTS = ['', 'a', 'ab', 'ba', 'abc', 'cab', 'bd', 'dcba'];
	let texts = 0;
	const text = () => pick([`t${texts++}`, `t${texts++}`, `t${texts++}`, texts++, null, UNDEF]);
	const value = (/** @type {number} */ i) => (i < 2 ? int(2) : i < 4 ? pick(LISTS) : i === 4 ? int(3) : text());
	let n = 0;
	const label = () => `n${n++}`;
	/** @param {number} d @param {boolean} it @returns {Expr} */
	const expr = (d, it) => {
		const k = int(d ? 6 : 4);
		if (k < 3) return v(5 + int(3));
		if (k === 3) return it ? item : v(5 + int(3));
		if (k === 4) return cond(v(int(2)), expr(0, it), expr(0, it));
		return lit(pick([null, UNDEF, 'l', 3]));
	};
	/** @param {number} d @param {boolean} it @param {boolean} inHead @returns {Node[]} */
	const list = (d, it, inHead) => {
		/** @type {Node[]} */
		const out = [];
		const count = d === 3 ? 2 + int(2) : 1 + int(2);
		for (let i = 0; i < count; i++) out.push(node(d, it, inHead));
		return out;
	};
	const aTitle = (/** @type {boolean} */ it) => title(label() + ' ', expr(1, it), ...(r() < 0.3 ? [' ', expr(1, it)] : []));
	/** @param {number} d @param {boolean} it @param {boolean} inHead @returns {Node[]} */
	const template = (d, it, inHead) => {
		const cs = list(d, it, inHead);
		const own = r() < 0.75 ? [head(...frag(d, it))] : [];
		cs.splice(int(cs.length + 1), 0, ...own);
		return cs;
	};
	/** The content of svelte:head or of a block in it. @param {number} d @param {boolean} it */
	const frag = (d, it) => {
		const cs = list(Math.min(d, 2), it, true).map((c) => (c[0] === 'if' || c[0] === 'each' || c[0] === 'key' ? [...c.slice(0, 2), ...c.slice(2).map((/** @type {Node[]} */ b) => (b.length && r() < 0.6 ? [...b, aTitle(it || c[0] === 'each')] : b))] : c));
		if (r() < 0.6) cs.splice(int(cs.length + 1), 0, aTitle(it));
		return cs;
	};
	/** @param {number} d @param {boolean} it @param {boolean} inHead @returns {Node} */
	function node(d, it, inHead) {
		if (d === 0) return el(label());
		const k = int(9);
		if (k === 0) return inHead ? el(label()) : el(label(), ...list(d - 1, it, false));
		if (k < 3) return iff(v(int(2)), list(d - 1, it, inHead), r() < 0.5 ? list(d - 1, it, inHead) : []);
		if (k < 5) return each(v(2 + int(2)), ...list(d - 1, true, inHead));
		if (k === 5) return key(v(4), ...list(d - 1, it, inHead));
		if (k === 6) return dyn(v(4), template(d - 1, it, inHead), template(d - 1, it, inHead));
		return comp(...template(d - 1, it, inHead));
	}
	const templates = [template(3, false, false)];
	const mounts = seed % 2 === 0;
	if (mounts) templates.push(template(2, false, false), template(2, false, false));
	let mounted = 0;
	/** @type {number[]} */
	const open = [];
	/** @type {Step[]} */
	const steps = [];
	for (let i = 0; i < 9; i++) {
		const k = int(10);
		if (k === 0) steps.push(['host', `h${i}`]);
		if (mounts && k < 5) steps.push(['mount', 1 + int(2)]), open.push(++mounted);
		if (mounts && k > 7 && open.length) steps.push(['unmount', open.splice(int(open.length), 1)[0]]);
		for (let j = int(3); j >= 0; j--) {
			const x = int(8);
			steps.push(set(x, value(x)));
		}
		steps.push(FLUSH);
	}
	return { name: `random-${seed}`, spec: [CLIENT, SEVERAL, INSERT, ORDER, DESTROY, NO_RESET], what: `a random page: svelte:head and title elements in blocks and nested components, with updates${mounts ? ' and mounts' : ''}`, variables: [0, 1, 2, 3, 4, 5, 6, 7].map(value), templates, steps };
}

// ---- the model -------------------------------------------------------------------------------------
/** The orders of the effect trees of the mounts `ms`, for all flushes. @type {((ms: number[]) => number[])[]} */
const ORDERS = [(ms) => ms, (ms) => [...ms].reverse(), ...[1, 2, 3, 4, 5, 6, 7, 8, 9].map((n) => (/** @type {number[]} */ ms) => [...ms.slice(n % (ms.length || 1)), ...ms.slice(0, n % (ms.length || 1))])];
/** The results of the steps for one choice of what is implementation-defined. @param {Case} x @param {string} first @param {boolean} memo @param {(ms: number[]) => number[]} order */
function run(x, first, memo, order) {
	/** @type {number[]} */
	let open = [];
	let mounts = 0;
	/** @type {Step[]} */
	const steps = [];
	for (const s of [[first, 0], FLUSH, ...x.steps]) {
		if (s[0] === 'mount' || s[0] === 'hydrate') open.push(mounts++);
		if (s[0] === 'unmount') open = open.filter((m) => m !== s[1]);
		if (s[0] === 'flush') steps.push(...order(open).map((m) => ['last', m]));
		steps.push(s);
	}
	const text = q({ variables: x.variables, templates: x.templates, steps });
	const out = JSON.parse(execFileSync(BIN, ['head-title'], { input: memo ? text.replaceAll('["tag",', '["memo",') : text, encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${x.name}: ${out.error}`);
	return out.steps.filter((/** @type {any} */ _, /** @type {number} */ i) => steps[i][0] !== 'last');
}
/** The results of a case, with null for what depends on something implementation-defined. @param {Case} x @param {string} first */
function results(x, first) {
	const [a, ...others] = [false, true].flatMap((memo) => ORDERS.slice(0, 1 + x.steps.filter((s) => s[0] === 'mount').length + (x.templates.length > 1 ? 1 : 0)).map((order) => run(x, first, memo, order)));
	for (const b of others) for (const [i, s] of a.entries()) for (const k of ['head', 'target', 'title', 'runs']) if (q(s[k]) !== q(b[i][k])) s[k] = null;
	return a;
}

/** @type {{ x: Case, client: any[], hydrate: any[] }[]} */
const all = [];
for (const x of cases) {
	const client = results(x, 'mount');
	const hydrate = results(x, 'hydrate');
	if (client.some((s) => !s.head || !s.target)) throw new Error(`${x.name}: the result is implementation-defined`);
	all.push({ x, client, hydrate });
}
for (let seed = 1, n = 0; n < RANDOM; seed++) {
	const x = randomCase(seed);
	if (n % 2 === 0 && !hydratable(x.templates[0])) continue;
	const client = results(x, 'mount');
	const last = client[client.length - 1];
	if (last.runs === null || client.filter((s) => s.runs?.length).length < 4 || client[1].head.length < 3 || client[1].head.length > 24) continue;
	const hydrate = results(x, 'hydrate');
	all.push({ x: { ...x, name: `random-${++n}` }, client, hydrate });
}

// ---- components ------------------------------------------------------------------------------------
/** A value as JavaScript. @param {any} x */
const js = (x) => (x?.undefined ? 'undefined' : x?.object ? `{ toString: () => ${str(x.object)} }` : typeof x === 'string' ? str(x) : q(x));
/** @param {string} x */
const str = (x) => `'${x.replaceAll('\\', '\\\\').replaceAll("'", "\\'")}'`;
/** @param {Expr} e @returns {string} */
function expr(e) {
	switch (e[0]) {
		case 'var': return `s.v${e[1]}`;
		case 'lit': return js(e[1]);
		case 'item': return 'k';
		case 'cond': return `${sub(e[1])} ? ${sub(e[2])} : ${sub(e[3])}`;
		case 'eq': return `${sub(e[1])} === ${sub(e[2])}`;
		case 'mod2': return `${sub(e[1])} % 2`;
		default: throw new Error(e[0]);
	}
}
/** @param {Expr} e */
const sub = (e) => (['cond', 'eq', 'mod2'].includes(e[0]) ? `(${expr(e)})` : expr(e));

/** The files of a case. @param {Case} x */
function components(x) {
	/** @type {Map<string, string>} */
	const out = new Map();
	let count = 0;
	/** @param {string} name @param {Node[]} template @param {boolean} item whether `k` is a prop @param {boolean} inHead @param {(imports: string[]) => string[]} script */
	const file = (name, template, item, inHead, script) => {
		/** @type {string[]} */
		const imports = [];
		/** @type {string[]} */
		const lines = [];
		/** @param {Node[]} body @param {boolean} it @param {boolean} meta */
		const child = (body, it, meta) => {
			const c = `C${++count}`;
			imports.push(`import ${c} from './${c}.svelte';`);
			file(c, body, it, meta, () => [`let { ${it ? 's, k' : 's'} } = $props();`]);
			return { c, props: it ? '{s} {k}' : '{s}' };
		};
		/** @param {Node[]} ns @param {string} tab @param {boolean} it @param {boolean} meta @returns {string} */
		const nodes = (ns, tab, it, meta) => ns.map((n) => node(n, tab, it, meta)).join('');
		/** @param {Node} n @param {string} tab @param {boolean} it @param {boolean} meta @returns {string} */
		const node = (n, tab, it, meta) => {
			const inner = (/** @type {Node[]} */ ns, i = it, m = meta) => nodes(ns, tab + '\t', i, m);
			switch (n[0]) {
				case 'el':
					if (meta) return `${tab}<meta name="${n[1]}" />\n`;
					return n[2].length ? `${tab}<div title="${n[1]}">\n${inner(n[2])}${tab}</div>\n` : `${tab}<p title="${n[1]}"></p>\n`;
				case 'title': return `${tab}<title>${n[1].map((/** @type {any} */ p) => (typeof p === 'string' ? p : `{${expr(p[1])}}`)).join('')}</title>\n`;
				case 'if': return `${tab}{#if ${expr(n[1])}}\n${inner(n[2])}${n[3].length ? `${tab}{:else}\n${inner(n[3])}` : ''}${tab}{/if}\n`;
				case 'each': return `${tab}{#each [...${expr(n[1])}] as k (k)}\n${inner(n[2], true)}${tab}{/each}\n`;
				case 'key': return `${tab}{#key ${expr(n[1])}}\n${inner(n[2])}${tab}{/key}\n`;
				case 'comp': {
					const { c, props } = child(n[1], it, meta);
					return `${tab}<${c} ${props} />\n`;
				}
				case 'dyn': {
					const cs = n[2].map((/** @type {Node[]} */ b) => child(b, it, meta));
					const d = `D${++count}`;
					lines.push(`const ${d} = $derived([${cs.map((/** @type {any} */ c) => c.c).join(', ')}][${expr(n[1])}]);`);
					return `${tab}<${d} ${it ? '{s} {k}' : '{s}'} />\n`;
				}
				case 'head': return `${tab}<svelte:head>\n${inner(n[1], it, true)}${tab}</svelte:head>\n`;
				default: throw new Error(n[0]);
			}
		};
		const markup = nodes(template, '', item, inHead);
		out.set(`${name}.svelte`, `<script>\n${[...script(imports), ...lines].map((l) => (l ? `\t${l}\n` : '\n')).join('')}</script>\n\n${markup}`.replace('<script>\n', `<script>\n${imports.map((l) => `\t${l}\n`).join('')}`));
	};
	const others = x.templates.slice(1).map((t, i) => (file(`Other${i + 1}`, t, false, false, () => ['let { s } = $props();']), `Other${i + 1}`));
	const has = (/** @type {string} */ k) => x.steps.some((s) => s[0] === k);
	file('main', x.templates[0], false, false, (imports) => {
		if (has('mount')) {
			imports.unshift(`import { mount, unmount } from 'svelte';`);
			for (const o of others) imports.push(`import ${o} from './${o}.svelte';`);
		}
		return [
			`const s = $state({ ${x.variables.map((a, i) => `v${i}: ${js(a)}`).join(', ')} });`,
			'export const page = {',
			`\tset: (i, value) => void (s[\`v\${i}\`] = value)${has('mount') ? ',' : ''}`,
			...(has('mount') ? [`\tmount: (i, target) => mount([${others.join(', ')}][i - 1], { target, props: { s } }),`, '\tunmount'] : []),
			'};'
		];
	});
	return out;
}

/** What `document.title` gives for a title that was assigned (HTML: ASCII white space is stripped and collapsed). @param {string} x */
const shown = (x) => x.replace(/[\t\n\f\r ]+/g, ' ').replace(/^ | $/g, '');

/**
 * Whether a template can be hydrated by the reference. It cannot if a component in `svelte:head` has a
 * `svelte:head` (its marker, which the hydration of the outer content is at, is removed) or if the items of an
 * each block have nodes in `document.head` only (Annex F, sec-annex-f-head-each). @param {Node[]} ns
 */
function hydratable(ns) {
	const all = (/** @type {Node[]} */ xs) => xs.flatMap((/** @type {Node} */ n) => [n, ...all(children(n))]);
	const children = (/** @type {Node} */ n) => (n[0] === 'title' ? [] : n[0] === 'dyn' ? n[2].flat() : n[0] === 'if' ? [...n[2], ...n[3]] : n[n.length - 1]);
	const empty = (/** @type {Node} */ n) => n[0] === 'head' || n[0] === 'title' || (n[0] === 'comp' && n[1].every(empty));
	return all(ns).every((n) => !(n[0] === 'head' && all(n[1]).some((m) => m[0] === 'head')) && !(n[0] === 'each' && n[2].every(empty)));
}

// ---- tests -----------------------------------------------------------------------------------------
/** @param {{ x: Case, client: any[], hydrate: any[] }} c */
function test({ x, client, hydrate }) {
	/** @type {string[]} */
	const lines = [];
	let modes = false;
	const both = (/** @type {any} */ a, /** @type {any} */ b) => {
		if (q(a) === q(b) || !hydratable(x.templates[0])) return lits(a);
		modes = true;
		return `mode === 'hydrate' ? ${lits(b)} : ${lits(a)}`;
	};
	const lits = (/** @type {any} */ a) => (Array.isArray(a) ? `[${a.map(str).join(', ')}]` : str(a));
	/** @type {string[] | null} */
	let runs = [];
	let targetSeen = '';
	const state = (/** @type {number} */ i, /** @type {string} */ when) => {
		const a = client[i];
		const b = hydrate[i];
		if (a.head && b.head) lines.push(`assert.deepEqual(head(), ${both(a.head, b.head)}, 'head ${when}');`);
		if (a.target && q(a.target) !== targetSeen) lines.push(`assert.deepEqual(body(), ${both(a.target, b.target)}, 'target ${when}');`);
		targetSeen = q(a.target);
		if (a.title !== null && b.title !== null) lines.push(`assert.equal(document.title, ${both(shown(a.title), shown(b.title))}, 'title ${when}');`);
		if (i > 1) lines.push(runs ? `assert.deepEqual(titles.splice(0), ${lits(runs)}, 'assignments of document.title ${when}');` : 'titles.length = 0; // implementation-defined');
		runs = [];
	};
	state(1, 'at first');
	lines.push(
		'const titles = [];',
		"const { get, set } = Object.getOwnPropertyDescriptor(window.Document.prototype, 'title');",
		"Object.defineProperty(document, 'title', { configurable: true, get, set(value) { titles.push(String(value)); set.call(this, value); } });",
		'try {'
	);
	let mounts = 1;
	let flushes = 0;
	const start = lines.length;
	x.steps.forEach((s, n) => {
		const i = n + 2;
		runs = runs && client[i].runs && [...runs, ...client[i].runs];
		if (s[0] === 'set') lines.push(`page.set(${s[1]}, ${js(s[2])});`);
		else if (s[0] === 'mount') lines.push(`const m${mounts++} = page.mount(${s[1]}, target);`);
		else if (s[0] === 'unmount') lines.push(`page.unmount(m${s[1]});`);
		else if (s[0] === 'host') lines.push(`document.head.append(meta('${s[1]}'));`);
		else if (s[0] === 'host-first') lines.push(`document.head.prepend(meta('${s[1]}'));`);
		else {
			lines.push('flushSync();');
			state(i, `after flush ${++flushes}`);
		}
	});
	for (let i = start; i < lines.length; i++) lines[i] = '\t' + lines[i];
	/** @type {number[]} */
	const left = [];
	for (const s of x.steps) if (s[0] === 'mount') left.push(left.length + 1);
	const open = left.filter((m) => !x.steps.some((s) => s[0] === 'unmount' && s[1] === m));
	for (const m of open) lines.push(`\tpage.unmount(m${m});`);
	lines.push('} finally {', '\tdelete document.title;', '}');
	const host = x.steps.some((s) => s[0].startsWith('host'));
	const pre = [
		'const { page } = instance;',
		"const head = () => [...document.head.children].map((e) => (e.localName === 'title' ? 'title' : e.name));",
		'const body = () => [...target.children].map((e) => e.title);',
		...(host ? ["const meta = (name) => Object.assign(document.createElement('meta'), { name });"] : [])
	];
	const server = client[0].server;
	const clientOnly = !hydratable(x.templates[0]);
	const args = ['target', 'assert', 'window', 'document', 'flushSync', 'instance', ...(modes ? ['mode'] : [])];
	return (
		'// Generated by tools/lean-packages/16-special-elements-06.js from the Lean model of svelte:head and title elements\n' +
		'// (formal/lean/SvelteRender/Pkg16SpecialElements06*.lean, Annex D). Do not edit: regenerate.\n' +
		"import { defineTest } from '#harness';\n\n" +
		`export default defineTest({\n\tspec: ${q(x.spec)},\n\tdescription: ${q(`${x.what} (generated from the Lean model)`)},\n\tkind: 'runtime',\n${clientOnly ? "\tmodes: ['client', 'server'], // the reference does not hydrate this page\n" : ''}\tcompileOptions: { runes: true },\n\n` +
		`\ttestServer({ head, assert }) {\n\t\tassert.deepEqual([...head.matchAll(/<title>(.*?)<\\/title>/g)].map((m) => m[1]), ${server === null ? '[]' : lits([server])}, 'title of the server output');\n\t},\n\n` +
		`\ttest({ ${args.join(', ')} }) {\n${[...pre, ...lines].map((l) => `\t\t${l}\n`).join('')}\t}\n});\n`
	);
}

// ---- output ----------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
for (const c of all) {
	for (const [name, text] of components(c.x)) files.set(`${c.x.name}/${name}`, text);
	files.set(`${c.x.name}/test.js`, test(c));
}

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const file of present) if (!files.has(file)) problems.push(`extra: ${file}`);
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${file}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${all.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, content);
	}
	console.log(q({ tests: all.length }));
}
