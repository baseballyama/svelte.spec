#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-pkg-19-custom-elements-06 from the Lean
// model of formal/lean/SvelteElements/Pkg19CustomElements06*.lean: the environment in which a custom
// element host creates and destroys its instance (Annex D.12).
//
//   node tools/lean-packages/19-custom-elements-06.js [--check] [--model "<command>"]
//
// A host test is a custom element component and a program: child nodes, attributes, properties,
// connections, microtasks, flushes, and writes to the state of the component. The model gives, after
// every step, the child nodes of the element and of its shadow root, what the scripts, effects and
// teardowns logged, the keys of the props objects, `$host()` and the intro transitions that ran. A page
// test creates instances in several root nodes and compares their style sheets.
// The scenarios in `HOSTS` and `PAGES` each aim at some requirements; the others are random.
// `--model` is a shell command that reads the JSON input on stdin (default:
// formal/lean/.lake/build/bin/svelte-model elements-pkg-19-custom-elements-06).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const KEY = '19-custom-elements-06';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const outDir = path.join(root, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
const modelArg = args.indexOf('--model');
const model =
	modelArg >= 0
		? args[modelArg + 1]
		: path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements-pkg-' + KEY;
const RANDOM_HOSTS = 6;
const RANDOM_INTROS = 4;

/** mulberry32 */
function rngOf(s) {
	let a = s >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p
	};
}

/** A value code of the model (`Val.ofCode`) as JavaScript source. */
function jsOf(code) {
	if (code === 'u') return 'undefined';
	if (code === 'n') return 'null';
	if (code === 'true' || code === 'false') return code;
	if (code.startsWith('i:')) return code.slice(2);
	if (code.startsWith('s:')) return JSON.stringify(code.slice(2));
	throw new Error('bad code ' + code);
}

/* ------------------------------------------------------------------ steps */

const attr = (name, value) => ({ op: 'setAttr', name, value });
const removeAttr = (name) => ({ op: 'removeAttr', name });
const prop = (name, value) => ({ op: 'setProp', name, value });
const assign = (name, value) => ({ op: 'assign', name, value });
/** `tick`: the microtasks pending now; `settle`: all of them; `flush`: `flushSync()`. */
const [connect, disconnect, tick, settle, flush] = ['connect', 'disconnect', 'tick', 'settle', 'flush'].map((op) => ({ op }));
const text = { op: 'append', node: 'text' };
const comment = { op: 'append', node: 'comment' };
const child = (slot) => ({ op: 'append', node: 'el', ...(slot === undefined ? {} : { slot }) });
const remove = (k) => ({ op: 'removeChild', k });
/** The branch `value` of the block `k` of `life`, and the value of the variable `k` of `prog`. */
const key = (k, value) => ({ op: 'key', k, ...(value === null ? {} : { value }) });
const write = (k, value) => ({ op: 'write', k, value });

const comp = (script, ...body) => ({ comp: { script, body } });
const slotOf = (s, ...alts) => ({ slot: { s, alts } });
const dir = (global) => ({ in: true, out: false, global, fn: 99 });
const el = (id, dirs, ...kids) => ({ el: id, dirs, kids });
const ifb = (id, v, ...kids) => ({ if: id, var: v, kids });
const keyb = (id, v, ...kids) => ({ key: id, var: v, kids });
const each = (id, v, ...body) => ({ each: id, var: v, body });

/* ------------------------------------------------------------------ directed scenarios */

const LIFE = comp(
	[['log'], ['effect', true], ['onMount', true], ['onDestroy'], ['pre']],
	comp([['onDestroy'], ['log'], ['effect', false], ['onMount', false]], comp([['effect', true], ['log']])),
	slotOf(0, comp([['log'], ['onMount', true], ['onDestroy']]), comp([['effect', true], ['onDestroy']]))
);

/** @type {Array<any>} */
const HOSTS = [
	{
		name: 'target-shadow',
		spec: ['ce.lifecycle.target', 'ce.lifecycle.destroy', 'ce.lifecycle.host'],
		shadow: true,
		declared: [{ name: 'a', fallback: 's:f' }],
		body: [{ text: 'x ' }, { prop: 'a' }, { slot: 'default', fallback: 'none' }, { slot: 'n', fallback: 'other' }],
		steps: [text, child('n'), connect, tick, settle, child(), prop('a', 's:g'), disconnect, settle, remove(0), connect, settle]
	},
	{
		// the nodes of the instance come after the child nodes that the element has when it is created
		name: 'target-none',
		spec: ['ce.lifecycle.target', 'ce.lifecycle.destroy', 'ce.lifecycle.host'],
		declared: [{ name: 'a', fallback: 's:f' }],
		body: [{ text: 'x ' }, { prop: 'a' }, { slot: 'n', fallback: 'other' }, { slot: 'm', fallback: 'in place' }],
		steps: [
			text,
			child('n'),
			connect,
			comment,
			tick,
			child('m'),
			prop('a', 's:g'),
			remove(0),
			disconnect,
			settle,
			text,
			connect,
			settle,
			disconnect,
			settle
		]
	},
	{
		// the element is in the template of a component that sets `k`; the branch of the block is created
		// later, by an effect of the hosted instance
		name: 'no-context',
		spec: ['ce.lifecycle.no-context'],
		shadow: true,
		outer: [[['k', 1], ['j', 5]]],
		body: [{ text: 'x' }],
		life: comp(
			[['get', 'k'], ['has', 'k'], ['all'], ['set', 'j', 2], ['get', 'j']],
			comp([['get', 'k'], ['get', 'j'], ['all'], ['set', 'k', 3], ['has', 'k']], comp([['get', 'k'], ['all']])),
			slotOf(0, comp([['has', 'k'], ['get', 'k'], ['get', 'j'], ['all']]))
		),
		steps: [connect, settle, key(0, 0), flush, disconnect, settle, connect, settle]
	},
	{
		// scripts and templates of all components at the creation, the effects at the microtask flush
		name: 'no-flush-microtask',
		spec: ['ce.lifecycle.no-flush', 'ce.lifecycle.destroy'],
		shadow: true,
		body: [{ text: 'x' }],
		life: LIFE,
		keys0: { 0: 0 },
		steps: [connect, tick, settle, key(0, 1), settle, disconnect, connect, settle, key(0, null), disconnect, settle, connect, tick, settle]
	},
	{
		// an explicit flushSync() directly after the creation; a write that is pending at the disconnection
		name: 'no-flush-sync',
		spec: ['ce.lifecycle.no-flush', 'ce.lifecycle.destroy'],
		body: [{ text: 'x' }],
		life: LIFE,
		keys0: { 0: 1 },
		steps: [text, connect, tick, flush, settle, disconnect, key(0, 0), settle]
	},
	{
		// the component writes to its state between the creation and the first flush
		name: 'no-flush-write',
		spec: ['ce.lifecycle.no-flush', 'ce.lifecycle.destroy'],
		shadow: true,
		body: [{ text: 'x' }],
		life: LIFE,
		keys0: { 0: 0 },
		steps: [connect, tick, key(0, 1), text, flush, key(0, 0), disconnect, settle, connect, tick, key(0, null), settle, disconnect, settle]
	},
	{
		// a write through the accessor of a declared prop flushes the instance that was just created
		name: 'no-flush-accessor',
		spec: ['ce.lifecycle.no-flush'],
		shadow: true,
		declared: [{ name: 'a', fallback: 's:f' }],
		body: [{ prop: 'a' }],
		life: LIFE,
		steps: [connect, tick, attr('id', 'x'), prop('a', 's:g'), settle]
	},
	{
		name: 'reserved-rest',
		spec: ['ce.lifecycle.reserved', 'ce.lifecycle.host'],
		shadow: true,
		config: [{ name: 'cfg' }, { name: 'late' }],
		declared: [{ name: 'a' }],
		body: [{ prop: 'a' }, { prop: 'id' }, { slot: 'default' }, { slot: 'n' }, { children: true }],
		steps: [
			text,
			child('n'),
			attr('id', 'i'),
			attr('data-x', ''),
			attr('a', '1'),
			prop('cfg', 'i:3'),
			connect,
			tick,
			settle,
			prop('late', 's:l'),
			settle
		]
	},
	{
		// `let props = $props()` contains `children`, and nothing of the slots without default content
		name: 'reserved-identifier',
		spec: ['ce.lifecycle.reserved', 'ce.lifecycle.host'],
		identifier: true,
		config: [{ name: 'cfg' }],
		body: [{ slot: 'default' }, { slot: 'n' }],
		steps: [child('n'), attr('id', 'i'), prop('cfg', 'n'), connect, settle, disconnect, settle, comment, connect, settle]
	},
	{
		name: 'reserved-legacy',
		spec: ['ce.lifecycle.reserved', 'ce.slot.children'],
		legacy: true,
		shadow: true,
		config: [{ name: 'cfg' }],
		declared: [{ name: 'a' }],
		body: [{ prop: 'a' }, { slot: 'default' }, { slot: 'n' }],
		steps: [text, child('n'), attr('id', 'i'), attr('a', '1'), prop('cfg', 'i:3'), connect, settle]
	},
	{
		// provided for text, kept when the element has no child nodes any more
		name: 'children-render',
		spec: ['ce.slot.children', 'ce.lifecycle.reserved'],
		shadow: true,
		declared: [{ name: 'children' }],
		body: [{ slot: 'default', fallback: 'f' }, { text: '|' }, { children: true }, { prop: 'children' }],
		steps: [text, connect, settle, remove(0), disconnect, settle, connect, settle, disconnect, settle, connect, settle]
	},
	{
		// not provided at the first creation, provided at the second
		name: 'children-later',
		spec: ['ce.slot.children'],
		declared: [{ name: 'children' }],
		body: [{ slot: 'default', fallback: 'f' }, { text: '|' }, { children: true }, { prop: 'children' }],
		steps: [child('n'), connect, settle, child(''), disconnect, settle, connect, settle]
	},
	{
		// a falsy stored value is replaced, also a value stored before a later creation
		name: 'children-falsy',
		spec: ['ce.slot.children'],
		shadow: true,
		config: [{ name: 'children' }],
		declared: [{ name: 'children' }],
		body: [{ slot: 'default' }, { children: true }, { prop: 'children' }],
		steps: [comment, prop('children', 'n'), connect, settle, disconnect, settle, prop('children', 'u'), connect, settle]
	},
	{
		// a falsy stored value stays without a child node for the default slot, and is replaced later
		name: 'children-falsy-kept',
		spec: ['ce.slot.children'],
		shadow: true,
		config: [{ name: 'children' }],
		declared: [{ name: 'children' }],
		body: [{ slot: 'default' }, { slot: 'n' }, { children: true }, { prop: 'children' }],
		steps: [child('n'), prop('children', 'n'), connect, settle, disconnect, settle, comment, connect, settle, remove(1), disconnect, settle, connect, settle]
	},
	{
		// a truthy stored value stays
		name: 'children-truthy',
		spec: ['ce.slot.children'],
		shadow: true,
		config: [{ name: 'children' }],
		declared: [{ name: 'children' }],
		body: [{ slot: 'default' }, { prop: 'children' }],
		steps: [text, prop('children', 's:mine'), connect, settle]
	},
	{
		// the template has no default slot element
		name: 'children-no-default-slot',
		spec: ['ce.slot.children', 'ce.lifecycle.reserved'],
		shadow: true,
		declared: [{ name: 'children' }],
		body: [{ slot: 'n', fallback: 'f' }, { children: true }, { prop: 'children' }],
		steps: [text, child('n'), connect, settle]
	},
	{
		name: 'children-legacy',
		spec: ['ce.slot.children', 'ce.lifecycle.reserved'],
		legacy: true,
		declared: [{ name: 'children' }, { name: 'a', fallback: 's:f' }],
		body: [{ slot: 'default', fallback: 'f' }, { prop: 'children' }],
		steps: [attr('id', 'i'), connect, settle, text, disconnect, settle, connect, settle]
	},
	{
		// two attempts fail, the third one creates the instance
		name: 'creation-error',
		spec: ['ce.lifecycle.creation-error'],
		shadow: true,
		declared: [{ name: 'a' }],
		body: [{ prop: 'a' }, { slot: 'default' }],
		life: LIFE,
		keys0: { 0: 0 },
		fails: ['script', 'template'],
		steps: [text, attr('a', '1'), connect, tick, settle, flush, prop('a', 's:2'), disconnect, settle, connect, settle, disconnect, settle, connect, settle]
	},
	{
		// the template throws after the scripts ran; the child nodes of the element stay
		name: 'creation-error-template',
		spec: ['ce.lifecycle.creation-error'],
		body: [{ text: 'x' }, { slot: 'n', fallback: 'f' }],
		life: LIFE,
		fails: ['template'],
		steps: [text, child('n'), connect, settle, disconnect, connect, settle, disconnect, settle]
	},
	{
		// nothing plays at the creation; then the local intros of the new content itself and the global
		// ones at any depth
		name: 'no-intro',
		spec: ['ce.lifecycle.no-intro'],
		shadow: true,
		prog: [
			el(1, [dir(false)]),
			el(2, [dir(true)], ifb(3, 0, el(4, [dir(false)]), el(5, [dir(true)]))),
			ifb(6, 1, el(7, [dir(false)], el(8, [dir(true)])), ifb(9, 0, el(10, [dir(false)]), el(11, [dir(true)]))),
			each(12, 2, el(13, [dir(true)]), el(14, [dir(false)]))
		],
		env: [[0, [1]], [1, []], [2, [1]]],
		steps: [connect, tick, settle, write(1, [1]), settle, write(2, [1, 2]), flush, write(0, []), flush, write(0, [1]), flush]
	},
	{
		// the first flush of the instance already shows new content
		name: 'no-intro-first-flush',
		spec: ['ce.lifecycle.no-intro'],
		prog: [ifb(1, 0, el(2, [dir(true)])), keyb(3, 1, el(4, [dir(false)]), ifb(5, 2, el(6, [dir(true)]), el(7, [dir(false)])))],
		env: [[0, []], [1, [1]], [2, [1]]],
		steps: [connect, tick, write(0, [1]), flush, write(1, [2]), settle]
	}
];

/** The ancestors of the containers: `s0` and `s1` are the shadow roots of two plain elements, `s1`'s
 *  element is inside a node of `s0`; `doc` is a node of the document. */
const PLACES = { doc: ['node'], s0: [0, 'node'], s1: [1, 'node', 0, 'node'] };
const host = (comp, k, place) => ({ op: 'host', comp, k, place });
const mounted = (comp, place) => ({ op: 'mount', comp, place });

const PAGES = [
	{
		name: 'css-external',
		css: 'external',
		// component 0 attaches a shadow root, 1 does not, 2 has no style sheet, 3 has the option in the source
		sheets: [{ hash: 'a', shadow: true }, { hash: 'b' }, { shadow: true }, { hash: 'd', injected: true }],
		ops: [
			host(1, 10, 's0'),
			flush,
			host(0, 11, 'doc'),
			host(0, 12, 's0'),
			host(2, 13, 'doc'),
			flush,
			host(1, 14, 's0'),
			host(1, 15, 's1'),
			flush,
			mounted(0, 'doc'),
			mounted(0, 'doc'),
			host(3, 16, 'doc'),
			flush,
			host(1, 17, 'doc'),
			mounted(0, 's1'),
			flush
		]
	},
	{
		name: 'css-injected',
		css: 'injected',
		sheets: [{ hash: 'a', shadow: true, injected: true }, { hash: 'b', injected: true }],
		ops: [mounted(1, 's1'), host(1, 10, 's1'), host(0, 11, 's1'), flush, host(1, 12, 'doc'), host(1, 13, 'doc'), mounted(0, 'doc'), flush]
	}
];

/* ------------------------------------------------------------------ random scenarios */

const CODES = ['u', 'n', 's:x', 's:', 'i:0', 'i:4', 'true'];

/** A tree of components with random statements; a block only at the top. */
function randomLife(rng, depth) {
	const stmt = () =>
		rng.pick([['log'], ['pre'], ['effect', true], ['effect', false], ['onMount', true], ['onMount', false], ['onDestroy'], ['get', 'k'], ['has', 'j'], ['all'], ['set', rng.pick(['k', 'j']), rng.int(1, 9)]]);
	const body = [];
	if (depth > 0) for (let i = rng.int(0, 2); i > 0; i--) body.push(randomLife(rng, depth - 1));
	return comp(Array.from({ length: rng.int(2, 4) }, stmt), ...body);
}

function randomHost(rng) {
	const legacy = rng.chance(0.3);
	const shadow = rng.chance(0.5);
	const identifier = !legacy && rng.chance(0.3);
	const config = [{ name: 'cfg' }, ...(rng.chance(0.5) ? [{ name: 'children' }] : [])];
	const declared = identifier ? [] : [{ name: 'a', fallback: rng.pick([undefined, 's:f']) }, ...(rng.chance(0.6) ? [{ name: 'children' }] : [])];
	const body = [{ text: 'x' }];
	if (rng.chance(0.7)) body.push({ slot: 'default', fallback: rng.pick([undefined, 'f']) });
	if (rng.chance(0.7)) body.push({ slot: 'n', fallback: rng.pick([undefined, 'g']) });
	for (const d of declared) body.push({ prop: d.name });
	const life = randomLife(rng, 2);
	life.comp.body.push(slotOf(0, randomLife(rng, 1), randomLife(rng, 1)));
	const steps = [];
	const light = () => steps.push(rng.pick([text, comment, child(), child(''), child('n')]));
	const change = () => {
		const r = rng.int(0, 9);
		if (r < 2) light();
		else if (r < 3) steps.push(remove(rng.int(0, 1)));
		else if (r < 4) steps.push(attr(rng.pick(['id', 'a', 'data-x']), 'v' + rng.int(0, 9)));
		else if (r < 5 && !config[1]) steps.push(prop('cfg', rng.pick(CODES)));
		else if (r < 6 && declared.length) steps.push(prop('a', rng.pick(CODES)));
		else steps.push(key(0, rng.pick([null, 0, 1])), rng.pick([flush, settle, flush]));
	};
	for (let i = rng.int(0, 2); i > 0; i--) light();
	if (config[1] && rng.chance(0.6)) steps.push(prop('children', rng.pick(['n', 'u', 's:mine'])));
	steps.push(connect, rng.pick([tick, settle]));
	for (let i = 0; i < 2; i++) {
		for (let k = rng.int(1, 3); k > 0; k--) change();
		steps.push(disconnect, rng.chance(0.3) ? connect : settle);
		for (let k = rng.int(0, 2); k > 0; k--) light();
		if (steps.filter((s) => s === connect).length <= steps.filter((s) => s === disconnect).length) steps.push(connect);
		steps.push(tick, settle);
	}
	return { legacy, shadow, identifier, config, declared, body, life, keys0: { 0: rng.int(0, 1) }, steps };
}

/** Random templates of elements with intros in blocks, and writes to the variables of the blocks. */
function randomIntro(rng) {
	let id = 0;
	const env = [];
	const node = (depth) => {
		const n = ++id;
		const kids = () => (depth > 0 ? Array.from({ length: rng.int(1, 2) }, () => node(depth - 1)) : [el(++id, [dir(rng.chance(0.5))])]);
		const r = rng.int(0, 4);
		if (r === 0 || depth === 0) return el(n, [dir(rng.chance(0.5))], ...(depth > 0 ? kids() : []));
		const v = env.length;
		if (r === 1) {
			env.push([v, [rng.int(1, 3)]]);
			return keyb(n, v, ...kids());
		}
		if (r === 2) {
			env.push([v, rng.pick([[], [1], [1, 2]])]);
			return each(n, v, ...kids());
		}
		env.push([v, rng.pick([[], [1]])]);
		return ifb(n, v, ...kids());
	};
	const prog = [node(3), node(2), node(2)];
	const vars = env.map(([v]) => v);
	const kinds = new Map();
	const walk = (n) => {
		if (n.if) kinds.set(n.var, [[], [1]]);
		if (n.key) kinds.set(n.var, [[1], [2], [3]]);
		if (n.each) kinds.set(n.var, [[], [1], [1, 2], [2, 3], [1, 2, 3]]);
		for (const k of n.kids ?? n.body) walk(k);
	};
	prog.forEach(walk);
	if (vars.length < 4) return null;
	const steps = [connect, tick];
	for (let i = 0; i < 7; i++) {
		for (let k = rng.int(1, 2); k > 0; k--) {
			const v = rng.pick(vars);
			steps.push(write(v, rng.pick(kinds.get(v))));
		}
		steps.push(rng.pick([flush, settle]));
	}
	return { spec: ['ce.lifecycle.no-intro'], shadow: rng.chance(0.5), prog, env, steps };
}

/* ------------------------------------------------------------------ the model */

function run(input, name) {
	const out = JSON.parse(execSync(model, { input: JSON.stringify(input), encoding: 'utf8', shell: '/bin/sh', cwd: root }));
	const error = out.error ?? out.steps.find((s) => s.error)?.error;
	if (error) throw new Error(name + ': ' + error);
	return out.steps;
}

const CODE = { script: 'get_abort_signal_outside_reaction', template: 'state_unsafe_mutation' };

function runHost(sc, name) {
	return run(
		{
			shadow: !!sc.shadow,
			legacy: !!sc.legacy,
			config: sc.config ?? [],
			declared: sc.declared ?? [],
			body: sc.body ?? [],
			life: sc.life ?? comp([]),
			keys0: sc.keys0 ?? {},
			outer: sc.outer ?? [],
			prog: sc.prog ?? [],
			env: [...(sc.env ?? []), [99, [0]]],
			cfgs: [{ delay: 0, duration: 100, css: false, tick: false }],
			fails: (sc.fails ?? []).map((w) => [w, CODE[w]]),
			named: (sc.declared ?? []).map((d) => d.name),
			steps: sc.steps
		},
		name
	);
}

/** Entries in document order as text: adjacent text of the instance is one entry, since HTML does not
 *  say how the reference splits it into text nodes. */
function nodesOf(list) {
	const out = [];
	let open = false;
	for (const n of list) {
		if (n.own === 'text') {
			if (n.text === '') continue;
			if (open) out[out.length - 1] += n.text;
			else out.push('text:' + n.text);
			open = true;
			continue;
		}
		open = false;
		out.push(n.light ? 'light ' + n.light + (n.light === 'el' && n.slot !== null ? ' ' + JSON.stringify(n.slot) : '') : `slot ${n.name ?? '-'}:${n.text}`);
	}
	return out;
}

const eventOf = (e) => {
	const at = e.k + ' ' + (e.c.join('.') || '-') + '#' + e.r;
	return e.k === 'got' ? at + ' ' + (e.v ?? 'none') : e.k === 'had' ? at + ' ' + e.b : e.k === 'keys' ? at + ' ' + e.ks.join() : at;
};

/* ------------------------------------------------------------------ files */

const HEAD = `// Generated by tools/lean-packages/${KEY}.js from the Lean model of custom elements
`;

function hostFiles(id, sc, out) {
	const tag = 'ce-f-p1906-' + id;
	const declared = sc.declared ?? [];
	const names = declared.map((d) => d.name);
	const files = {};
	const imports = new Set();
	const usesContext = !!sc.outer;

	// the components of `life`: their scripts log what the model logs
	const script = (c, at) => {
		const stmts = c.script.map(([s, a, b], r) => {
			const ev = (k) => `'${k} ${at.join('.') || '-'}#${r}'`;
			const log = (k, v) => `console.log(${ev(k)}${v ? ` + ' ' + ${v}` : ''})`;
			if (s === 'set') return `setContext('${a}', ${b});`;
			if (s === 'get') return log('got', `(getContext('${a}') ?? 'none')`) + ';';
			if (s === 'has') return log('had', `hasContext('${a}')`) + ';';
			if (s === 'all') return log('keys', `[...getAllContexts().keys()].join()`) + ';';
			if (s === 'log') return log('init') + ';';
			if (s === 'pre') return sc.legacy && !at.length ? log('init') + ';' : `$effect.pre(() => ${log('init')});`;
			if (s === 'onDestroy') return `onDestroy(() => ${log('teardown')});`;
			const runs = `${log('run')};${a ? ` return () => ${log('teardown')};` : ''}`;
			// a legacy component has no $effect; an effect without dependencies is what onMount creates
			if (s === 'onMount' || (sc.legacy && !at.length)) return `onMount(() => { ${runs} });`;
			return `$effect(() => { ${runs} });`;
		});
		return stmts;
	};
	const FROM = ['getAllContexts', 'getContext', 'hasContext', 'onDestroy', 'onMount', 'setContext', 'getAbortSignal'];
	const importsOf = (src) => {
		const used = FROM.filter((f) => new RegExp(`\\b${f}\\(`).test(src));
		return used.length ? `\timport { ${used.join(', ')} } from 'svelte';\n` : '';
	};
	const component = (c, at) => {
		const name = 'C' + at.join('_');
		const kids = c.body.map((b, i) => {
			if (!b.comp) throw new Error('a block below the top of life');
			return component(b.comp, [...at, i]);
		});
		const body = script(c, at).map((s) => '\t' + s).join('\n');
		files[name + '.svelte'] = `<svelte:options runes customElement={null} />\n\n<script>\n${importsOf(body)}${kids.map((k) => `\timport ${k} from './${k}.svelte';\n`).join('')}\n${body}\n</script>\n\n${kids.map((k) => `<${k} />`).join('')}\n`;
		return name;
	};
	const life = (sc.life ?? comp([])).comp;
	const keys = [];
	const lifeMarkup = life.body
		.map((b, i) => {
			if (b.comp) {
				const n = component(b.comp, [i]);
				imports.add(n);
				return `<${n} />`;
			}
			keys.push(b.slot.s);
			const alts = b.slot.alts.map((t, a) => {
				const n = component(t.comp, [i, a]);
				imports.add(n);
				return `${a ? '{:else if' : '{#if'} key${b.slot.s} === ${a}}<${n} />`;
			});
			return alts.join('') + '{/if}';
		})
		.join('');

	// the elements with intros
	const vars = (sc.env ?? []).map(([v]) => v);
	const label = (n, at) => `e${n.el}${at.map((x) => `-{${x}}`).join('')}`;
	const markup = (n, at) => {
		const kids = () => (n.kids ?? n.body).map((k) => markup(k, at)).join('');
		if (n.el) return `<b data-m="${label(n, at)}"${n.dirs.map((d) => ` in:play${d.global ? '|global' : ''}`).join('')}>${kids()}</b>`;
		if (n.if) return `{#if v${n.var}.length}${kids()}{/if}`;
		at = [...at, n.key ? `v${n.var}[0]` : `k${n.each}`];
		if (n.key) return `{#key v${n.var}[0]}${kids()}{/key}`;
		return `{#each v${n.var} as k${n.each} (k${n.each})}${kids()}{/each}`;
	};
	const motion = (sc.prog ?? []).map((n) => markup(n, [])).join('');

	const all = sc.legacy ? '$$props' : sc.identifier ? 'props' : 'rest';
	const other = sc.legacy ? '$$restProps' : all;
	const read = (n) => (names.includes(n) ? n : `${other}[${JSON.stringify(n)}]`);
	const bodyMarkup = (sc.body ?? [])
		.map((b) => {
			if (b.text) return b.text;
			if (b.prop) return `{show(${read(b.prop)})}`;
			if (b.slot) return b.slot === 'default' ? (b.fallback ? `<slot>${b.fallback}</slot>` : '<slot />') : b.fallback ? `<slot name="${b.slot}">${b.fallback}</slot>` : `<slot name="${b.slot}" />`;
			return `{@render ${read('children')}?.()}`;
		})
		.join('');
	const init = (d) => (d.fallback === undefined ? '' : ' = ' + jsOf(d.fallback));
	const decl = sc.legacy
		? declared.map((d) => `\texport let ${d.name}${init(d)};`)
		: sc.identifier
			? ['\tlet props = $props();']
			: [`\tlet { ${[...declared.map((d) => d.name + init(d)), '...rest'].join(', ')} } = $props();`];
	const state = (v) => (sc.legacy ? v : `$state.raw(${v})`);
	const lines = [];
	if (sc.fails) lines.push(`\tconst fail = plan[attempts];`, `\tif (fail) attempts++;`, `\tif (fail === 'script') getAbortSignal();`);
	lines.push(...decl);
	for (const k of keys) lines.push(`\tlet key${k} = ${state(String(sc.keys0?.[k] ?? null))};`);
	for (const [v, x] of sc.env ?? []) lines.push(`\tlet v${v} = ${state(JSON.stringify(x))};`);
	if (sc.fails) lines.push('\tlet n = $state(0);', `\tfunction finish() {\n\t\tif (fail === 'template') n++;\n\t\treturn '';\n\t}`);
	if (motion) lines.push(`\tfunction play(node) {\n\t\tconsole.log('intro ' + node.dataset.m);\n\t\treturn { duration: 100 };\n\t}`);
	lines.push(...script(life, []).map((s) => '\t' + s));
	const cases = [...keys.map((k) => [`key${k}`, `key${k} = value;`]), ...vars.map((v) => [`v${v}`, `v${v} = value;`])];
	if (cases.length) lines.push(`\texport function set(name, value) {\n${cases.map(([n, s]) => `\t\tif (name === '${n}') ${s}`).join('\n')}\n\t}`);
	// what the component sees of its props: the keys, any reserved name, and its host
	const see = (o) => `see(${o})`;
	lines.push(`\texport function probe(el) {\n\t\treturn [${[sc.legacy ? null : '$host() === el', see(all), sc.legacy ? see('$$restProps') : null].filter(Boolean).join(', ')}];\n\t}`);
	const props = (sc.config ?? []).map((c) => `${c.name}: {}`).join(', ');
	const options = [`tag: '${tag}'`, sc.shadow ? null : `shadow: 'none'`, props ? `props: { ${props} }` : null].filter(Boolean).join(', ');
	const src = lines.join('\n');
	const own = [...imports].sort().map((n) => `\timport ${n} from './${n}.svelte';\n`).join('');
	files['Child.svelte'] = `<svelte:options customElement={{ ${options} }} />

<script module>
${sc.fails ? `\tconst plan = ${JSON.stringify(sc.fails)};\n\tlet attempts = 0;\n` : ''}\tconst reserved = ['$$slots', '$$host', '$$events'];
\tconst show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
\tconst see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
${importsOf(src)}${own}${src}
</script>

${bodyMarkup}${motion}${lifeMarkup}${sc.fails ? '{finish()}' : ''}
`;
	files['main.svelte'] = usesContext
		? `<script>\n\timport { setContext } from 'svelte';\n\timport './Child.svelte';\n\n${sc.outer[0].map(([k, v]) => `\tsetContext('${k}', ${v});`).join('\n')}\n</script>\n\n<${tag}></${tag}>\n`
		: `<script>\n\timport './Child.svelte';\n</script>\n`;

	const before = { events: [], intros: [] };
	const table = sc.steps.map((s, i) => {
		const r = out[i];
		// the machine logs the removal of the nodes too, which the component cannot
		const events = r.events.map(eventOf).filter((e) => !e.startsWith('removed'));
		const intros = r.intros.map((l) => 'intro ' + l);
		const fresh = [...events.slice(before.events.length), ...intros.slice(before.intros.length).sort()];
		Object.assign(before, { events, intros });
		const seen = !r.inst ? null : sc.legacy ? [r.dollarProps.join(), r.dollarRest.join()] : [r.host === 0, (sc.identifier ? r.props : r.rest).join()];
		const step = [s.op, ...(s.op === 'append' ? [s.node, s.slot] : s.op === 'key' ? ['key' + s.k, s.value ?? null] : s.op === 'write' ? ['v' + s.k, s.value] : s.op === 'removeChild' ? [s.k] : [s.name, s.value])].filter((x) => x !== undefined);
		return [step, nodesOf(r.kids), r.root && nodesOf(r.root), seen, fresh];
	});
	const errors = out.at(-1).errors;
	const row = (r) => '\t[' + r.map((x) => JSON.stringify(x)).join(', ') + ']';
	const ops = new Set(sc.steps.map((s) => s.op));
	const op = (name, body) => (ops.has(name) ? `\t\t\t${name === firstOp ? '' : 'else '}if (op === '${name}') ${body}\n` : '');
	const firstOp = ['setAttr', 'removeAttr', 'setProp', 'assign', 'connect'].find((o) => ops.has(o));
	files['test.js'] = `${HEAD}// (formal/lean/SvelteElements/Pkg19CustomElements06.lean, Annex D.12). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The steps of the program, each with the state after it as the model computes it: the child nodes of
 *  the element, those of its shadow root (null without one), what the instance sees (null without an
 *  instance: ${sc.legacy ? 'the keys of $$props and $$restProps' : 'whether $host() is the element, and the keys of the props object'}), and what was logged during the step. */
const steps = [
${table.map(row).join(',\n')}
];

/** The child nodes made by the test. */
const mine = new Set();

/** Adjacent text of the instance is one entry; the anchors of the instance (comments and empty text
 *  nodes) and its elements with transitions are left out. */
function nodes(list) {
	const out = [];
	let open = false;
	for (const n of list) {
		if (mine.has(n)) {
			out.push('light ' + (n.nodeType === 3 ? 'text' : n.nodeType === 8 ? 'comment' : 'el' + (n.hasAttribute('slot') ? ' ' + JSON.stringify(n.getAttribute('slot')) : '')));
			open = false;
		} else if (n.nodeType === 3 && n.data !== '') {
			if (open) out[out.length - 1] += n.data;
			else out.push('text:' + n.data);
			open = true;
		} else if (n.localName === 'slot') {
			out.push('slot ' + (n.getAttribute('name') ?? '-') + ':' + n.textContent);
			open = false;
		}
	}
	return out;
}
${ops.has('setProp') ? `
const value = (c) =>
	c === 'u' ? undefined
	: c === 'n' ? null
	: c === 'true' ? true
	: c === 'false' ? false
	: c.startsWith('i:') ? Number(c.slice(2))
	: c.slice(2);
` : ''}
export default defineTest({
	spec: ${JSON.stringify(sc.spec)},
	description: ${JSON.stringify(`The environment of a hosted instance follows the model of its creation and destruction (generated from the Lean model, scenario ${id}; client only: custom element classes exist only on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },
${errors.length ? `\truntimeError: '${errors[0]}',\n` : ''}
	async test({ assert, flushSync, logs${usesContext ? ', target' : ''} }) {
		const el = ${usesContext ? `target.querySelector('${tag}')` : `document.createElement('${tag}')`};
		const place = ${usesContext ? 'el.parentNode' : 'document.body'};
		let seen = 0;
		for (const [i, [[op, name, v], kids, root, view, fresh]] of steps.entries()) {
${op('setAttr', 'el.setAttribute(name, v);')}${op('removeAttr', 'el.removeAttribute(name);')}${op('setProp', 'el[name] = value(v);')}${op('assign', 'el.set?.(name, v);')}${op('connect', 'place.append(el);')}${op('disconnect', 'el.remove();')}${op('append', `{
				const n = name === 'text' ? document.createTextNode('t') : name === 'comment' ? document.createComment('c') : document.createElement('i');
				if (name === 'el' && v !== undefined) n.setAttribute('slot', v);
				mine.add(n);
				el.append(n);
			}`)}${op('removeChild', '[...el.childNodes].filter((n) => mine.has(n))[name]?.remove();')}${op('key', 'el.set?.(name, v);')}${op('write', 'el.set?.(name, v);')}${op('tick', 'await Promise.resolve();')}${op('settle', 'await new Promise((r) => setTimeout(r, 0));')}${op('flush', 'flushSync();')}${usesContext ? '\t\t\tif (i === 0) continue; // the element is connected by the mount, whose flush creates the instance\n' : ''}			const at = ' after step ' + i + ' (' + [op, name, v].join(' ') + ')';
			assert.deepEqual(nodes(el.childNodes), kids, 'child nodes' + at);
			assert.deepEqual(el.shadowRoot && nodes(el.shadowRoot.childNodes), root, 'shadow root' + at);
			assert.deepEqual(el.probe?.(el) ?? null, view, 'props objects' + at);
			const now = logs.slice(seen);
			seen = logs.length;
			assert.deepEqual([...now.filter((l) => !l.startsWith('intro')), ...now.filter((l) => l.startsWith('intro')).sort()], fresh, 'log' + at);
		}
		el.remove();
		await new Promise((r) => setTimeout(r, 0));
	}
});
`;
	return files;
}

function pageFiles(id, sc) {
	const roots = [0, 1, ...sc.ops.filter((o) => o.op === 'host' && sc.sheets[o.comp].shadow).map((o) => o.k)];
	const out = run(
		{
			mode: 'css',
			sheets: sc.sheets.map((s) => ({ hash: s.hash, injected: !!s.injected })),
			ops: sc.ops.map((o) => (o.op === 'flush' ? o : { op: o.op, comp: o.comp, k: o.k, shadow: !!sc.sheets[o.comp].shadow, at: PLACES[o.place] })),
			roots
		},
		id
	);
	const files = {};
	const tagOf = (c) => `ce-f-p1906-${id}-${c}`;
	sc.sheets.forEach((s, c) => {
		const css = s.injected && sc.css !== 'injected' ? ' css="injected"' : '';
		files[`S${c}.svelte`] = `<svelte:options customElement={{ tag: '${tagOf(c)}'${s.shadow ? '' : `, shadow: 'none'`} }}${css} />\n\n<p>x</p>\n${s.hash ? `\n<style>\n\tp {\n\t\t--sheet: '${id}-${s.hash}';\n\t}\n</style>\n` : ''}`;
	});
	files['main.svelte'] = `<script>
	import { mount, unmount } from 'svelte';
${sc.sheets.map((_, c) => `\timport S${c} from './S${c}.svelte';`).join('\n')}

	const components = [${sc.sheets.map((_, c) => 'S' + c).join(', ')}];
	export const add = (c, target) => mount(components[c], { target });
	export const remove = (instance) => unmount(instance);
</script>
`;
	const rows = sc.ops.map((o, i) =>
		o.op === 'flush'
			? `\t['flush', ${JSON.stringify(out[i].head)}, ${JSON.stringify(Object.fromEntries(roots.map((k, j) => [k, out[i].roots[j]]).filter(([k]) => k < 10 || sc.ops.slice(0, i).some((p) => p.k === k))))}]`
			: `\t[${JSON.stringify(o.op)}, ${o.comp}, ${JSON.stringify(o.place)}${o.op === 'host' ? ', ' + o.k : ''}]`
	);
	files['test.js'] = `${HEAD}// (formal/lean/SvelteElements/Pkg19CustomElements06Css.lean, Annex D.12). Do not edit: regenerate.
import { defineTest } from '#harness';

/** An instance created by a host element or by \`mount\` (component, place, number of the host), or a flush
 *  with the style sheets of the \`head\` and of the shadow roots after it. */
const steps = [
${rows.join(',\n')}
];

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: ${JSON.stringify(`The style sheets of custom element components follow the model of root nodes (generated from the Lean model, scenario ${id}; client only: custom element classes exist only on the client)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, css: '${sc.css}' },

	async test({ assert, instance, flushSync }) {
		const sheets = (root) =>
			[...root.querySelectorAll('style')].map((s) => s.textContent.match(/--sheet:\\s*'${id}-(\\w)'/)?.[1]).filter(Boolean);
		const doc = document.createElement('div');
		document.body.append(doc);
		const roots = [];
		const places = { doc };
		for (const [k, parent] of [doc, null].entries()) {
			const outer = document.createElement('div');
			(parent ?? places.s0).append(outer);
			roots[k] = outer.attachShadow({ mode: 'open' });
			places['s' + k] = document.createElement('div');
			roots[k].append(places['s' + k]);
		}
		const instances = [];
		for (const [i, [op, a, b, k]] of steps.entries()) {
			if (op === 'host') {
				const el = document.createElement('ce-f-p1906-${id}-' + a);
				places[b].append(el);
				if (el.shadowRoot) roots[k] = el.shadowRoot;
				await Promise.resolve();
			} else if (op === 'mount') {
				instances.push(instance.add(a, places[b]));
			} else {
				flushSync();
				assert.deepEqual(sheets(document.head), a, 'head after step ' + i);
				for (const k in b) assert.deepEqual(sheets(roots[k]), b[k], 'shadow root ' + k + ' after step ' + i);
			}
		}
		for (const x of instances) instance.remove(x);
		doc.remove();
	}
});
`;
	return files;
}

/** The requirements that a random host scenario exercises, read from the results of the model. */
function requirements(sc, out) {
	const reqs = new Set(['ce.lifecycle.target', 'ce.lifecycle.reserved', 'ce.lifecycle.no-flush']);
	if (!sc.legacy) reqs.add('ce.lifecycle.host');
	if (out.some((r) => r.events.some((e) => e.k === 'got' || e.k === 'had' || e.k === 'keys'))) reqs.add('ce.lifecycle.no-context');
	if (out.some((r, i) => i && out[i - 1].inst && !r.inst)) reqs.add('ce.lifecycle.destroy');
	if (sc.body.some((b) => b.slot === 'default')) reqs.add('ce.slot.children');
	return [...reqs].sort();
}

/** @type {Map<string, string>} */
const wanted = new Map();
const add = (id, files) => {
	for (const [f, content] of Object.entries(files)) wanted.set(path.join(id, f), content);
};
let count = 0;
for (const sc of HOSTS) {
	add(sc.name, hostFiles(sc.name, sc, runHost(sc, sc.name)));
	count++;
}
for (const sc of PAGES) {
	add(sc.name, pageFiles(sc.name, sc));
	count++;
}
for (let i = 0, seed = 1; i < RANDOM_HOSTS; seed++) {
	const sc = randomHost(rngOf(seed * 7919));
	const id = 'host-' + String(i).padStart(2, '0');
	const out = runHost(sc, id);
	// scenarios that do not get to two instances show little
	if (out.at(-1).events.filter((e) => e.k === 'removed' && !e.c.length).length < 1) continue;
	sc.spec = requirements(sc, out);
	add(id, hostFiles(id, sc, out));
	i++;
	count++;
}
for (let i = 0, seed = 1; i < RANDOM_INTROS; seed++) {
	const sc = randomIntro(rngOf(seed * 104729));
	if (!sc) continue;
	const id = 'intro-' + String(i).padStart(2, '0');
	const out = runHost(sc, id);
	if (out.at(-1).intros.length < 4) continue;
	add(id, hostFiles(id, sc, out));
	i++;
	count++;
}

/** @param {string} dir @returns {string[]} */
const list = (dir) =>
	fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(dir, path.join(e.parentPath, e.name))) : [];

if (check) {
	const stale = [
		...[...wanted].filter(([f, content]) => !fs.existsSync(path.join(outDir, f)) || fs.readFileSync(path.join(outDir, f), 'utf8') !== content).map(([f]) => f),
		...list(outDir).filter((f) => !wanted.has(f))
	];
	if (stale.length) {
		console.error(`${path.relative(root, outDir)}: ${stale.length} files are not up to date:\n  ` + stale.join('\n  '));
		process.exit(1);
	}
	console.log(`${path.relative(root, outDir)}: up to date (${count} tests)`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, content] of wanted) {
		fs.mkdirSync(path.dirname(path.join(outDir, f)), { recursive: true });
		fs.writeFileSync(path.join(outDir, f), content);
	}
	console.log(`${path.relative(root, outDir)}: ${count} tests`);
}
