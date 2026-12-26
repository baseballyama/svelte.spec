#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-10) for `derived` of svelte/store (chapter 20) from the
 * Lean model of SvelteStdlib/Pkg20StdlibReactivity10*.lean: the command `svelte-model derived-stores`, which runs the function that
 * the theorems are about.
 *
 * A program has functions, with their parameters and a body for each call (the last one is for all further calls), and a main part.
 * main.svelte.js interprets the same data that the model runs, and the test compares the calls of the functions, with their
 * arguments, in order.
 *
 * What the programs avoid: a callback that throws during a delivery or during the start of a store (implementation-defined,
 * sec-store-notification-queue and sec-storesubscribe), more than 32 dependencies (sec-store-derived, NOTE), and a dependency array
 * with undefined or a hole (undefined behavior).
 *
 *   node tools/lean-packages/20-stdlib-reactivity-10.js [--check]
 *   node tools/lean-packages/20-stdlib-reactivity-10.js --fuzz 1,500   # compare more random programs with the reference
 *
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const NAME = '20-stdlib-reactivity-10';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const OUT = path.join(ROOT, 'tests', 'suite', `90-formal-pkg-${NAME}`);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal', 'lean', '.lake', 'build', 'bin', 'svelte-model');
const check = process.argv.includes('--check');
const fuzz = process.argv.includes('--fuzz') ? process.argv[process.argv.indexOf('--fuzz') + 1].split(',').map(Number) : null;

/**
 * @typedef {any[]} Stmt
 * @typedef {{ params: string[], calls: Stmt[][] }} Fn
 * @typedef {{ name: string, fns: Record<string, Fn>, main: Stmt[] }} Program
 */

/** @param {Program} p @returns {{ log: string[], queue: number, result: string } | { error: string }} */
function model(p) {
	const input = JSON.stringify({ fns: Object.entries(p.fns).map(([name, f]) => ({ name, ...f })), main: p.main });
	try {
		return JSON.parse(execFileSync(BIN, ['derived-stores'], { input, encoding: 'utf8', maxBuffer: 1 << 28, stdio: ['pipe', 'pipe', 'ignore'] }));
	} catch (/** @type {any} */ e) {
		return JSON.parse(e.stdout);
	}
}

/* Expressions. */
const undef = ['undefined'];
const arg = (/** @type {number} */ i) => ['arg', i];
const fn = (/** @type {string} */ name) => ['fn', name];
const sum = ['sum', arg(0)];
const plus = (/** @type {any} */ e, /** @type {number} */ n) => ['plus', e, n];
/* Statements. */
const say = (/** @type {any} */ v) => ['call', fn('say'), v];
const writable = (/** @type {any[]} */ ...a) => ['writable', ...a];
const store = (/** @type {any} */ s) => (typeof s === 'number' ? ['store', s] : s);
const derived = (/** @type {any} */ s, /** @type {string} */ f, /** @type {any[]} */ ...init) => ['derived', store(s), fn(f), ...init];
const derivedOf = (/** @type {any[]} */ l, /** @type {string} */ f, /** @type {any[]} */ ...init) => ['derived[]', l.map(store), fn(f), ...init];
const set = (/** @type {number} */ s, /** @type {any} */ v) => ['set', s, v];
const update = (/** @type {number} */ s, /** @type {string} */ f) => ['update', s, fn(f)];
const subscribe = (/** @type {number} */ s, /** @type {string} */ f) => ['subscribe', s, fn(f)];
const unsubscribe = (/** @type {number} */ h) => ['unsubscribe', h];
const attempt = (/** @type {any[]} */ ...b) => ['try', ...b];
const result = (/** @type {any} */ v) => ['return', v];
/** call set or update, the second and third arguments of a callback */
const put = (/** @type {any} */ v) => ['call', arg(1), v];
const change = (/** @type {string} */ f) => ['call', arg(2), fn(f)];
/* Functions. */
/** @param {...Stmt[]} calls @returns {Fn} */
const auto = (...calls) => ({ params: ['plain'], calls });
/** @param {...Stmt[]} calls @returns {Fn} */
const manual = (...calls) => ({ params: ['plain', 'plain'], calls });
/** @param {string[]} params @param {...Stmt[]} calls @returns {Fn} */
const withParams = (params, ...calls) => ({ params, calls });
const nop = auto([]);

const D = (/** @type {string} */ s) => `lib.store.derived.${s}`;

/** @type {{ name: string, spec: string[], description: string, programs: Program[] }[]} */
const tests = [
	{
		name: 'arguments',
		spec: [D('single'), D('array')],
		description: 'The callback gets the value of a single store, or an array of the values of the stores of an array, in order, also of one store and of none',
		programs: [
			{
				name: 'one store, an array of one store, three stores',
				fns: { f: auto([result(sum)]), g: auto([result(sum)]), h: auto([result(sum)]), a: nop, say: nop },
				main: [
					writable(1),
					writable(10),
					writable(100),
					derived(1, 'f'),
					derivedOf([1], 'g'),
					derivedOf([2, 0, 1], 'h'),
					subscribe(3, 'a'),
					subscribe(4, 'a'),
					subscribe(5, 'a'),
					...[1, 0, 2].flatMap((s) => [say(s), set(s, s + 5)])
				]
			},
			{
				name: 'values that are arrays, objects and functions',
				fns: { f: auto([result(arg(0))]), g: auto([result(['elem', arg(0), 1])]), h: auto([result(1)]), a: nop, say: nop },
				main: [
					writable(['object', 0]),
					writable(fn('say')),
					derivedOf([0, 1], 'f'),
					derived(2, 'g'),
					derivedOf([2], 'h'),
					subscribe(2, 'a'),
					subscribe(3, 'a'),
					subscribe(4, 'a'),
					say(1),
					set(0, null),
					say(2),
					set(1, undef)
				]
			},
			{
				name: 'an empty array',
				fns: { f: auto([result(arg(0))]), g: manual([put(7), change('inc'), result(fn('c'))]), c: nop, inc: auto([result(plus(arg(0), 1))]), a: nop },
				main: [derivedOf([], 'f', 1), derivedOf([], 'g', 1), subscribe(0, 'a'), subscribe(1, 'a'), unsubscribe(0), unsubscribe(1), subscribe(1, 'a')]
			}
		]
	},
	{
		name: 'automatic',
		spec: [D('auto'), D('manual')],
		description: 'A callback of length below 2 gives the value by its result, one of length 2 or more does not; both get set and update',
		programs: [
			...[[], ['plain'], ['plain', 'default'], ['plain', 'rest'], ['default', 'plain', 'plain'], ['rest'], ['plain', 'plain'], ['plain', 'plain', 'rest'], ['plain', 'plain', 'default'], ['plain', 'plain', 'plain']].map(
				(params) => ({
					name: `(${params.join(', ')})`,
					fns: { f: withParams(params, [result(plus(arg(0), 1))], [put(20), change('inc'), result(plus(arg(0), 1))]), inc: auto([result(plus(arg(0), 1))]), a: nop, say: nop },
					main: [writable(0), derived(0, 'f', 9), subscribe(1, 'a'), say(1), set(0, 5)]
				})
			),
			{
				name: 'an equal result is no change',
				fns: { f: auto([result(1)], [result(1)], [result(['NaN'])], [result(['NaN'])], [result(['object', 0])], [result(['object', 0])], []), a: nop, say: nop },
				main: [writable(0), derived(0, 'f', 1), subscribe(1, 'a'), ...[1, 2, 3, 4, 5, 6, 7].flatMap((i) => [say(i), set(0, i)])]
			}
		]
	},
	{
		name: 'manual',
		spec: [D('manual')],
		description: 'With a callback of length 2 the value is initialValue, or undefined, until set or update is called, also later than the call of the callback',
		programs: [
			{
				name: 'without initialValue, and with one',
				fns: { f: manual([result(1)], [result(2)], [put(3), result(4)]), g: manual([result(1)], [change('inc'), result(4)]), inc: auto([result(plus(arg(0), 1))]), a: nop, say: nop },
				main: [writable(0), derived(0, 'f'), derived(0, 'g', 5), subscribe(1, 'a'), subscribe(2, 'a'), say(1), set(0, 1), subscribe(1, 'a'), subscribe(2, 'a'), say(2), set(0, 2)]
			},
			{
				name: 'set and update kept and called after the callback returned',
				// the callback subscribes them to the stores 1 and 2, which hold a value and a function
				fns: { f: manual([['subscribe', 1, arg(1)], ['subscribe', 2, arg(2)]], []), inc: auto([result(plus(arg(0), 1))]), twice: auto([result(plus(arg(0), 2))]), a: nop, say: nop },
				main: [writable(0), writable(10), writable(fn('inc')), derived(0, 'f', 5), subscribe(3, 'a'), say(1), set(1, 20), say(2), set(2, fn('twice')), say(3), set(0, 1)]
			}
		]
	},
	{
		name: 'lazy',
		spec: [D('lazy')],
		description: 'The dependencies are subscribed when the first subscriber comes, all before the first call of the callback, and unsubscribed when the last one leaves',
		programs: [
			{
				name: 'the start and stop functions of the dependencies',
				fns: { s: auto([result(fn('s_stop'))]), s_stop: nop, t: auto([result(fn('t_stop'))]), t_stop: nop, f: auto([result(sum)]), g: auto([result(sum)]), a: nop, say: nop },
				main: [
					writable(1, fn('s')),
					writable(2, fn('t')),
					derived(1, 'f'),
					derivedOf([0, 2, 1], 'g'),
					set(0, 3),
					say('created'),
					subscribe(3, 'a'),
					say('subscribed'),
					subscribe(3, 'a'),
					subscribe(2, 'a'),
					unsubscribe(0),
					set(0, 4),
					say('the last one leaves'),
					unsubscribe(1),
					say('the other store'),
					set(0, 5),
					unsubscribe(2),
					set(1, 6),
					say('again'),
					subscribe(3, 'a')
				]
			}
		]
	},
	{
		name: 'stopped',
		spec: [D('stopped')],
		description: 'A notification that is queued when the derived store stops does not call the callback, also if the store has started again',
		programs: [
			{
				name: 'a subscriber of the dependency removes the last subscriber',
				fns: { stop: auto([], [unsubscribe(1), say('stopped')], []), f: auto([result(sum)]), a: nop, say: nop },
				main: [writable(0), derived(0, 'f'), subscribe(0, 'stop'), subscribe(1, 'a'), set(0, 1), say('returned'), set(0, 2)]
			},
			{
				name: 'and subscribes again',
				fns: { stop: auto([], [unsubscribe(1), say('stopped'), subscribe(1, 'b')], []), f: manual([put(sum), result(fn('c'))]), c: nop, a: nop, b: nop, say: nop },
				main: [writable(0), derivedOf([0, 0], 'f'), subscribe(0, 'stop'), subscribe(1, 'a'), set(0, 1), say('returned'), set(0, 2)]
			}
		]
	},
	{
		name: 'glitch-free',
		spec: [D('glitch-free')],
		description: 'One set of a store that all dependencies are derived from calls the callback once, with all new values',
		programs: [
			{
				name: 'five dependencies and one twice',
				fns: { ...Object.fromEntries([1, 2, 3, 4, 5].map((i) => [`f${i}`, auto([result(plus(sum, i * 10))])])), g: auto([result(sum)]), a: nop, say: nop },
				main: [writable(0), ...[1, 2, 3, 4, 5].map((i) => derived(0, `f${i}`)), derivedOf([1, 2, 3, 2, 4, 5], 'g'), subscribe(6, 'a'), say(1), set(0, 1), say(2), set(0, 2)]
			},
			{
				name: 'a dependency that does not change, one on another store, and one that is already subscribed',
				fns: { same: auto([result(7)]), f: auto([result(plus(sum, 10))]), g: auto([result(plus(sum, 20))]), h: manual([put(sum), result(fn('c'))]), c: nop, a: nop, say: nop },
				main: [
					writable(0),
					writable(100),
					derived(0, 'same'),
					derivedOf([0], 'f'),
					derived(0, 'g'),
					subscribe(4, 'a'),
					derivedOf([1, 2, 3, 4], 'h'),
					subscribe(5, 'a'),
					subscribe(3, 'a'),
					say(1),
					set(0, 1),
					say(2),
					set(1, 200),
					say(3),
					set(0, 2)
				]
			},
			{
				name: 'manual dependencies that call set once, dependencies that also have another store, and that store itself',
				fns: { f: manual([put(plus(arg(0), 1))]), g: manual([put(sum), result(fn('c'))]), h: auto([result(plus(sum, 20))]), k: manual([put(sum), result(fn('c'))]), c: nop, a: nop, say: nop },
				main: [
					writable(0),
					writable(100),
					derived(0, 'f'),
					derivedOf([1, 0], 'g'),
					derivedOf([0, 1], 'h'),
					derivedOf([2, 1, 3, 4], 'k'),
					subscribe(5, 'a'),
					say(1),
					set(0, 1),
					say(2),
					set(1, 200),
					say(3),
					set(0, 2)
				]
			}
		]
	},
	{
		name: 'reentrant-write',
		spec: [D('reentrant-write')],
		description: 'A dependency written again by an earlier subscriber delivers both values, and the callback is called with each',
		programs: [
			{
				name: 'one dependency',
				fns: { again: auto([], [set(0, 2)], []), f: auto([result(plus(sum, 10))]), a: nop, b: nop, say: nop },
				main: [writable(0), subscribe(0, 'again'), derived(0, 'f'), subscribe(1, 'b'), subscribe(0, 'a'), set(0, 1), say('returned')]
			},
			{
				name: 'one of two dependencies, three writes',
				fns: { again: auto([], [set(0, 2), set(0, 3)], []), f: auto([result(sum)]), b: nop, say: nop },
				main: [writable(0), writable(10), subscribe(0, 'again'), derivedOf([1, 0], 'f'), subscribe(2, 'b'), set(0, 1), say('returned')]
			}
		]
	},
	{
		name: 'unequal-paths',
		spec: [D('unequal-paths')],
		description: 'A dependency on a longer path is passed with its old value first, and the callback is called again with the new one',
		programs: [
			{
				name: 'the store and one derived from it',
				fns: { f: auto([result(plus(sum, 10))]), g: auto([result(sum)]), a: nop, say: nop },
				main: [writable(0), derived(0, 'f'), derivedOf([0, 1], 'g'), subscribe(2, 'a'), say(1), set(0, 1), say(2), set(0, 2)]
			},
			{
				name: 'the notification of the shorter path comes later when the longer one was subscribed before',
				fns: { f: auto([result(plus(sum, 10))]), g: auto([result(sum)]), a: nop, b: nop, say: nop },
				main: [writable(0), derived(0, 'f'), subscribe(1, 'b'), derivedOf([0, 1], 'g'), subscribe(2, 'a'), say(1), set(0, 1)]
			}
		]
	},
	{
		name: 'restart',
		spec: [D('restart')],
		description: 'When the store starts again, its first subscriber gets the last value that it had, unless the callback sets another one',
		programs: [
			{
				name: 'the callback sets nothing',
				fns: { f: manual([put(5)], [], [change('inc')], [], [put(1)]), inc: auto([result(plus(arg(0), 1))]), a: nop, say: nop },
				main: [
					writable(0),
					derived(0, 'f', 9),
					subscribe(1, 'a'),
					unsubscribe(0),
					set(0, 1),
					say(1),
					subscribe(1, 'a'),
					say(2),
					set(0, 2),
					unsubscribe(1),
					say(3),
					subscribe(1, 'a'),
					unsubscribe(2),
					say(4),
					subscribe(1, 'a')
				]
			}
		]
	},
	{
		name: 'falsy',
		spec: [D('falsy'), D('array')],
		description: 'derived throws an Error for falsy stores and for an array with a falsy element, when it is called',
		programs: [
			{
				name: 'stores',
				fns: { f: auto([result(1)]), a: nop, say: nop },
				main: [
					writable(0),
					...[undef, null, false, 0, ['-0'], ['NaN'], ''].flatMap((v) => [say(v), attempt(['derived', v, fn('f')])]),
					...[null, false, 0, ''].flatMap((v) => [say(v), attempt(['derived[]', [store(0), v, store(0)], fn('f')])]),
					say('stores'),
					attempt(derivedOf([], 'f'), derivedOf([0, 0], 'f'), say('accepted')),
					subscribe(1, 'a')
				]
			}
		]
	}
];

/* Random programs. */

/** mulberry32 @param {number} a */
function random(a) {
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

/** @param {number} seed @returns {Program} */
function randomProgram(seed) {
	const rnd = random(seed * 7919);
	const int = (/** @type {number} */ n) => Math.floor(rnd() * n);
	const pick = (/** @type {any[]} */ l) => l[int(l.length)];
	const value = () => pick([0, 1, 2, 3, 4, 5]);
	const W = 2;
	const N = 6;
	const statement = () => {
		const x = rnd();
		if (x < 0.5) return set(int(W), value());
		if (x < 0.58) return update(int(W), 'inc');
		if (x < 0.8) return subscribe(int(N), pick(['a', 'b']));
		return unsubscribe(int(4));
	};
	const maybe = (/** @type {number} */ p, /** @type {() => Stmt} */ s) => (rnd() < p ? [s()] : []);
	const calls = () => [...Array.from({ length: 2 + int(4) }, () => maybe(0.4, statement)), []];
	const callback = () =>
		rnd() < 0.6
			? auto(...Array.from({ length: 3 }, () => [...maybe(0.15, () => put(value())), ...maybe(0.1, statement), result(rnd() < 0.8 ? plus(sum, int(3)) : value())]), [result(sum)])
			: manual(...Array.from({ length: 3 }, () => [...maybe(0.6, () => put(rnd() < 0.8 ? sum : value())), ...maybe(0.3, () => change('inc')), ...maybe(0.1, statement), result(rnd() < 0.5 ? fn('c') : 1)]), [put(sum), result(fn('c'))]);
	const deps = (/** @type {number} */ s) => (rnd() < 0.3 ? int(s) : Array.from({ length: 1 + int(3) }, () => int(s)));
	const start = () => auto([...maybe(0.5, () => ['call', arg(0), value()]), ...maybe(0.2, statement), result(pick([fn('stop'), undef]))], [result(fn('stop'))]);
	/** @type {Program} */
	const p = { name: `random ${seed}`, fns: { s: start(), t: start(), stop: nop, c: auto(maybe(0.2, statement), []), inc: auto([result(plus(arg(0), 1))]), a: auto(...calls()), b: auto(...calls()), say: nop }, main: [writable(0, fn('s')), writable(1, fn('t'))] };
	for (let s = W; s < N; s++) {
		p.fns[`f${s}`] = callback();
		const d = deps(s);
		p.main.push(Array.isArray(d) ? derivedOf(d, `f${s}`, value()) : derived(d, `f${s}`, value()));
	}
	p.main.push(...Array.from({ length: 4 }, () => subscribe(1 + int(N - 1), pick(['a', 'b']))), ...Array.from({ length: 6 }, statement).flatMap((s, i) => [say(i), s]));
	return p;
}

/** Programs that call an unsubscriber which does not exist, or that do not end, are left out. @param {Program} p */
function usable(p) {
	const m = model(p);
	return !('error' in m) && m.result === 'ok' && m.queue === 0 && m.log.length > 25 && m.log.length < 100;
}

{
	const [seed, count] = fuzz ?? [1, 24];
	/** @type {Program[]} */
	const programs = [];
	for (let i = seed; programs.length < count; i++) {
		const p = randomProgram(i);
		if (usable(p)) programs.push(p);
	}
	tests.push({
		name: 'random',
		spec: ['single', 'array', 'auto', 'manual', 'lazy', 'stopped', 'glitch-free', 'reentrant-write', 'unequal-paths', 'restart'].map(D),
		description: 'Random programs: two writable stores and four derived stores over earlier ones, with callbacks that set, update, subscribe and unsubscribe',
		programs
	});
}

/** The interpreter of the programs. */
const MAIN = `// Generated by tools/lean-packages/${NAME}.js. Do not edit: regenerate.
import { derived, writable } from 'svelte/store';

/** Functions with the given parameters. */
const declare = {
	'': (f) => function () { return f(arguments); },
	plain: (f) => function (a) { return f(arguments); },
	rest: (f) => function (...a) { return f(arguments); },
	'plain,default': (f) => function (a, b = 0) { return f(arguments); },
	'plain,rest': (f) => function (a, ...b) { return f(arguments); },
	'default,plain,plain': (f) => function (a = 0, b, c) { return f(arguments); },
	'plain,plain': (f) => function (a, b) { return f(arguments); },
	'plain,plain,rest': (f) => function (a, b, ...c) { return f(arguments); },
	'plain,plain,default': (f) => function (a, b, c = 0) { return f(arguments); },
	'plain,plain,plain': (f) => function (a, b, c) { return f(arguments); }
};

/** Runs a program (see test.js); returns the calls of its functions. */
export function run({ fns, main }) {
	const log = [];
	const stores = [];
	const unsubscribers = [];
	const objects = [{}, {}];
	const functions = {};
	const number = (v) => (typeof v === 'number' ? v : 0);
	const read = (e, args) => {
		if (!Array.isArray(e)) return e;
		const [kind, x, y] = e;
		if (kind === 'NaN') return NaN;
		if (kind === '-0') return -0;
		if (kind === 'object') return objects[x];
		if (kind === 'fn') return functions[x];
		if (kind === 'arg') return args[x];
		if (kind === 'store') return stores[x];
		if (kind === 'elem') return read(x, args)[y];
		if (kind === 'plus') return number(read(x, args)) + y;
		if (kind === 'sum') {
			const v = read(x, args);
			return Array.isArray(v) ? v.reduce((a, b) => a + number(b), 0) : number(v);
		}
		return undefined;
	};
	const show = (v) => {
		if (typeof v === 'function') return Object.keys(functions).find((name) => functions[name] === v) ?? 'function';
		if (Array.isArray(v)) return \`[\${v.map(show).join(', ')}]\`;
		if (objects.includes(v)) return \`object \${objects.indexOf(v)}\`;
		return typeof v === 'string' ? \`'\${v}'\` : Object.is(v, -0) ? '-0' : String(v);
	};
	// a statement; the result is an array with the value if it was \`return\`
	const execute = (body, args) => {
		for (const [op, x, ...rest] of body) {
			const values = () => rest.map((e) => read(e, args));
			if (op === 'writable') stores.push(writable(read(x, args), ...values()));
			else if (op === 'derived') stores.push(derived(read(x, args), ...values()));
			else if (op === 'derived[]') stores.push(derived(x.map((e) => read(e, args)), ...values()));
			else if (op === 'call') (0, read(x, args))(...values());
			else if (op === 'set') stores[x].set(...values());
			else if (op === 'update') stores[x].update(...values());
			else if (op === 'subscribe') unsubscribers.push(stores[x].subscribe(...values()));
			else if (op === 'unsubscribe') unsubscribers[x]();
			else if (op === 'return') return [read(x, args)];
			else if (op === 'try') {
				try {
					execute([x, ...rest], args);
				} catch (e) {
					log.push(e instanceof TypeError ? 'threw TypeError' : e instanceof Error ? 'threw Error' : 'threw');
				}
			}
		}
	};
	for (const [name, { params, calls }] of Object.entries(fns)) {
		let count = 0;
		functions[name] = declare[params]((args) => {
			log.push(\`\${name}(\${[...args].map(show).join(', ')})\`);
			return execute(calls[Math.min(count++, calls.length - 1)], args)?.[0];
		});
	}
	execute(main, []);
	return log;
}
`;

/** A JavaScript literal. @param {any} v @returns {string} */
function lit(v) {
	if (Array.isArray(v)) return `[${v.map(lit).join(', ')}]`;
	if (typeof v === 'string') return `'${v.replace(/['\\]/g, '\\$&')}'`;
	return JSON.stringify(v);
}

/** Lines of at most about 140 characters. @param {string[]} items @param {string} indent */
function lines(items, indent) {
	const out = [''];
	for (const x of items) {
		if (out[out.length - 1] && out[out.length - 1].length + x.length > 130) out.push('');
		out[out.length - 1] += (out[out.length - 1] ? ' ' : '') + x + ',';
	}
	return out.map((l) => indent + l).join('\n').replace(/,$/, '');
}

/** @type {Map<string, string>} */
const files = new Map();
for (const t of tests) {
	const programs = t.programs.map((p) => {
		const m = model(p);
		if ('error' in m || m.result !== 'ok' || m.queue !== 0) throw new Error(`${t.name}, ${p.name}: ${JSON.stringify(m)}`);
		const fns = Object.entries(p.fns).map(([name, f]) => `			${name}: { params: ${lit(f.params)}, calls: ${lit(f.calls)} }`);
		return `	{
		name: ${lit(p.name)},
		fns: {
${fns.join(',\n')}
		},
		main: [
${lines(p.main.map(lit), '			')}
		],
		log: [
${lines(m.log.map(lit), '			')}
		]
	}`;
	});
	files.set(
		`${t.name}/test.js`,
		`// Generated by tools/lean-packages/${NAME}.js from the Lean model of derived stores
// (formal/lean/SvelteStdlib/Pkg20StdlibReactivity10.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';

// the functions, with their parameters and a body for each call (the last one for all further calls), the main part, and the calls of the functions
const programs = [
${programs.join(',\n')}
];

// svelte/store behaves the same in the client and the server variant
function run({ module, assert }) {
	for (const { name, log, ...program } of programs) assert.deepEqual(module.run(program), log, name);
}

export default defineTest({
	spec: ${lit(t.spec)},
	description: ${JSON.stringify(`${t.description} (generated from the Lean model)`)},
	kind: 'runtime',

	test: run,
	testServer: run
});
`
	);
	files.set(`${t.name}/main.svelte.js`, MAIN);
}

if (fuzz) {
	const source = path.join(ROOT, '.tools', 'scratch', 's10-fuzz.mjs');
	fs.writeFileSync(source, MAIN);
	const { run } = await import(source);
	let failures = 0;
	const { programs } = tests[tests.length - 1];
	for (const p of programs) {
		const m = /** @type {any} */ (model(p));
		const log = run(p);
		if (JSON.stringify(log) !== JSON.stringify(m.log) && failures++ < 3) console.log(p.name, JSON.stringify(p), '\n', JSON.stringify(m.log), '\n', JSON.stringify(log));
	}
	console.log(`${programs.length} programs, ${failures} failures`);
	process.exit(failures ? 1 : 0);
}

const count = files.size / 2;
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra file ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing file ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different file ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${count} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${NAME}: ${count} tests written`);
}
