#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-07) for `MediaQuery`
 * (sec-mediaquery) and the exports of svelte/reactivity/window (sec-svelte-reactivity-window) from the Lean
 * model of SvelteStdlib/Pkg20StdlibReactivity07*.lean: the commands `svelte-model media-query` and
 * `svelte-model media-query-normalize`, which run the functions that the theorems are about.
 *
 * A program has deriveds and statements (code outside every reaction, the creation and the destruction of
 * effects). Every function is a list of instructions; main.svelte.js of each test interprets the same lists that the
 * model runs, on a browser whose media query lists, window properties, events and animation frames
 * setup.js controls. After each statement the test flushes and compares what happened: the calls of
 * `matchMedia`, the listeners and animation frame requests that were added and removed, and the runs of effects and
 * evaluations of deriveds with what they read. The order of effects of independent roots is implementation-defined, so
 * the entries of one statement are compared as a multiset.
 *
 * The media query list 0 is the one that the evaluation of svelte/reactivity/window makes for the resolution
 * (sec-watchresolution); the object n of the program normally has the list n + 1. No program dispatches an event in the first
 * run of an effect, where svelte 5.59.2 differs from the specification (sec-annex-f-inv-read-version).
 * No derived dispatches an event for a list that a derived which it has already read depends on: lib.reactivity.mediaquery.reactive
 * and the model evaluate the inner derived again, the algorithms of chapter 7 and svelte 5.59.2 only at its next read.
 *
 *   node tools/lean-packages/20-stdlib-reactivity-07.js [--check] [--fuzz <seed>,<count>]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * With --fuzz, the test random-programs has other programs (to look for differences; do not commit).
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const NAME = '90-formal-pkg-20-stdlib-reactivity-07';
const OUT = path.join(ROOT, 'tests', 'suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal', 'lean', '.lake', 'build', 'bin', 'svelte-model');
const check = process.argv.includes('--check');
const fuzz = process.argv.includes('--fuzz') ? process.argv[process.argv.indexOf('--fuzz') + 1].split(',').map(Number) : null;

/**
 * @typedef {any[]} Instr
 * @typedef {{ name: string, spec: string[], description: string, variant?: 'client' | 'server', deriveds: Instr[][], program: any[] }} Test
 */

/** @param {string} command @param {any} input */
const run = (command, input) => {
	const out = JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${command}: ${out.error}`);
	return out;
};

/** The browser before the program: the exports of the table of sec-svelte-reactivity-window-exports, in its order. */
const props = {
	scrollX: 0,
	scrollY: 1,
	innerWidth: 1024,
	innerHeight: 768,
	outerWidth: 1025,
	outerHeight: 769,
	screenLeft: 2,
	screenTop: 3,
	online: true,
	devicePixelRatio: 1
};
/** The media queries that match when `matchMedia` is called. */
const matching = ['(on)', 'print'];

/** The events of the evaluation of the module, and of each statement. @param {Test} t @returns {string[][]} */
function model(t) {
	const out = run('media-query', { variant: t.variant ?? 'client', deriveds: t.deriveds, props: Object.values(props), matching, program: t.program });
	for (const s of out) {
		if (!s.ends) throw new Error(`${t.name}: a flush does not end`);
		if (s.events.some((/** @type {string} */ e) => /overflow|!/.test(e))) throw new Error(`${t.name}: ${JSON.stringify(s.events)}`);
	}
	// the model evaluates the module as a statement, whose end is no event of the module
	return out.map((/** @type {any} */ s, /** @type {number} */ i) => s.events.filter((/** @type {string} */ e) => i > 0 || e !== 'act u').sort());
}

const M = (/** @type {string} */ s) => `lib.reactivity.mediaquery.${s}`;
/** @param {number} n */
const mq = (n) => ['current', n];
/** Whether the query of the object `n` matches, and the event. @param {number} n @param {boolean} b */
const change = (n, b) => ['act', [['matches', n + 1, b], ['change', n + 1]]];
/** @param {string} e @param {any} v @param {string} event */
const set = (e, v, event) => ['act', [['prop', e, v], ['fire', event]]];
const EXPORTS = Object.keys(props);

/** @type {Test[]} */
const tests = [
	{
		name: 'construct',
		spec: [M('construct'), M('normalize')],
		description: 'matchMedia is called once by each call of the constructor, with the normalized query, and by nothing else',
		deriveds: [[mq(0), mq(1)]],
		program: [
			['act', [['new', 'min-width: 1px']]],
			['act', [['new', '(on)'], ['new', 'on'], ['new', 'on']]],
			// neither reads nor subscriptions nor events nor the end of a subscription
			['act', [mq(0), mq(1), mq(0)]],
			['effect', [mq(0), mq(1)]],
			['effect', [['derived', 0]]],
			change(0, true),
			['destroy', 0],
			['destroy', 1],
			['effect', [mq(0)]],
			['destroy', 2],
			// a constructor in an effect, which runs twice, and in untrack
			['effect', [['state', 0], ['new', 'print'], ['untrack', [['new', 'height']]], mq(4)]],
			['act', [['set', 0, 1]]]
		]
	},
	{
		name: 'current',
		spec: [M('current')],
		description: 'current is matches of the list at the time of the read, outside every reaction, in untrack, in a derived and in an effect, also when matches changed without an event',
		deriveds: [[mq(0), ['ext', 0]]],
		program: [
			['act', [['new', 'on'], ['new', 'off'], mq(0), mq(1)]],
			['act', [['matches', 1, false], mq(0), ['matches', 1, true], mq(0), ['untrack', [mq(0), mq(1)]]]],
			['act', [['derived', 0]]],
			['effect', [mq(0), mq(1), ['untrack', [mq(1)]], ['state', 0]]],
			['effect', [['derived', 0], ['state', 0]]],
			// no event: no reaction runs, but every read sees the new value
			['act', [['matches', 1, false], ['matches', 2, true], mq(0), mq(1)]],
			['act', [['set', 0, 1]]],
			// two reads in one run
			['effect', [mq(1), ['when', 1, 1, [['matches', 2, false], mq(1)]]]],
			['act', [['assign', 1, 1], ['change', 2]]]
		]
	},
	{
		name: 'reactive',
		spec: [M('reactive')],
		description: 'A change event runs the reactions again that read current (directly or through deriveds), and no others, also when an effect dispatches it, in its own run or not; a derived that dispatches it keeps its value',
		deriveds: [[mq(0)], [['derived', 0], mq(1)], [mq(2), ['when', 0, 1, [['assign', 0, 0], ['matches', 3, true], ['change', 3]]]]],
		program: [
			// the objects 0 and 3 have the same query, and different lists
			['act', [['new', 'a'], ['new', 'b'], ['new', 'c'], ['new', 'a']]],
			['effect', [mq(0)]],
			['effect', [['derived', 1]]],
			['effect', [mq(1), mq(3)]],
			['effect', [['untrack', [mq(0), mq(1)]], ['state', 0]]],
			change(0, true),
			change(1, true),
			change(3, true),
			// a change event with the same value
			['act', [['change', 1]]],
			// two events before the flush
			['act', [['matches', 1, false], ['change', 1], ['matches', 1, true], ['change', 1]]],
			// an effect dispatches the event in its second run, after the read
			['effect', [mq(2), ['state', 1], ['when', 1, 1, [['assign', 1, 0], ['matches', 3, true], ['change', 3]]]]],
			['act', [['assign', 1, 1], ['set', 1, 1]]],
			// another effect dispatches it
			['effect', [['state', 2], ['when', 2, 1, [['assign', 2, 0], ['matches', 3, false], ['change', 3]]]]],
			['act', [['assign', 2, 1], ['set', 2, 1]]],
			// a derived dispatches it, which does not throw; later reads do not evaluate it until the next event
			['destroy', 4],
			['act', [['assign', 0, 1], ['derived', 2]]],
			['act', [['derived', 2]]],
			['act', [['change', 3]]],
			['act', [['derived', 2]]],
			// an effect that no longer reads current
			['effect', [['state', 0], ['when', 3, 0, [mq(3)]]]],
			['act', [['assign', 3, 0], ['set', 0, 3]]],
			change(3, false),
			['act', [['assign', 3, 1], ['set', 0, 4]]],
			change(3, true),
			['destroy', 0],
			change(0, false)
		]
	},
	{
		name: 'listener',
		spec: [M('listener')],
		description: 'One change listener is added when the first reaction reads current, and removed after the last reaction that depends on it was destroyed or stopped reading it',
		deriveds: [[mq(0)]],
		program: [
			['act', [['new', 'a'], ['new', 'b'], mq(0), mq(1)]],
			['effect', [['untrack', [mq(0)]]]],
			['effect', [mq(0), mq(0)]],
			['effect', [mq(0), mq(1)]],
			['effect', [['derived', 0]]],
			['destroy', 1],
			['destroy', 2],
			// the derived still depends on it, until the effect that reads the derived is destroyed
			change(0, true),
			['destroy', 3],
			['act', [['derived', 0]]],
			// a new subscription, ended by a run that does not read current
			['effect', [['state', 0], ['when', 0, 1, [mq(1), ['derived', 0]]]]],
			['act', [['assign', 0, 1], ['set', 0, 1]]],
			['act', [['set', 0, 2]]],
			change(1, true),
			['act', [['assign', 0, 0], ['set', 0, 3]]],
			['act', [['change', 1], ['change', 2]]]
		]
	},
	{
		name: 'window',
		spec: ['lib.window.value'],
		description: 'current of each export is the property of window at the time of the read, inside and outside a reaction; its events run the readers again',
		deriveds: EXPORTS.map((e) => [['current', e]]),
		program: [
			['act', EXPORTS.map((e) => ['current', e])],
			// new values without an event, inside and outside untrack
			['act', [...EXPORTS.flatMap((e, i) => [['prop', e, e === 'online' ? false : 100 + i], ['current', e], ['untrack', [['current', e]]]])]],
			['effect', EXPORTS.map((e) => ['current', e])],
			...EXPORTS.map((_, i) => ['effect', [['derived', i]]]),
			// a second read in the same run
			['effect', [['state', 0], ['when', 0, 1, EXPORTS.flatMap((e, i) => [['current', e], ['prop', e, e === 'online' ? true : 200 + i], ['current', e]])]]],
			['act', [['assign', 0, 1], ['set', 0, 1]]],
			['destroy', 11],
			set('scrollX', 5, 'scroll'),
			set('scrollY', 6, 'scroll'),
			set('innerWidth', 7, 'resize'),
			set('innerHeight', 8, 'resize'),
			set('outerWidth', 9, 'resize'),
			set('outerHeight', 10, 'resize'),
			set('screenLeft', 11, 'frame'),
			set('screenTop', 12, 'frame'),
			['act', [['fire', 'frame']]],
			set('online', false, 'offline'),
			set('online', true, 'online'),
			// the lists of the ratio: 0 (the first ratio), then a new one after each change
			['act', [['prop', 'devicePixelRatio', 2], ['change', 0]]],
			['act', [['prop', 'devicePixelRatio', 3], ['change', 0]]],
			['act', [['change', 1]]],
			['act', EXPORTS.map((e) => ['current', e])],
			...EXPORTS.map((_, i) => ['destroy', i]),
			['destroy', 10],
			['act', [['prop', 'scrollX', 300], ['fire', 'scroll'], ['fire', 'resize'], ['fire', 'frame'], ['fire', 'online'], ['current', 'scrollX']]]
		]
	},
	{
		name: 'server',
		spec: [M('server'), 'lib.window.server'],
		description: 'On the server, current of a MediaQuery is the fallback, or false, matchMedia is not called, current of each export is undefined, and no listener is added',
		variant: 'server',
		deriveds: [[mq(0), mq(1)], EXPORTS.map((e) => ['current', e])],
		program: [
			['act', [['new', 'on', true], ['new', 'on'], ['new', '(on)', false], ['new', 'a', 'text'], ['new', 'a', 0], ['new', 'a', null], ['new', 'a', '']]],
			['act', [mq(0), mq(1), mq(2), mq(3), mq(4), mq(5), mq(6), ['untrack', [mq(0)]]]],
			['act', EXPORTS.map((e) => ['current', e])],
			['act', [['derived', 0], ['derived', 1]]],
			['effect', [mq(0), ['current', 'scrollX']]],
			['act', [['prop', 'scrollX', 5], ['fire', 'scroll'], ['fire', 'frame'], ['current', 'scrollX'], mq(0)]]
		]
	}
];

/* Random programs: segments, each with new objects and effects of its own that it destroys at the end. */

/** mulberry32 @param {number} a */
function random(a) {
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

{
	const [seed, count] = fuzz ?? [1, 6];
	const rnd = random(seed);
	const int = (/** @type {number} */ n) => Math.floor(rnd() * n);
	const pick = (/** @type {any[]} */ l) => l[int(l.length)];
	const events = ['scroll', 'resize', 'frame', 'online', 'offline'];
	const value = (/** @type {string} */ e) => (e === 'online' ? int(2) === 1 : int(4));
	/** @param {number} max the deriveds that may be read @param {boolean} act */
	const body = (max, act, depth = 0) => {
		/** @type {Instr[]} */
		const out = [];
		for (let n = 1 + int(4); n > 0; n--) {
			const x = rnd();
			if (x < 0.3) out.push(mq(int(3)));
			else if (x < 0.42) out.push(['current', pick(EXPORTS)]);
			else if (x < 0.62 && max > 0) out.push(['derived', int(max)]);
			else if (x < 0.7) out.push(['state', int(2)]);
			else if (x < 0.8 && depth === 0) out.push(['untrack', body(max, act, 1)]);
			else if (!act) out.push(['when', 0, 1, depth === 0 ? body(max, act, 1) : [mq(int(3))]]);
			else if (x < 0.84) out.push(['set', int(2), int(3)]);
			else if (x < 0.88) out.push(['assign', 0, int(2)]);
			else if (x < 0.94) {
				const l = 1 + int(3);
				out.push(['matches', l, int(2) === 1], ...(int(4) ? [['change', l]] : []));
			} else {
				const e = pick(EXPORTS.slice(0, 9));
				out.push(['prop', e, value(e)], ['fire', pick(events)]);
			}
		}
		return out;
	};
	/** @type {any[]} */
	const program = [['act', [['new', 'a'], ['new', 'on'], ['new', 'print']]]];
	let effects = 0;
	for (let s = 0; s < count; s++) {
		/** @type {number[]} */
		const alive = [];
		for (let n = 14; n > 0; n--) {
			const x = rnd();
			if (x < 0.35 || alive.length === 0) {
				program.push(['effect', body(4, false)]);
				alive.push(effects++);
			} else if (x < 0.45) program.push(['destroy', alive.splice(int(alive.length), 1)[0]]);
			else if (x < 0.65) program.push(change(int(3), int(2) === 1));
			else program.push(['act', body(4, true)]);
		}
		for (const e of alive) program.push(['destroy', e]);
	}
	tests.push({
		name: 'random-programs',
		spec: [M('current'), M('reactive'), M('listener'), M('construct'), 'lib.window.value'],
		description: 'A random program over three MediaQuery objects, the exports of svelte/reactivity/window, four deriveds, effects and events',
		deriveds: [body(0, false), body(1, false), body(2, false), body(3, false)],
		program
	});
}

/* NormalizeMediaQuery: the queries, and what matchMedia gets. */
const separators = ['\t', '\n', '\v', '\f', '\r', ' ', '\u00a0', '\u1680', '\u2000', '\u200a', '\u2028', '\u2029', '\u202f', '\u205f', '\u3000', '\ufeff', ','];
const queries = [
	'min-width: 800px',
	'(min-width: 800px)',
	'',
	// step 1: a parenthesized part, with at least one code unit that is no line terminator
	'()',
	'( )',
	'(',
	'a)(b',
	'a(b)c',
	'())',
	'(()',
	'(a\nb)',
	'(a\n(b)',
	'(\n)(a)',
	'(a\u2028)',
	'(a\u0085)',
	'(\ud83d)',
	'(\ud83d\ude00)',
	// step 3: the words
	...['all', 'print', 'screen', 'and', 'or', 'not', 'only'],
	'Screen',
	'SCREEN',
	'screens',
	'xor',
	'band',
	'on-ly',
	'not(a',
	'screen;',
	'\ud83dscreen',
	'a and b',
	'random,screen',
	' , only , ',
	'a or',
	// what separates words, and what does not
	...separators.map((c) => `a${c}print`),
	...['\u0085', '\u180e', '\u200b', '\u2060', ';', '/'].map((c) => `a${c}print`)
];
/** @param {string} s */
const units = (s) => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
/** @type {number[][]} */
const normalized = run('media-query-normalize', queries.map(units));

/** A string literal in ASCII. @param {string} s */
const literal = (s) => JSON.stringify(s).replace(/[\u007f-\uffff]/g, (c) => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0'));

const NOTE = '// Generated by tools/lean-packages/20-stdlib-reactivity-07.js. Do not edit: regenerate.\n';

const SETUP = `${NOTE}
/** What happens. */
export const log = [];

/** The properties of window (and navigator.onLine) before the program. */
const values = ${JSON.stringify(props)};
const matching = ${JSON.stringify(matching)};

for (const name in values) {
	const [target, key] = name === 'online' ? [navigator, 'onLine'] : [window, name];
	Object.defineProperty(target, key, { get: () => values[name], set() {}, configurable: true });
}
export const setProperty = (name, value) => (values[name] = value);

/** Logs the listeners that are added to and removed from an event target. */
function observe(target, name) {
	const { addEventListener, removeEventListener } = target;
	target.addEventListener = function (type, ...rest) {
		const text = name(type);
		if (text) log.push(\`add \${text}\`);
		addEventListener.call(this, type, ...rest);
	};
	target.removeEventListener = function (type, ...rest) {
		const text = name(type);
		if (text) log.push(\`remove \${text}\`);
		removeEventListener.call(this, type, ...rest);
	};
}
observe(window, (type) => ['scroll', 'resize', 'online', 'offline'].includes(type) && type);

/** The media query lists, in the order of the calls of matchMedia. */
export const lists = [];
window.matchMedia = (media) => {
	log.push(\`matchMedia \${media}\`);
	const list = new window.EventTarget();
	const number = lists.length;
	observe(list, (type) => \`\${type} of list \${number}\`);
	list.media = media;
	list.matches = matching.includes(media);
	lists.push(list);
	return list;
};

/** The requests of the next animation frame. A request made by a callback of a frame is not logged. */
let requests = new Map();
let next = 1;
let ticking = false;
globalThis.requestAnimationFrame = window.requestAnimationFrame = (callback) => {
	if (!ticking) log.push('add frame');
	requests.set(next, callback);
	return next++;
};
globalThis.cancelAnimationFrame = window.cancelAnimationFrame = (id) => {
	if (requests.delete(id)) log.push('remove frame');
};

export function fire(event) {
	if (event !== 'frame') return window.dispatchEvent(new window.Event(event));
	const callbacks = requests;
	requests = new Map();
	ticking = true;
	for (const callback of callbacks.values()) callback(0);
	ticking = false;
}
export const change = (l) => lists[l].dispatchEvent(new window.Event('change'));
`;

const MAIN = `${NOTE}import { log, lists, setProperty, fire, change } from './setup.js';
import { untrack } from 'svelte';
import { MediaQuery } from 'svelte/reactivity';
import * as exports from 'svelte/reactivity/window';

export { log };

/** The MediaQuery objects, variables that are not reactive, and state variables. */
const objects = [];
const variables = [];
class State {
	value = $state(0);
}
const states = [new State(), new State(), new State()];

const show = (v) => (v === undefined ? 'u' : typeof v === 'string' ? \`(\${v})\` : String(v));

/** Runs a function, given as a list of instructions; returns the text of what it observed. */
function run(body, text = '') {
	for (const [op, x, y, z] of body) {
		if (op === 'state') text += show(states[x].value) + ';';
		else if (op === 'derived') text += show(deriveds[x]()) + ';';
		else if (op === 'ext') text += show(variables[x]) + ';';
		else if (op === 'set') states[x].value = y;
		else if (op === 'assign') variables[x] = y;
		else if (op === 'when') text = variables[x] === y ? run(z, text) : text;
		else if (op === 'untrack') text = untrack(() => run(x, text));
		else if (op === 'new') objects.push(new MediaQuery(x, y));
		else if (op === 'current') text += show((typeof x === 'number' ? objects[x] : exports[x]).current) + ';';
		else if (op === 'prop') setProperty(x, y);
		else if (op === 'matches') lists[x].matches = y;
		else if (op === 'change') change(x);
		else if (op === 'fire') fire(x);
		else throw new Error(op);
	}
	return text;
}

/** Runs a function and logs its result. */
function logged(name, body) {
	const text = run(body);
	log.push(\`\${name} (\${text})\`);
	return text;
}

function evaluated(body, d) {
	const value = $derived.by(() => logged(\`d\${d}\`, body));
	return () => value;
}
let deriveds;
export const setup = (bodies) => (deriveds = bodies.map(evaluated));

const effects = [];
export function perform([op, x]) {
	if (op === 'effect') {
		const name = \`e\${effects.length}\`;
		effects.push(
			$effect.root(() => {
				$effect(() => {
					logged(name, x);
				});
			})
		);
	} else if (op === 'destroy') effects[x]();
	else logged('act', x);
}
`;

const HEAD = `// Generated by tools/lean-packages/20-stdlib-reactivity-07.js from the Lean model of MediaQuery and
// svelte/reactivity/window (formal/lean/SvelteStdlib/Pkg20StdlibReactivity07.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @param {any} v @returns {string} */
const lit = (v) => (typeof v === 'string' ? `'${v}'` : Array.isArray(v) ? `[${v.map(lit).join(', ')}]` : JSON.stringify(v));

/** @param {Test} t */
function testFile(t) {
	const [first, ...events] = model(t);
	const server = t.variant === 'server';
	return `${HEAD}
const deriveds = [${t.deriveds.map((d) => `\n	${lit(d)}`).join(',')}
];

// each statement, and what happens until the end of the flush after it
const program = [
${t.program.map((s, i) => `	[${lit(s)}, ${lit(events[i])}]`).join(',\n')}
];

export default defineTest({
	spec: ${lit(t.spec)},
	description: ${JSON.stringify(`${t.description} (generated from the Lean model)`)},
	kind: 'runtime',
	isolate: true, // setup.js replaces parts of the browser before svelte/reactivity/window is evaluated
	modes: ['${server ? 'server' : 'client'}'],

	${server ? 'testServer({ module, assert })' : 'test({ module, assert, flushSync })'} {
		const { log, setup, perform } = module;
		// the evaluation of the module svelte/reactivity/window
		assert.deepEqual(log.sort(), ${lit(first)});
		setup(deriveds);
		for (const [n, [statement, events]] of program.entries()) {
			log.length = 0;
			perform(statement);${server ? '' : '\n			flushSync();'}
			assert.deepEqual(log.sort(), events, \`statement \${n}: \${JSON.stringify(statement)}\`);
		}
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const t of tests) {
	files.set(`${t.name}/test.js`, testFile(t));
	files.set(`${t.name}/main.svelte.js`, MAIN);
	files.set(`${t.name}/setup.js`, SETUP);
}
files.set(
	'normalize/test.js',
	`${HEAD}
// each query, and whether matchMedia gets it in parentheses
const queries = [
${queries
	.map((q, i) => {
		const got = String.fromCharCode(...normalized[i]);
		if (got !== q && got !== `(${q})`) throw new Error(`normalize: ${literal(q)}`);
		return `	[${literal(q)}, ${got !== q}]`;
	})
	.join(',\n')}
];

export default defineTest({
	spec: ${lit([M('normalize')])},
	description: 'The query that matchMedia gets: wrapped in parentheses unless it contains a parenthesized part or one of seven words (generated from the Lean model)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert, window }) {
		const previous = window.matchMedia;
		const calls = [];
		window.matchMedia = (media) => {
			calls.push(media);
			return new window.EventTarget();
		};
		try {
			for (const [query] of queries) new module.MediaQuery(query);
		} finally {
			window.matchMedia = previous;
		}
		assert.deepEqual(calls, queries.map(([query, wrapped]) => (wrapped ? \`(\${query})\` : query)));
	}
});
`
);
files.set('normalize/main.svelte.js', `${NOTE}export { MediaQuery } from 'svelte/reactivity';\n`);

const count = tests.length + 1;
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
