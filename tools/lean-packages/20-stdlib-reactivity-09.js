#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-09) for `writable` and `readable` of svelte/store
 * (chapter 20) from the Lean model of SvelteStdlib/Pkg20StdlibReactivity09*.lean: the command `svelte-model writable`, which runs
 * the function that the theorems are about.
 *
 * A program has functions, with a body for each call (the last one is for all further calls), and a main part. The bodies call
 * the methods of stores, unsubscribers and their own arguments. main.svelte.js interprets the same data that the model runs, and the
 * test compares the calls of the functions, with their arguments, in order.
 *
 * What the programs avoid: an invalidate callback or a run callback that throws during a delivery (the reference then delivers
 * nothing any more in the whole process; implementation-defined, sec-store-notification-queue), and a start function that throws
 * (implementation-defined, sec-storesubscribe). In the random programs of the suite, stop functions call nothing; those of --fuzz
 * do, as does the test `stopping`.
 *
 *   node tools/lean-packages/20-stdlib-reactivity-09.js [--check]
 *   node tools/lean-packages/20-stdlib-reactivity-09.js --fuzz 1,500   # compare more random programs with the reference
 *
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const NAME = '20-stdlib-reactivity-09';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const OUT = path.join(ROOT, 'tests', 'suite', `90-formal-pkg-${NAME}`);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal', 'lean', '.lake', 'build', 'bin', 'svelte-model');
const check = process.argv.includes('--check');
const fuzz = process.argv.includes('--fuzz') ? process.argv[process.argv.indexOf('--fuzz') + 1].split(',').map(Number) : null;

/**
 * @typedef {any[]} Stmt
 * @typedef {{ name: string, fns: Record<string, Stmt[][]>, main: Stmt[] }} Program
 */

/** @param {Program} p @returns {{ log: string[], queue: number, result: string } | { error: string }} */
function model(p) {
	const input = JSON.stringify({ fns: Object.entries(p.fns).map(([name, calls]) => ({ name, calls })), main: p.main });
	try {
		return JSON.parse(execFileSync(BIN, ['writable'], { input, encoding: 'utf8', maxBuffer: 1 << 28, stdio: ['pipe', 'pipe', 'ignore'] }));
	} catch (/** @type {any} */ e) {
		return JSON.parse(e.stdout);
	}
}

/* Expressions. */
const undef = ['undefined'];
const NaN_ = ['NaN'];
const arg = (/** @type {number} */ i) => ['arg', i];
const fn = (/** @type {string} */ name) => ['fn', name];
const method = (/** @type {number} */ s, /** @type {string} */ key) => ['store', s, key];
/* Statements. */
const say = (/** @type {any} */ v) => ['call', fn('say'), v];
const writable = (/** @type {any[]} */ ...a) => ['writable', ...a];
const readable = (/** @type {any[]} */ ...a) => ['readable', ...a];
const set = (/** @type {number} */ s, /** @type {any} */ v) => ['set', s, v];
const update = (/** @type {number} */ s, /** @type {string} */ f) => ['update', s, fn(f)];
const subscribe = (/** @type {number} */ s, /** @type {string} */ f, /** @type {string} */ inv = '') => ['subscribe', s, fn(f), ...(inv ? [fn(inv)] : [])];
const unsubscribe = (/** @type {number} */ h) => ['unsubscribe', h];
const attempt = (/** @type {any[]} */ ...b) => ['try', ...b];
const result = (/** @type {any} */ v) => ['return', v];
const nop = [[]];

const R = (/** @type {string} */ s) => `lib.store.${s}`;
const W = (/** @type {string} */ s) => `lib.store.writable.${s}`;

/** @type {{ name: string, spec: string[], description: string, programs: Program[] }[]} */
const tests = [
	{
		name: 'shape',
		spec: [W('shape'), R('readable')],
		description: 'The own properties of the objects that writable and readable return; their functions work without a this value',
		programs: [
			{
				name: 'properties',
				fns: { start: nop, a: nop, plus: [[result(5)]] },
				main: [writable(1), writable(undef, fn('start')), readable(1), readable(undef, fn('start')), ['shape', 0], ['shape', 1], ['shape', 2], ['shape', 3]]
			},
			{
				name: 'detached',
				fns: { a: nop, plus: [[result(5)]] },
				main: [writable(1), ['call', method(0, 'subscribe'), fn('a')], ['call', method(0, 'set'), 2], ['call', method(0, 'update'), fn('plus')], readable(3), ['call', method(1, 'subscribe'), fn('a')]]
			}
		]
	},
	{
		name: 'first-call',
		spec: [W('initial'), W('set')],
		description: 'subscribe calls run once with the current value before it returns; a set in that call notifies the new subscriber too',
		programs: [
			{ name: 'once', fns: { a: nop, b: nop, say: nop }, main: [writable(0), subscribe(0, 'a'), say('a'), set(0, 1), subscribe(0, 'b'), say('b'), writable(), subscribe(1, 'b'), say('c')] },
			{
				name: 'run writes the store',
				fns: { a: [[set(0, 1), say('set')], []], b: nop, c: [[set(0, 2), say('set')], []], say: nop },
				main: [writable(0), subscribe(0, 'a'), say('a'), subscribe(0, 'b'), say('b'), subscribe(0, 'c'), say('c')]
			},
			{
				name: 'while start runs, the store is not started: the set notifies nobody',
				fns: { start: [[subscribe(0, 'n'), say('returned')]], n: [[set(0, 1)], []], a: nop, say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a'), say('returned'), set(0, 2)]
			},
			{
				name: 'in a delivery, the notification of the set is queued',
				fns: { a: [[], [subscribe(1, 'n'), say('returned')], []], n: [[set(1, 1)], []], say: nop },
				main: [writable(0), writable(0), subscribe(0, 'a'), set(0, 1), say('set returned')]
			}
		]
	},
	{
		name: 'safe-not-equal',
		spec: [R('safe-not-equal'), W('set')],
		description: 'A set notifies unless the values are === or both NaN; every value is a change of an object or a function',
		programs: [
			{
				name: 'primitives',
				fns: { a: nop, say: nop },
				main: [
					writable(0),
					subscribe(0, 'a'),
					...[0, ['-0'], 1, 1, NaN_, NaN_, 1, '1', '1', '', false, false, null, undef, undef, null, null, 0].flatMap((v) => [say(v), set(0, v)])
				]
			},
			{
				name: 'objects and functions',
				fns: { a: nop, f: nop, say: nop },
				main: [writable(['object', 0]), subscribe(0, 'a'), ...[['object', 0], ['object', 0], ['object', 1], fn('f'), fn('f'), 1, 1].flatMap((v) => [say(v), set(0, v)])]
			}
		]
	},
	{
		name: 'order',
		spec: [W('order'), W('set')],
		description: 'Subscribers are called in the order of their subscriptions, a function once for each subscription',
		programs: [
			{
				name: 'the same function several times',
				fns: { a: nop, b: nop, say: nop },
				main: [
					writable(0),
					subscribe(0, 'a'),
					subscribe(0, 'b'),
					subscribe(0, 'a'),
					say(1),
					set(0, 1),
					unsubscribe(0),
					say(2),
					set(0, 2),
					subscribe(0, 'b'),
					subscribe(0, 'b'),
					say(3),
					set(0, 3),
					unsubscribe(1),
					say(4),
					set(0, 4)
				]
			},
			{
				name: 'set as a run callback of another store',
				fns: { a: nop, say: nop },
				main: [writable(0), writable(9), subscribe(1, 'a'), ['subscribe', 0, method(1, 'set')], subscribe(0, 'a'), say(1), set(0, 1), say(2), set(0, 2)]
			}
		]
	},
	{
		name: 'queue-reentrant',
		spec: [R('queue.reentrant'), W('set')],
		description: 'A set during a delivery returns before its notifications are delivered; they follow the queued ones, before the outermost set returns',
		programs: [
			{
				name: 'one store',
				fns: { a: [[], [set(0, 2), say('a set'), set(0, 3)], []], b: nop, say: nop },
				main: [writable(0), subscribe(0, 'a'), subscribe(0, 'b'), set(0, 1), say('returned')]
			},
			{
				name: 'two stores',
				fns: { a: [[], [set(1, 1), say('a set')], []], b: nop, c: [[], [set(0, 5), set(1, 6), say('c set')], []], d: nop, say: nop },
				main: [writable(0), writable(0), subscribe(0, 'a'), subscribe(1, 'c'), subscribe(0, 'b'), subscribe(1, 'd'), set(0, 1), say('returned'), set(1, 7), say('returned')]
			}
		]
	},
	{
		name: 'queue-snapshot',
		spec: [R('queue.snapshot')],
		description: 'A subscriber that is unsubscribed during a delivery still gets its queued notification; one that subscribes gets only the call of its subscribe',
		programs: [
			{
				name: 'unsubscribe a later subscriber, and itself',
				fns: { a: [[], [unsubscribe(1), unsubscribe(0)], []], b: nop, c: nop, say: nop },
				main: [writable(0), subscribe(0, 'a'), subscribe(0, 'b'), subscribe(0, 'c'), say(1), set(0, 1), say(2), set(0, 2)]
			},
			{
				name: 'subscribe',
				fns: { a: [[], [subscribe(0, 'b'), say('subscribed')], []], b: nop, c: nop, say: nop },
				main: [writable(0), subscribe(0, 'a'), subscribe(0, 'c'), say(1), set(0, 1), say(2), set(0, 2)]
			},
			{
				name: 'the last subscriber leaves, and the store starts again',
				fns: { start: [[result(fn('stop'))]], stop: nop, a: [[], [unsubscribe(0), unsubscribe(1), subscribe(0, 'c')], []], b: nop, c: nop, say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a'), subscribe(0, 'b'), say(1), set(0, 1), say(2), set(0, 2)]
			}
		]
	},
	{
		name: 'invalidate',
		spec: [W('invalidate')],
		description: 'set calls the invalidate callbacks of the subscribers without arguments, before the first run callback; a set without a change does not',
		programs: [
			{
				name: 'order',
				fns: { a: nop, b: nop, c: nop, i: nop, j: nop, say: nop },
				main: [writable(0), subscribe(0, 'a', 'i'), subscribe(0, 'b'), subscribe(0, 'c', 'j'), subscribe(0, 'c', 'i'), say(1), set(0, 1), say('equal'), set(0, 1), ['subscribe', 0, fn('b'), undef], say(2), set(0, 2)]
			},
			{
				name: 'in a set during a delivery',
				fns: { a: [[], [set(0, 2), say('set')], []], b: nop, i: nop, j: nop, say: nop },
				main: [writable(0), subscribe(0, 'a', 'i'), subscribe(0, 'b', 'j'), set(0, 1)]
			}
		]
	},
	{
		name: 'invalidate-unsubscribe',
		spec: [W('invalidate-unsubscribe')],
		description: 'A subscriber that an invalidate callback unsubscribes before the set reached it is not notified; one that was reached is',
		programs: [
			{
				name: 'a later one, an earlier one and itself',
				fns: { a: nop, b: nop, c: nop, d: nop, i: nop, j: [[unsubscribe(0), unsubscribe(1), unsubscribe(3)], []], k: nop, say: nop },
				main: [writable(0), subscribe(0, 'a', 'i'), subscribe(0, 'b', 'j'), subscribe(0, 'c', 'k'), subscribe(0, 'd', 'k'), say(1), set(0, 1), say(2), set(0, 2)]
			},
			{
				name: 'all of them',
				fns: { start: [[result(fn('stop'))]], stop: nop, a: nop, b: nop, i: [[unsubscribe(1), unsubscribe(0)], []], say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a', 'i'), subscribe(0, 'b', 'i'), say(1), set(0, 1), say(2), set(0, 2)]
			}
		]
	},
	{
		name: 'invalidate-subscribe',
		spec: [W('invalidate-subscribe')],
		description: 'A subscriber that an invalidate callback subscribes is called with the new value by subscribe and again by the set',
		programs: [
			{
				name: 'new subscribers',
				fns: { a: nop, b: nop, c: nop, i: [[subscribe(0, 'c', 'j')], []], j: [[subscribe(0, 'b')], []], say: nop },
				main: [writable(0), subscribe(0, 'a', 'i'), subscribe(0, 'b'), say(1), set(0, 1), say(2), set(0, 2)]
			},
			{
				name: 'that leaves again before the set reaches it',
				fns: { a: nop, b: nop, i: [[subscribe(0, 'b'), unsubscribe(1)], []], say: nop },
				main: [writable(0), subscribe(0, 'a', 'i'), say(1), set(0, 1), say(2), set(0, 2)]
			}
		]
	},
	{
		name: 'invalidate-set',
		spec: [W('invalidate-set')],
		description: 'A set in an invalidate callback is performed completely; the outer set then delivers the later value from that subscriber on',
		programs: [
			{
				name: 'by the first subscriber: the nested set delivers',
				fns: { a: nop, b: nop, i: [[set(0, 2), say('set')], []], j: nop, say: nop },
				main: [writable(0), subscribe(0, 'a', 'i'), subscribe(0, 'b', 'j'), set(0, 1), say('returned')]
			},
			{
				name: 'by a later subscriber: the nested set enqueues',
				fns: { a: nop, b: nop, c: nop, i: nop, j: [[set(0, 2), set(0, 2), say('set')], []], say: nop },
				main: [writable(0), subscribe(0, 'a', 'i'), subscribe(0, 'b', 'j'), subscribe(0, 'c'), set(0, 1), say('returned')]
			},
			{
				name: 'with update, back to the old value',
				fns: { a: nop, b: nop, back: [[result(0)]], i: nop, j: [[update(0, 'back')], []], say: nop },
				main: [writable(0), subscribe(0, 'a', 'i'), subscribe(0, 'b', 'j'), set(0, 1), say('returned'), set(0, 0)]
			},
			{
				name: 'another store, when the queue is not empty',
				fns: { a: nop, b: nop, c: nop, j: [[set(1, 5), say('set')], []], say: nop },
				main: [writable(0), writable(0), subscribe(1, 'c'), subscribe(0, 'a'), subscribe(0, 'b', 'j'), set(0, 1), say('returned')]
			}
		]
	},
	{
		name: 'idle',
		spec: [W('idle-set'), W('start')],
		description: 'set and update on a store without subscribers store the value and do not call start; the next subscriber gets it',
		programs: [
			{
				name: 'before the first and after the last subscriber',
				fns: { start: [[say('started'), result(fn('stop'))]], stop: nop, a: nop, plus: [[result(7)], [result(8)]], say: nop },
				main: [writable(0, fn('start')), set(0, 1), set(0, 2), subscribe(0, 'a'), unsubscribe(0), update(0, 'plus'), say('updated'), subscribe(0, 'a'), unsubscribe(1), set(0, 3), update(0, 'plus'), subscribe(0, 'a')]
			},
			{
				name: 'equal values are not stored, and start may set the store again',
				fns: { start: [[], [['call', arg(0), 9]]], a: nop, say: nop },
				main: [writable(0, fn('start')), set(0, ['-0']), subscribe(0, 'a'), unsubscribe(0), set(0, 1), subscribe(0, 'a')]
			}
		]
	},
	{
		name: 'update',
		spec: [W('update')],
		description: 'update calls its argument with the value as the only argument, and then behaves as set with the result',
		programs: [
			{
				name: 'changes, equal results, objects',
				fns: { a: nop, f: [[result(1)], [result(1)], [result(['object', 0])], [result(arg(0))], [], [result(NaN_)], [result(arg(0))]], say: nop },
				main: [writable(0), subscribe(0, 'a'), ...[1, 2, 3, 4, 5, 6, 7].flatMap((i) => [say(i), update(0, 'f')])]
			},
			{
				name: 'that sets the store itself, in a delivery, and throws',
				fns: { a: [[], [update(0, 'g')], []], f: [[set(0, 5), say('set'), result(6)], [set(0, 6), ['throw']]], g: [[result(3)]], say: nop },
				main: [writable(0), subscribe(0, 'a'), set(0, 1), say('returned'), update(0, 'f'), say('returned'), attempt(update(0, 'f'))]
			}
		]
	},
	{
		name: 'start',
		spec: [W('start'), W('start-set')],
		description: 'start is called with set and update when a store without subscribers gets one, before its run callback; what it sets is the value of that call and no notification',
		programs: [
			{
				name: 'values set by start',
				fns: {
					start: [[['call', arg(0), 1], ['call', arg(0), 2], ['call', arg(1), fn('f')], say('end')], [], [['call', arg(0), 9], say('end')]],
					f: [[result(3)]],
					a: nop,
					b: nop,
					say: nop
				},
				main: [
					writable(0, fn('start')),
					subscribe(0, 'a'),
					subscribe(0, 'b'),
					set(0, 4),
					unsubscribe(0),
					unsubscribe(1),
					subscribe(0, 'b'),
					unsubscribe(2),
					subscribe(0, 'a'),
					say('again'),
					set(0, 5)
				]
			},
			{
				name: 'a subscriber that start adds, and a store that it sets',
				fns: { start: [[subscribe(0, 'b'), ['call', arg(0), 1], set(1, 1), say('end')]], a: nop, b: nop, c: nop, say: nop },
				main: [writable(0, fn('start')), writable(0), subscribe(1, 'c'), subscribe(0, 'a'), say('set'), set(0, 2)]
			},
			{
				name: 'the first subscriber joins in an invalidate callback, and the set visits it too',
				fns: { start: [[], [['call', arg(0), 7], say('end')]], a: nop, b: nop, i: [[unsubscribe(0), subscribe(0, 'b'), say('subscribed')]], say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a', 'i'), set(0, 1), say('returned')]
			}
		]
	},
	{
		name: 'stopping',
		spec: [W('unsubscribe-idempotent'), W('start-set'), W('set')],
		description: '[[Stop]] is null only after the stop function returned: what a store does while its stop function runs, and after it threw',
		programs: [
			{
				name: 'the stop function calls an unsubscriber that was called before',
				fns: { start: [[result(fn('stop'))]], stop: [[unsubscribe(0)], [unsubscribe(0)], []], a: nop, b: nop, say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a'), subscribe(0, 'b'), unsubscribe(0), say(1), unsubscribe(1), say(2), unsubscribe(1), unsubscribe(0), say(3)]
			},
			{
				name: 'the stop function throws',
				fns: { start: [[result(fn('stop'))]], stop: [[['throw']], []], a: nop, say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a'), attempt(unsubscribe(0)), say(1), unsubscribe(0), say(2), unsubscribe(0), subscribe(0, 'a'), unsubscribe(0), say(3), set(0, 1), unsubscribe(1)]
			},
			{
				name: 'the result of start is not callable',
				fns: { start: [[result(5)], []], a: nop, say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a'), attempt(unsubscribe(0)), attempt(unsubscribe(0)), subscribe(0, 'a'), unsubscribe(0), say(1), unsubscribe(1), unsubscribe(0)]
			},
			{
				name: 'the stop function subscribes: start notifies, and then the store is not started until it has no subscribers again',
				fns: { start: [[result(fn('stop'))], [['call', arg(0), 11], say('end')], []], stop: [[subscribe(0, 'b')]], a: nop, b: nop, say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a'), unsubscribe(0), say(1), set(0, 1), subscribe(0, 'a'), set(0, 2), say(2), unsubscribe(1), unsubscribe(2), subscribe(0, 'a'), set(0, 3)]
			}
		]
	},
	{
		name: 'stop-result',
		spec: [W('stop-result')],
		description: 'A falsy result of start is ignored; a truthy one that is not callable makes the last unsubscriber throw a TypeError',
		programs: [
			{
				name: 'falsy',
				fns: { start: [undef, null, false, 0, ['-0'], NaN_, ''].map((v) => [result(v)]), a: nop, say: nop },
				main: [writable(0, fn('start')), ...[0, 1, 2, 3, 4, 5, 6].flatMap((h) => [subscribe(0, 'a'), attempt(unsubscribe(h)), say(h)])]
			},
			...[5, 'x', true, ['object', 0]].map((v, i) => ({
				name: `truthy ${i}`,
				fns: { start: [[result(v)]], a: nop, say: nop },
				main: [writable(0, fn('start')), subscribe(0, 'a'), subscribe(0, 'a'), attempt(unsubscribe(0)), say('others'), attempt(unsubscribe(1))]
			}))
		]
	},
	{
		name: 'unsubscribe-twice',
		spec: [W('unsubscribe-idempotent')],
		description: 'Further calls of an unsubscriber do nothing: not to the same function subscribed again, and not to the stop function',
		programs: [
			{
				name: 'with other subscriptions',
				fns: { start: [[result(fn('stop'))]], stop: nop, a: nop, b: nop, say: nop },
				main: [
					writable(0, fn('start')),
					subscribe(0, 'a'),
					unsubscribe(0),
					unsubscribe(0),
					say(1),
					subscribe(0, 'a'),
					unsubscribe(0),
					set(0, 1),
					subscribe(0, 'a'),
					unsubscribe(1),
					unsubscribe(1),
					unsubscribe(0),
					set(0, 2),
					say(2),
					unsubscribe(2),
					unsubscribe(1),
					unsubscribe(2)
				]
			}
		]
	},
	{
		name: 'readable',
		spec: [R('readable')],
		description: 'subscribe of readable behaves as that of writable, and start gets the functions set and update of the store',
		programs: [
			{
				name: 'set and update used later',
				fns: {
					start: [[['call', arg(0), 1], ['subscribe', 0, arg(0)], ['subscribe', 1, arg(1)], result(fn('stop'))]],
					stop: nop,
					plus: [[result(10)], [result(20)]],
					a: nop,
					b: nop,
					i: nop,
					say: nop
				},
				// the store 0 passes values to set, the store 1 passes functions to update
				main: [
					writable(5),
					writable(fn('plus')),
					readable(0, fn('start')),
					subscribe(2, 'a', 'i'),
					subscribe(2, 'b'),
					say('set'),
					set(0, 6),
					say('update'),
					set(1, fn('plus')),
					unsubscribe(2),
					unsubscribe(3)
				]
			},
			{ name: 'without start', fns: { a: nop, say: nop }, main: [readable(3), subscribe(0, 'a'), unsubscribe(0), say(1), readable(), subscribe(1, 'a')] }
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
	const value = () => pick([0, 1, 2, 3, 4, 5, NaN_, ['object', 0]]);
	const runs = ['a', 'b', 'c'];
	const statement = () => {
		const x = rnd();
		if (x < 0.4) return set(int(2), value());
		if (x < 0.5) return update(int(2), 'f');
		if (x < 0.75) return subscribe(int(2), pick(runs), rnd() < 0.6 ? pick(['i', 'j']) : '');
		return unsubscribe(int(5));
	};
	const body = (/** @type {number} */ n) => Array.from({ length: int(n + 1) }, statement);
	const calls = () => [...Array.from({ length: 3 + int(4) }, () => (rnd() < 0.5 ? [] : body(2))), []];
	const start = () => [[...(rnd() < 0.5 ? [['call', arg(0), value()]] : []), ...(rnd() < 0.3 ? [['call', arg(1), fn('f')]] : []), ...(rnd() < 0.3 ? body(1) : []), result(pick([fn('stop'), undef, 0]))], [result(fn('stop'))]];
	return {
		name: `random ${seed}`,
		fns: { s: start(), t: start(), stop: fuzz ? calls() : nop, a: calls(), b: calls(), c: calls(), i: calls(), j: calls(), f: Array.from({ length: 4 }, () => [result(value())]), say: nop },
		main: [writable(0, fn('s')), writable(1, rnd() < 0.5 ? fn('t') : undef), ...Array.from({ length: 5 }, () => subscribe(int(2), pick(runs), pick(['i', 'j', '']))), ...Array.from({ length: 6 }, statement).flatMap((s, i) => [say(i), s])]
	};
}

/** Programs that call an unsubscriber which does not exist, or that do not end, are left out. @param {Program} p */
function usable(p) {
	const m = model(p);
	return !('error' in m) && m.result === 'ok' && m.queue === 0 && m.log.length > 25 && m.log.length < 90;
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
		spec: [R('queue.reentrant'), R('queue.snapshot'), W('set'), W('order'), W('invalidate'), W('invalidate-unsubscribe'), W('invalidate-subscribe'), W('invalidate-set'), W('start'), W('start-set')],
		description: 'Random programs: callbacks of two stores that set, update, subscribe and unsubscribe',
		programs
	});
}

/** The interpreter of the programs. */
const MAIN = `// Generated by tools/lean-packages/${NAME}.js. Do not edit: regenerate.
import { readable, writable } from 'svelte/store';

/** Runs a program (see test.js); returns the calls of its functions. */
export function run({ fns, main }) {
	const log = [];
	const stores = [];
	const unsubscribers = [];
	const objects = [{}, {}];
	const functions = {};
	const read = (e, args) => {
		if (!Array.isArray(e)) return e;
		const [kind, x, key] = e;
		if (kind === 'NaN') return NaN;
		if (kind === '-0') return -0;
		if (kind === 'object') return objects[x];
		if (kind === 'fn') return functions[x];
		if (kind === 'arg') return args[x];
		if (kind === 'store') return stores[x][key];
		return undefined;
	};
	const show = (v) => {
		if (typeof v === 'function') return Object.keys(functions).find((name) => functions[name] === v) ?? 'function';
		if (objects.includes(v)) return \`object \${objects.indexOf(v)}\`;
		return typeof v === 'string' ? \`'\${v}'\` : Object.is(v, -0) ? '-0' : String(v);
	};
	const properties = (o) => {
		const text = ([key, d]) => \`\${key}:\${typeof d.value === 'function' ? 'function' : 'other'}:\${d.writable ? 'w' : ''}\${d.enumerable ? 'e' : ''}\${d.configurable ? 'c' : ''} \`;
		return Object.entries(Object.getOwnPropertyDescriptors(o)).map(text).join('');
	};
	// a statement; the result is an array with the value if it was \`return\`
	const execute = (body, args) => {
		for (const [op, x, ...rest] of body) {
			const values = () => rest.map((e) => read(e, args));
			if (op === 'writable' || op === 'readable') stores.push((op === 'writable' ? writable : readable)(read(x, args), ...values()));
			else if (op === 'call') (0, read(x, args))(...values());
			else if (op === 'set') stores[x].set(...values());
			else if (op === 'update') stores[x].update(...values());
			else if (op === 'subscribe') unsubscribers.push(stores[x].subscribe(...values()));
			else if (op === 'unsubscribe') unsubscribers[x]();
			else if (op === 'shape') log.push(properties(stores[x]));
			else if (op === 'return') return [read(x, args)];
			else if (op === 'throw') throw new Error('thrown');
			else if (op === 'try') {
				try {
					execute([x, ...rest], args);
				} catch (e) {
					log.push(e instanceof TypeError ? 'threw TypeError' : 'threw error');
				}
			}
		}
	};
	for (const [name, bodies] of Object.entries(fns)) {
		let calls = 0;
		functions[name] = (...args) => {
			log.push(\`\${name}(\${args.map(show).join(', ')})\`);
			return execute(bodies[Math.min(calls++, bodies.length - 1)], args)?.[0];
		};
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
		const fns = Object.entries(p.fns).map(([name, calls]) => `			${name}: ${lit(calls)}`);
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
		`// Generated by tools/lean-packages/${NAME}.js from the Lean model of writable and readable
// (formal/lean/SvelteStdlib/Pkg20StdlibReactivity09.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';

// the functions with a body for each call (the last one for all further calls), the main part, and the calls of the functions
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
	const source = path.join(ROOT, '.tools', 'scratch', 's09-fuzz.mjs');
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
