// Generates tests/suite/90-formal-pkg-21-stdlib-motion-13: programs that use `on` of `svelte/events`
// (sec-svelte-events) with other listeners, delegated event attributes and effects. The expected calls,
// runs of effects and values of `defaultPrevented` are those of `svelte-model events-on`, the executable of
// the Lean model (formal/lean/SvelteRender/Pkg21StdlibMotion13*.lean, Annex D).
//
// Usage: node tools/lean-packages/21-stdlib-motion-13.js [--check]
// SVELTE_MODEL_BIN names another executable than formal/lean/.lake/build/bin/svelte-model.
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-21-stdlib-motion-13';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- the cases ---------------------------------------------------------------------------------
const LISTENER = 'lib.events.on.listener';
const REMOVE = 'lib.events.on.remove';
const ORDER = 'lib.events.on.order';
const STOP = 'lib.events.on.stop';
const OPTIONS = 'lib.events.on.options';
const UNTRACKED = 'lib.events.on.untracked';

/**
 * Targets are named: `document`, `window`, `body`, an element, or a member of `targets`, each a new
 * EventTarget. Signals, abort controllers, calls of `on` and effects are numbered.
 * @typedef {{ capture?: boolean, once?: boolean, passive?: boolean, signal?: number }} Opts
 * @typedef {['get', number] | ['on' | 'listen', string, string, string, Opts?] | ['off', number]
 *   | ['abort', number] | ['dispatch', string, string, { bubbles?: boolean, cancelable?: boolean }?]} Act
 * @typedef {{ body?: Act[], stop?: boolean, imm?: boolean, throws?: boolean, prevent?: boolean }} Fn
 * @typedef {['run' | 'effect', ...Act[]] | ['set', number]} Step
 * `els`: elements, each inside the one before, with the function of their `onclick` attribute, if any.
 * @typedef {{ name: string, spec: string[], what: string, els?: [string, string?][], targets?: string[], fns: Record<string, Fn>, steps: Step[], random?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];
const log = {};
/** @param {string} x @returns {Step} */
const click = (x) => ['run', ['dispatch', x, 'click']];

cases.push(
	{
		name: 'listener-targets',
		spec: [LISTENER],
		what: 'on adds a listener to an element, the document, the window and an EventTarget that is not a node; the handler gets the target as this and the event as its only argument, only for events of the type',
		els: [['a'], ['b']],
		targets: ['t'],
		fns: { f: log },
		steps: [
			['run', ['on', 'a', 'custom', 'f'], ['on', 'document', 'custom', 'f'], ['on', 'window', 'custom', 'f'], ['on', 't', 'custom', 'f']],
			['run', ['dispatch', 'b', 'custom']],
			['run', ['dispatch', 'b', 'custom', { bubbles: false }]],
			['run', ['dispatch', 'a', 'custom', { bubbles: false }]],
			['run', ['dispatch', 'window', 'custom']],
			['run', ['dispatch', 't', 'custom', { bubbles: false }]],
			['run', ['dispatch', 'b', 'other']]
		]
	},
	{
		name: 'listener-twice',
		spec: [LISTENER, REMOVE],
		what: 'two calls of on with the same handler add two listeners, each with its own remove function; addEventListener adds one',
		els: [['a']],
		fns: { f: log, g: log },
		steps: [
			['run', ['on', 'a', 'click', 'f'], ['listen', 'a', 'click', 'g'], ['on', 'a', 'click', 'f'], ['listen', 'a', 'click', 'g']],
			click('a'),
			['run', ['off', 0]],
			click('a'),
			['run', ['off', 1]],
			click('a')
		]
	},
	{
		name: 'remove-again',
		spec: [REMOVE],
		what: 'the function that on returned removes its listener only, and calling it again has no effect, also after a new listener was added',
		els: [['a']],
		targets: ['t'],
		fns: { f: log, g: log },
		steps: [
			['run', ['on', 'a', 'click', 'f'], ['on', 'a', 'click', 'g'], ['on', 't', 'click', 'f']],
			['run', ['off', 0], ['off', 0]],
			click('a'),
			['run', ['on', 'a', 'click', 'f']],
			['run', ['off', 0]],
			click('a'),
			['run', ['off', 2], ['off', 2]],
			click('t')
		]
	},
	{
		name: 'remove-options',
		spec: [REMOVE, OPTIONS],
		what: 'the options are passed to removeEventListener: a listener with capture, once or passive is removed',
		els: [['a'], ['b']],
		fns: { f: log, g: log },
		steps: [
			['run', ['on', 'a', 'click', 'f', { capture: true }], ['on', 'a', 'click', 'g'], ['on', 'a', 'click', 'f', { once: true }], ['on', 'a', 'click', 'f', { passive: true, capture: true }]],
			click('b'),
			['run', ['off', 0]],
			click('b'),
			['run', ['off', 3]],
			click('b'),
			['run', ['on', 'a', 'click', 'f', { once: true, capture: true }], ['off', 4]],
			click('b')
		]
	},
	{
		name: 'remove-during',
		spec: [REMOVE],
		what: 'a handler removes its own listener, a later one of the same node and one of an outer node while the event is dispatched: the removed listeners are not called',
		els: [['a'], ['b']],
		fns: { r: { body: [['off', 0], ['off', 2], ['off', 3]] }, f: log, g: log },
		steps: [
			['run', ['on', 'b', 'click', 'r'], ['on', 'b', 'click', 'f'], ['on', 'b', 'click', 'g'], ['on', 'a', 'click', 'g'], ['on', 'a', 'click', 'f']],
			click('b'),
			click('b')
		]
	},
	{
		name: 'add-during',
		spec: [LISTENER, REMOVE],
		what: 'a handler calls on during the dispatch: a new listener of the same node is not called for the event, one of an outer node is',
		els: [['a'], ['b']],
		fns: { h: { body: [['on', 'b', 'click', 'f'], ['on', 'a', 'click', 'g'], ['off', 0]] }, f: log, g: log },
		steps: [['run', ['on', 'b', 'click', 'h']], click('b'), click('b')]
	},
	{
		name: 'listener-throws',
		spec: [LISTENER, ORDER],
		what: 'a delegated handler throws when it is run for the first listener added with on to an ancestor: the handler of that listener is not called, that of the next one is; a throw in a listener prevents no other one',
		els: [['a'], ['b', 'd']],
		fns: { d: { throws: true }, e: { throws: true }, f: log, g: log },
		steps: [
			['run', ['on', 'a', 'click', 'f'], ['on', 'a', 'click', 'g'], ['on', 'body', 'click', 'f']],
			click('b'),
			['run', ['on', 'a', 'other', 'e'], ['on', 'a', 'other', 'f'], ['on', 'body', 'other', 'g']],
			['run', ['dispatch', 'b', 'other']]
		]
	},
	{
		name: 'listener-disturbed',
		spec: [LISTENER, REMOVE],
		what: 'an earlier handler adds listeners, removes another one, aborts a signal and dispatches a further event of the type: the other listeners are still called once for the first event',
		els: [['a'], ['b']],
		targets: ['t'],
		fns: { h: { body: [['on', 'a', 'click', 'g'], ['off', 1], ['abort', 0], ['dispatch', 't', 'click'], ['dispatch', 'a', 'click', { bubbles: false }]] }, f: log, g: log, k: log },
		steps: [
			['run', ['on', 'b', 'click', 'h'], ['on', 'b', 'click', 'g'], ['on', 'b', 'click', 'f'], ['on', 'a', 'click', 'k', { signal: 0 }], ['on', 'a', 'click', 'f'], ['on', 't', 'click', 'k']],
			click('b')
		]
	},
	{
		name: 'order-delegated',
		spec: [ORDER],
		what: 'the delegated handlers of the nodes between the event target and the node of the listener are called before it, in either order of addition',
		els: [['a', 'fa'], ['b', 'fb'], ['c', 'fc'], ['d', 'fd']],
		fns: { fa: log, fb: log, fc: log, fd: log, f: log, g: log },
		steps: [
			['run', ['on', 'b', 'click', 'f'], ['on', 'a', 'click', 'g'], ['on', 'document', 'click', 'f'], ['on', 'body', 'click', 'g']],
			click('d'),
			click('c'),
			click('b'),
			['run', ['on', 'c', 'click', 'g'], ['off', 0]],
			click('d')
		]
	},
	{
		name: 'order-capture',
		spec: [ORDER, OPTIONS],
		what: 'with the option capture the listener is called in the capture phase, before every delegated handler',
		els: [['a', 'fa'], ['b', 'fb']],
		fns: { fa: log, fb: log, f: log, g: log },
		steps: [
			['run', ['on', 'b', 'click', 'f'], ['on', 'a', 'click', 'f', { capture: true }], ['on', 'window', 'click', 'g', { capture: true }], ['listen', 'a', 'click', 'g', { capture: true }]],
			click('b')
		]
	},
	{
		name: 'order-native-stop',
		spec: [ORDER, STOP],
		what: 'a native listener of the node stopped propagation before the listeners added with on: the delegated handler of the inner node is still called before them',
		els: [['a', 'fa'], ['b', 'fb'], ['c', 'fc']],
		fns: { fa: log, fb: log, fc: log, n: { stop: true }, f: log, g: log },
		steps: [
			['run', ['listen', 'b', 'click', 'n'], ['on', 'b', 'click', 'f'], ['on', 'b', 'click', 'g'], ['on', 'a', 'click', 'g']],
			click('c'),
			click('b')
		]
	},
	{
		name: 'stop-delegated',
		spec: [STOP],
		what: 'a delegated handler stops propagation: no listener added with on to its ancestors is called, those of its node and of nodes inside are',
		els: [['a', 'fa'], ['b', 'fb'], ['c', 'fc']],
		fns: { fa: log, fb: { stop: true }, fc: log, f: log, g: log },
		steps: [
			['run', ['on', 'a', 'click', 'f'], ['on', 'a', 'click', 'g'], ['on', 'b', 'click', 'f'], ['on', 'c', 'click', 'g'], ['on', 'document', 'click', 'f']],
			click('c'),
			click('a'),
			['run', ['off', 2], ['off', 3]],
			click('c')
		]
	},
	{
		name: 'stop-already',
		spec: [STOP],
		what: 'a native listener of the ancestor stopped propagation before: the listeners added with on to it are called although the delegated handler of the descendant stops propagation too; outer ones are not',
		els: [['a'], ['b', 'fb']],
		fns: { fb: { stop: true }, n: { stop: true }, f: log, g: log, o: log },
		steps: [
			['run', ['listen', 'a', 'click', 'n'], ['on', 'a', 'click', 'f'], ['on', 'a', 'click', 'g'], ['listen', 'a', 'click', 'o'], ['on', 'body', 'click', 'o']],
			click('b')
		]
	},
	{
		name: 'stop-already-order',
		spec: [STOP],
		what: 'the native listener that stops propagation was added after the first call of on: the delegated handler stops first, and no listener of the ancestor added with on is called',
		els: [['a'], ['b', 'fb']],
		fns: { fb: { stop: true }, n: { stop: true }, f: log, g: log },
		steps: [['run', ['on', 'a', 'click', 'f'], ['listen', 'a', 'click', 'n'], ['on', 'a', 'click', 'g']], click('b')]
	},
	{
		name: 'stop-immediate',
		spec: [STOP],
		what: 'stopImmediatePropagation() in a delegated handler, in a listener added with on and in a native listener',
		els: [['a'], ['b', 'fb']],
		fns: { fb: { imm: true }, i: { imm: true }, f: log, g: log },
		steps: [
			['run', ['on', 'a', 'click', 'f'], ['listen', 'a', 'click', 'g']],
			click('b'),
			['run', ['on', 'a', 'other', 'f'], ['on', 'a', 'other', 'i'], ['on', 'a', 'other', 'g'], ['on', 'body', 'other', 'g']],
			['run', ['dispatch', 'b', 'other']],
			['run', ['listen', 'b', 'click', 'i'], ['on', 'b', 'click', 'g']],
			click('b')
		]
	},
	{
		name: 'options-once',
		spec: [OPTIONS],
		what: 'with once the handler is called for the first event only, also when it dispatches the same event itself',
		els: [['a'], ['b']],
		fns: { f: log, n: { body: [['dispatch', 'b', 'click']] } },
		steps: [
			['run', ['on', 'a', 'click', 'n', { once: true }], ['on', 'a', 'click', 'f', { once: true }], ['on', 'a', 'click', 'f']],
			click('b'),
			click('b')
		]
	},
	{
		name: 'options-passive',
		spec: [OPTIONS],
		what: 'preventDefault() has no effect in a handler added with passive: true, and has one without the option or with false',
		els: [['a']],
		fns: { p: { prevent: true } },
		steps: [
			['run', ['on', 'a', 'x', 'p', { passive: true }], ['on', 'a', 'y', 'p', { passive: false }], ['on', 'a', 'z', 'p'], ['on', 'a', 'x', 'p', { passive: true, capture: true }]],
			['run', ['dispatch', 'a', 'x']],
			['run', ['dispatch', 'a', 'y']],
			['run', ['dispatch', 'a', 'z']],
			['run', ['dispatch', 'a', 'z', { cancelable: false }]]
		]
	},
	{
		name: 'options-signal',
		spec: [OPTIONS],
		what: 'aborting the signal removes the listeners that were added with it, also while the event is dispatched; with an aborted signal on adds nothing and its result does nothing',
		els: [['a']],
		targets: ['t'],
		fns: { f: log, g: log, x: { body: [['abort', 1]] } },
		steps: [
			['run', ['on', 'a', 'click', 'f', { signal: 0 }], ['on', 't', 'click', 'f', { signal: 0, capture: true }], ['on', 'a', 'click', 'x'], ['on', 'a', 'click', 'g', { signal: 1 }]],
			click('t'),
			['run', ['abort', 0]],
			click('t'),
			click('a'),
			['run', ['on', 'a', 'click', 'f', { signal: 0 }], ['on', 'a', 'click', 'g', { signal: 2 }], ['off', 4]],
			click('a')
		]
	},
	{
		name: 'untracked-effect',
		spec: [UNTRACKED],
		what: 'an effect dispatches an event: the signal that the handler reads is no dependency, the signals that the effect reads before and after are; the handler has no active reaction and no active effect',
		els: [['a']],
		targets: ['t'],
		fns: { f: { body: [['get', 0]] } },
		steps: [
			['run', ['on', 't', 'x', 'f'], ['on', 'a', 'x', 'f', { capture: true }]],
			['effect', ['get', 1], ['dispatch', 't', 'x'], ['dispatch', 'a', 'x'], ['get', 2]],
			['set', 0],
			['set', 1],
			['set', 2],
			['run', ['dispatch', 't', 'x']]
		]
	},
	{
		name: 'untracked-native',
		spec: [UNTRACKED],
		what: 'for comparison, a listener added with addEventListener is called with the effect that dispatches the event, and what it reads is a dependency',
		targets: ['t'],
		fns: { f: { body: [['get', 0]] }, g: { body: [['get', 1]] } },
		steps: [
			['run', ['listen', 't', 'x', 'f'], ['on', 't', 'x', 'g']],
			['effect', ['dispatch', 't', 'x']],
			['set', 1],
			['set', 0]
		]
	},
	{
		name: 'untracked-delegated',
		spec: [UNTRACKED],
		what: 'an effect dispatches an event for which a delegated handler and listeners added with on are called: none of their reads is a dependency',
		els: [['a', 'd'], ['b', 'd']],
		fns: { d: { body: [['get', 0]] }, f: { body: [['get', 1]] } },
		steps: [
			['run', ['on', 'a', 'click', 'f'], ['on', 'document', 'click', 'f']],
			['effect', ['dispatch', 'b', 'click'], ['get', 2]],
			['set', 0],
			['set', 1],
			['set', 2]
		]
	},
	{
		name: 'untracked-throws',
		spec: [UNTRACKED],
		what: 'a handler throws while an effect runs: the effect goes on, and the signal that it reads afterwards is a dependency',
		targets: ['t'],
		fns: { e: { body: [['get', 0]], throws: true }, f: { body: [['get', 0]] } },
		steps: [
			['run', ['on', 't', 'x', 'e'], ['on', 't', 'x', 'f']],
			['effect', ['dispatch', 't', 'x'], ['get', 1]],
			['set', 0],
			['set', 1]
		]
	},
	{
		name: 'untracked-nested',
		spec: [UNTRACKED],
		what: 'a handler dispatches another event while an effect runs: native listeners that are called inside the handler have no reaction either',
		targets: ['t', 'u'],
		fns: { h: { body: [['dispatch', 'u', 'y'], ['get', 0]] }, n: { body: [['get', 1]] }, f: { body: [['get', 1]] } },
		steps: [
			['run', ['on', 't', 'x', 'h'], ['listen', 'u', 'y', 'n'], ['on', 'u', 'y', 'f']],
			['effect', ['dispatch', 't', 'x'], ['get', 2]],
			['set', 0],
			['set', 1],
			['set', 2]
		]
	}
);

// Random programs, with every kind of step, function and option.
let seed = 20130;
/** @param {number} n */
const rnd = (n) => {
	seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff;
	return Math.floor((seed / 0x80000000) * n);
};
/** @template T @param {T[]} xs @returns {T} */
const pick = (xs) => xs[rnd(xs.length)];
const TARGETS = ['a', 'b', 'c', 'a', 'b', 'c', 'document', 'window', 'body'];
const FNS = ['f', 'g', 'h', 'i', 'j', 'k'];
/** @returns {Opts} */
const opts = () => ({
	...(rnd(4) === 0 ? { capture: true } : {}),
	...(rnd(6) === 0 ? { once: true } : {}),
	...(rnd(5) === 0 ? { passive: rnd(2) === 0 } : {}),
	...(rnd(6) === 0 ? { signal: rnd(2) } : {})
});
/** Adds a listener for `click`, or for `inner`, whose functions dispatch nothing. @returns {Act} */
const add = () => {
	const inner = rnd(4) === 0;
	return [rnd(3) === 0 ? 'listen' : 'on', pick(TARGETS), inner ? 'inner' : 'click', pick(inner ? FNS.slice(0, 4) : FNS), opts()];
};
for (let n = 1; n <= 8; n++) {
	/** @returns {Fn} */
	const fn = () => ({
		body: [
			...(rnd(2) === 0 ? [/** @type {Act} */ (['get', rnd(3)])] : []),
			...(rnd(4) === 0 ? [/** @type {Act} */ (['off', rnd(5)])] : []),
			...(rnd(8) === 0 ? [add()] : []),
			...(rnd(10) === 0 ? [/** @type {Act} */ (['abort', rnd(2)])] : [])
		],
		...(rnd(5) === 0 ? { stop: true } : {}),
		...(rnd(12) === 0 ? { imm: true } : {}),
		...(rnd(4) === 0 ? { prevent: true } : {})
	});
	/** @type {Record<string, Fn>} */
	const fns = {};
	for (const f of FNS.slice(0, 4)) fns[f] = fn();
	for (const f of FNS.slice(4)) {
		const x = fn();
		fns[f] = { ...x, body: [...(x.body ?? []), ['dispatch', pick(TARGETS), 'inner', { bubbles: rnd(3) > 0 }], ['get', rnd(3)]] };
	}
	for (const f of ['da', 'db', 'dc']) fns[f] = { ...fn(), ...(rnd(8) === 0 ? { stop: true } : {}) };
	const dispatch = () => /** @type {Act} */ (['dispatch', pick(['c', 'c', 'b', 'a', 'document']), 'click']);
	cases.push({
		name: `random-${n}`,
		spec: [LISTENER, REMOVE, ORDER, STOP, OPTIONS, UNTRACKED],
		what: `random program ${n}: listeners with options, remove functions, signals, nested events and effects`,
		els: [['a', 'da'], ['b', 'db'], ['c', 'dc']],
		fns,
		steps: [
			['run', add(), add(), add(), add(), add(), add()],
			['run', dispatch()],
			['effect', ['get', rnd(3)], dispatch(), ['get', rnd(3)]],
			['set', rnd(3)],
			['run', ['off', rnd(4)], add(), add(), add()],
			['run', dispatch()],
			['set', rnd(3)],
			['run', ['abort', 1], ['off', rnd(4)]],
			['run', dispatch(), dispatch()]
		],
		random: true
	});
}

// ---- the input of the model --------------------------------------------------------------------
/** @param {Case} c */
function toModel(c) {
	const id = new Map([['document', 0], ['window', 1], ['html', 2], ['body', 3], ['target', 4]]);
	const fnNames = Object.keys(c.fns);
	const of = (/** @type {string} */ n) => {
		const v = id.get(n);
		if (v === undefined) throw new Error(`${c.name}: no target ${n}`);
		return v;
	};
	const fn = (/** @type {string} */ n) => {
		const v = fnNames.indexOf(n);
		if (v < 0) throw new Error(`${c.name}: no function ${n}`);
		return v;
	};
	const act = (/** @type {Act} */ a) =>
		a[0] === 'on' || a[0] === 'listen' ? [a[0], of(a[1]), a[2], fn(a[3]), a[4] ?? {}] : a[0] === 'dispatch' ? ['dispatch', of(a[1]), a[2], a[3] ?? {}] : a;
	/** @type {any[]} */
	const ops = [['create'], ['insert', 2, 0], ['create'], ['insert', 3, 2], ['create'], ['insert', 4, 3], ['mount', 4]];
	let parent = 4;
	let size = 5;
	for (const [n, f] of c.els ?? []) {
		id.set(n, size);
		ops.push(['create'], ['insert', size, parent]);
		if (f) ops.push(['delegate', size, 'click', fn(f)]);
		parent = size++;
	}
	for (const n of c.targets ?? []) {
		id.set(n, size++);
		ops.push(['target']);
	}
	const fns = Object.values(c.fns).map((f) => ({ ...f, body: (f.body ?? []).map(act) }));
	const steps = c.steps.map((s) => (s[0] === 'set' ? s : [s[0], /** @type {Act[]} */ (s.slice(1)).map(act)]));
	return { input: { top: [2, 3], fns, steps: [...ops, ...steps] }, skip: ops.length, names: new Map([...id].map(([n, i]) => [i, n])), fnNames };
}

// ---- the Svelte program ------------------------------------------------------------------------
/** @param {any} x */
const q = (x) => JSON.stringify(x);
/** @param {string} s */
const str = (s) => (s.includes("'") ? q(s) : `'${s}'`);
const GLOBALS = { document: 'document', window: 'window', body: 'document.body' };

/** @param {Case} c */
function program(c) {
	const others = c.targets ?? [];
	const ref = (/** @type {string} */ x) => GLOBALS[/** @type {keyof typeof GLOBALS} */ (x)] ?? (others.includes(x) ? x : `node('${x}')`);
	const options = (/** @type {Opts | undefined} */ o) => {
		const ms = Object.entries(o ?? {}).map(([k, v]) => (k === 'signal' ? `signal: controllers[${v}].signal` : `${k}: ${v}`));
		return ms.length ? `, { ${ms.join(', ')} }` : '';
	};
	const act = (/** @type {Act} */ a) => {
		switch (a[0]) {
			case 'get':
				return `s${a[1]};`;
			case 'on':
				return `removers.push(on(${ref(a[1])}, '${a[2]}', ${a[3]}${options(a[4])}));`;
			case 'listen':
				return `listen(${ref(a[1])}, '${a[2]}', ${a[3]}${options(a[4])});`;
			case 'off':
				return `removers[${a[1]}]${c.random ? '?.' : ''}();`;
			case 'abort':
				return `controllers[${a[1]}].abort();`;
			default: {
				const init = Object.entries(a[3] ?? {}).map(([k, v]) => `, { ${k}: ${v} }`);
				return `dispatch(${ref(a[1])}, '${a[2]}'${init.join('')});`;
			}
		}
	};
	const functions = Object.entries(c.fns).map(([n, f]) => {
		const lines = [
			`called('${n}', this, args);`,
			...(f.body ?? []).map(act),
			...(f.prevent ? ['args[0].preventDefault();'] : []),
			...(f.stop ? ['args[0].stopPropagation();'] : []),
			...(f.imm ? ['args[0].stopImmediatePropagation();'] : []),
			...(f.throws ? [`throw Object.assign(new Error('${n}'), { code: 'event_test_error' });`] : [])
		];
		return `\tfunction ${n}(...args) {\n${lines.map((l) => `\t\t${l}\n`).join('')}\t}\n`;
	});
	let effects = 0;
	const steps = c.steps.map((s) => {
		const lines = s[0] === 'set' ? [`s${s[1]}++;`] : /** @type {Act[]} */ (s.slice(1)).map(act);
		if (s[0] !== 'effect') return `\t\t() => {\n${lines.map((l) => `\t\t\t${l}\n`).join('')}\t\t}`;
		return `\t\t() => effect(() => {\n${[`runs.push(${effects++});`, ...lines].map((l) => `\t\t\t${l}\n`).join('')}\t\t})`;
	});
	const code = functions.join('') + steps.join('');
	const signals = [0, 1, 2].filter((i) => code.includes(`s${i};`) || code.includes(`s${i}++`));
	const controllers = Math.max(-1, ...[...code.matchAll(/controllers\[(\d)\]/g)].map((m) => Number(m[1]))) + 1;
	const imports = ['called', 'dispatch', 'effect', 'listen', 'node', 'removers', 'runs'].filter((n) => new RegExp(`\\b${n}[(.\\[]`).test(code));
	const decls = [
		...signals.map((i) => `\tlet s${i} = $state(0);\n`),
		...others.map((t) => `\tconst ${t} = named('${t}', new window.EventTarget());\n`),
		...(controllers ? [`\tconst controllers = [${Array(controllers).fill('new window.AbortController()').join(', ')}];\n`] : [])
	];
	if (others.length) imports.push('named');
	const markup = (/** @type {[string, string?][]} */ els, /** @type {string} */ indent) => {
		if (!els.length) return '';
		const [n, f] = els[0];
		const open = `${indent}<div data-n="${n}"${f ? ` onclick={${f}}` : ''}>`;
		/** @type {string} */
		const inside = markup(els.slice(1), indent + '\t');
		return inside ? `${open}\n${inside}${indent}</div>\n` : `${open}${n}</div>\n`;
	};
	const html = markup(c.els ?? [], '');
	return (
		`<script>\n\timport { on } from 'svelte/events';\n\timport { ${[...imports, 'finish', 'run'].sort().join(', ')} } from './page.svelte.js';\n\n` +
		(decls.length ? decls.join('') + '\n' : '') +
		functions.join('\n') +
		`\n\texport const page = { finish, run };\n\texport const steps = [\n${steps.join(',\n')}\n\t];\n</script>\n${html ? '\n' + html : ''}`
	);
}

const PAGE = `// Generated by tools/lean-packages/21-stdlib-motion-13.js. Do not edit: regenerate.
import { flushSync } from 'svelte';

/** The functions that \`on\` returned, and what the test undoes at its end. */
export const removers = [];
const cleanup = [];
/** The names of events and of targets that are not elements. */
const names = new Map();
let events = 0;

let calls = [];
/** The runs of the effects, by number. */
export let runs = [];
let prevented = [];

export function named(name, x) {
	names.set(x, name);
	return x;
}

export const node = (n) => document.querySelector(\`[data-n="\${n}"]\`);

const nameOf = (x) =>
	names.get(x) ?? (x === window ? 'window' : x === document ? 'document' : x === document.body ? 'body' : (x?.getAttribute?.('data-n') ?? String(x)));

/** Whether there is an active effect: \`$effect\` throws without one. */
function hasEffect() {
	try {
		$effect(() => {});
		return true;
	} catch {
		return false;
	}
}

/** Logs a call: the this value, the arguments, and the active reaction and effect. */
export function called(name, self, args) {
	const active = [...($effect.tracking() ? ['reaction'] : []), ...(hasEffect() ? ['effect'] : [])];
	calls.push(\`\${name}: this \${nameOf(self)}, arguments [\${args.map(nameOf).join(', ')}]\${active.length ? \`, active \${active.join(' and ')}\` : ''}\`);
}

/** Dispatches a new event, and logs its \`defaultPrevented\`. */
export function dispatch(target, type, init) {
	const event = named(\`event \${++events}\`, new window.Event(type, { bubbles: true, cancelable: true, ...init }));
	target.dispatchEvent(event);
	prevented.push(\`event \${nameOf(event).slice(6)}: \${event.defaultPrevented}\`);
}

export function listen(target, type, fn, options) {
	target.addEventListener(type, fn, options);
	cleanup.push(() => target.removeEventListener(type, fn, options));
}

export function effect(fn) {
	cleanup.push($effect.root(() => {
		$effect(fn);
	}));
}

/** Runs a step and flushes; returns what was logged. */
export function run(step) {
	calls = [];
	runs.length = 0;
	prevented = [];
	step();
	flushSync();
	return { calls, runs: [...runs], prevented };
}

export function finish() {
	for (const f of [...removers, ...cleanup]) f();
}
`;

/** @param {Step} s */
const describe = (s) => {
	const list = (/** @type {Act[]} */ as) => as.map((a) => a[0] + ' ' + a.slice(1).map((x) => (typeof x === 'object' ? q(x).replaceAll('"', '') : x)).join(' ')).join(', ');
	return s[0] === 'set' ? `set signal ${s[1]}` : (s[0] === 'effect' ? 'effect: ' : '') + list(/** @type {Act[]} */ (s.slice(1)));
};

/**
 * @typedef {{ calls: { fn: number, this: number, args: number[], type: string, reaction: boolean, effect: boolean }[], runs: number[], dispatches: { event: number, defaultPrevented: boolean }[] }} Result
 * @param {Case} c @param {Result[]} results @param {Map<number, string>} names @param {string[]} fnNames
 */
function testBody(c, results, names, fnNames) {
	const lines = results.flatMap((r, i) => {
		const calls = r.calls.map((o) => {
			const active = [...(o.reaction ? ['reaction'] : []), ...(o.effect ? ['effect'] : [])];
			return `${fnNames[o.fn]}: this ${names.get(o.this)}, arguments [${o.args.map((e) => `event ${e + 1}`).join(', ')}]${active.length ? `, active ${active.join(' and ')}` : ''}`;
		});
		const list = (/** @type {string[]} */ xs) => (xs.length > 1 ? `[\n${xs.map((x) => `\t\t${str(x)}`).join(',\n')}\n\t]` : `[${xs.map(str).join('')}]`);
		const prevented = r.dispatches.map((d) => `event ${d.event + 1}: ${d.defaultPrevented}`);
		return `assert.deepEqual(page.run(steps[${i}]), {\n\tcalls: ${list(calls)},\n\truns: [${r.runs.join(', ')}],\n\tprevented: ${list(prevented)}\n}, ${str(`step ${i + 1}: ${describe(c.steps[i])}`)});`.split('\n');
	});
	return `\ttest({ assert, instance }) {\n\t\tconst { page, steps } = instance;\n\t\ttry {\n${lines.map((l) => `\t\t\t${l}\n`).join('')}\t\t} finally {\n\t\t\tpage.finish();\n\t\t}\n\t}\n`;
}

// ---- output ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
let calls = 0;
for (const c of cases) {
	const { input, skip, names, fnNames } = toModel(c);
	const out = JSON.parse(execFileSync(BIN, ['events-on'], { input: q(input), encoding: 'utf8' }));
	/** @type {Result[]} */
	const results = out.steps.slice(skip);
	calls += results.flatMap((r) => r.calls).length;
	files.set(`${c.name}/main.svelte`, program(c));
	files.set(`${c.name}/page.svelte.js`, PAGE);
	files.set(
		`${c.name}/test.js`,
		'// Generated by tools/lean-packages/21-stdlib-motion-13.js from the Lean model of on\n' +
			'// (formal/lean/SvelteRender/Pkg21StdlibMotion13*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			`export default defineTest({\n\tspec: ${q(c.spec)},\n` +
			`\tdescription: ${q(`${c.what} (generated from the Lean model; client only: uses DOM events)`)},\n` +
			`\tkind: 'runtime',\n\tmodes: ['client'],\n${Object.values(c.fns).some((f) => f.throws) ? "\truntimeError: 'event_test_error',\n" : ''}\tcompileOptions: { runes: true },\n\n` +
			`${testBody(c, results, names, fnNames)}});\n`
	);
}
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(q({ tests: cases.length, calls }));
}
