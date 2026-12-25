#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-04) for the classes of
 * svelte/reactivity in a context (inside effects, deriveds, block effects, async reactions, untrack) from
 * the Lean model of SvelteStdlib/Pkg20StdlibReactivity04*.lean: the command `svelte-model reactive-context`,
 * which runs `Sys.step`, the function that the theorems are about.
 *
 * Every test is a program over numbered instances. A statement is code outside every reaction, or the
 * creation of an effect; a flush follows. After each statement the test compares, in order, the runs that
 * began, the results or error codes of all calls, and the calls of the callback of getOrInsertComputed.
 *
 * - untracked-*: every reading method outside a reaction, in untrack and in an effect
 *   (lib.reactivity.builtins.untracked);
 * - owned-*: instances that a derived or an effect creates, reads and writes in one run
 *   (lib.reactivity.owned.derived, lib.reactivity.owned.effect); the programs of `DEFECTS` read the instance
 *   first in a nested run, where the algorithm of sec-createinstancesource as printed gives another result;
 * - unsafe-*: every writing method on an instance of another run, by context (lib.reactivity.unsafe-mutation);
 * - computed-*: getOrInsertComputed (lib.reactivity.map.getorinsertcomputed);
 * - params-*: effects that only write search params (lib.reactivity.params.write-no-read).
 *
 * A call `m via n` is the method m of the model, performed by the method n of the instance, which reads the same
 * sources and gives the same content (forEach, the other iterators, toString of a URL).
 * `{ run: 'derived', elsewhere: true }` reads a derived that was created outside every reaction, and not by the
 * run that reads it. The model does not record it as a dependency of that run; no program changes such a derived
 * after the run.
 *
 * The host's Date and URL are the oracle of the model: the generator computes the tables of the methods
 * that a program calls. It fails if a table lacks an entry, if a flush does not end, or if a program depends on
 * the choice that sec-sveltemap-set leaves to the implementation.
 *
 *   node tools/lean-packages/20-stdlib-reactivity-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { isDeepStrictEqual } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-20-stdlib-reactivity-04';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const REQ = (/** @type {string} */ s) => `lib.reactivity.${s}`;

/**
 * An instruction and a statement: see SvelteStdlib/Pkg20StdlibReactivity04Command.lean.
 * @typedef {any} Ins
 * @typedef {{ act: Ins[] } | { effect: Ins[][], kind: string, runes: boolean }} Stmt
 * @typedef {{ name: string, spec: string[], description: string, async?: boolean, program: Stmt[] }} Case
 */

const nan = { nan: true };
const undef = { undef: true };
const act = (/** @type {Ins[]} */ ...ins) => /** @type {Stmt} */ ({ act: ins });
/** An effect with the code of its first run, its second run, ... (the last one repeats). */
const effect = (/** @type {Ins[][]} */ ...bodies) => /** @type {Stmt} */ ({ effect: bodies, kind: 'user', runes: true });
const reaction = (/** @type {string} */ kind, /** @type {boolean} */ runes, /** @type {Ins[][]} */ ...bodies) =>
	/** @type {Stmt} */ ({ effect: bodies, kind, runes });
const run = (/** @type {string} */ kind, /** @type {Ins[]} */ ...body) => ({ run: kind, body });
const untrack = (/** @type {Ins[]} */ ...ins) => ({ untrack: ins });
const make = (/** @type {any} */ init, /** @type {string} */ as) => ({ new: init, as });
const call = (/** @type {number | string} */ on, /** @type {string} */ m, /** @type {any[]} */ ...args) => ({ call: [on, m, ...args] });
const calls = (/** @type {number | string} */ on, /** @type {any[][]} */ list) => list.map((c) => call(on, c[0], ...c.slice(1)));

const HREF = 'https://a.test/p?a=1#h';
const COMPONENTS = ['protocol', 'username', 'password', 'hostname', 'port', 'pathname', 'hash', 'search'];

const PARAM_READS = [['p.get', 'a'], ['p.getAll', 'a'], ['p.has', 'a'], ['p.has', 'a', '9'], ['p.keys'], ['p.values'], ['p.entries'], ['p.toString'], ['p.size']];
const PARAM_WRITES = [['p.append', 'b', '2'], ['p.set', 'a', '3'], ['p.delete', 'b'], ['p.sort']];

/**
 * The five classes: how to create an instance, the reading methods, the writing methods (each changes
 * the instance when they are called in order), and writes that change nothing.
 * @type {Record<string, { init: any, reads: any[][], writes: any[][], same: any[][] }>}
 */
const CLASSES = {
	map: {
		init: { map: [['a', 1], ['b', 2]] },
		reads: [['get', 'a'], ['get', 'x'], ['has', 'b'], ['has', 'x'], ['keys'], ['values'], ['size']],
		writes: [['set', 'c', 3], ['set', 'a', 5], ['getOrInsert', 'd', 4], ['delete', 'b'], ['clear']],
		same: [['set', 'a', 1], ['delete', 'x']]
	},
	set: {
		init: { set: [1, 2] },
		reads: [['has', 1], ['has', 9], ['values'], ['size'], ['isSubsetOf', { native: [1, 2, 3] }], ['isSupersetOf', { native: [1] }], ['isDisjointFrom', { native: [2] }], ['union', { native: [3] }], ['intersection', { native: [2] }], ['difference', { native: [2] }], ['symmetricDifference', { native: [2, 3] }]],
		writes: [['add', 3], ['delete', 1], ['clear']],
		same: [['add', 1], ['delete', 9]]
	},
	date: {
		init: { date: Date.UTC(2020, 1, 3, 4, 5, 6) },
		reads: [['date getTime'], ['date getUTCHours'], ['date toISOString'], ['date valueOf'], ['date getTime', 0]],
		writes: [['date setUTCHours', 7], ['date setTime', 1000], ['date setUTCFullYear', 2001, 2, 3]],
		same: [['date setUTCHours', 4]]
	},
	url: {
		init: { url: HREF },
		reads: [...COMPONENTS.map((c) => [`get ${c}`]), ['get host'], ['get origin'], ['get href'], ['get searchParams']],
		writes: [['set hash', '#i'], ['set host', 'b.test:81'], ['set port', '82'], ['set hostname', 'c.test'], ['set pathname', '/q'], ['set username', 'u'], ['set password', 'w'], ['set protocol', 'http:'], ['set search', '?c=3'], ['set href', 'https://d.test/?d=4']],
		same: [['set pathname', '/p']]
	},
	params: { init: { params: [['a', '1']] }, reads: PARAM_READS, writes: PARAM_WRITES, same: [['p.set', 'a', '1'], ['p.delete', 'x']] }
};

/** @type {Case[]} */
const cases = [];

// ---- untracked reads ----------------------------------------------------------------------------
for (const [cls, { init, reads, writes }] of Object.entries(CLASSES)) {
	const all = calls(0, reads);
	// the search params of a URL are read too
	const more = cls === 'url' ? calls(1, PARAM_READS) : [];
	cases.push(
		{
			name: `untracked-${cls}`,
			spec: [REQ('builtins.untracked')],
			description: `Every reading method (${cls}) gives the same results in untrack inside an effect, in an effect and outside; the effect that reads in untrack never runs again`,
			program: [act({ new: init }), effect([untrack(...all, ...more)]), act(...all, ...more), ...writes.map((w) => act(...calls(0, [w])))]
		},
		{
			name: `tracked-${cls}`,
			spec: [REQ('builtins.untracked')],
			description: `The same reading methods (${cls}) in an effect that does track them give the same results, and the effect runs again after each write`,
			program: [act({ new: init }), effect([...all, ...more]), ...writes.slice(0, 5).map((w) => act(...calls(0, [w])))]
		}
	);
}
cases.push({
	name: 'untracked-derived',
	spec: [REQ('builtins.untracked')],
	description: 'Reads outside untrack are recorded and reads in untrack are not, also in nested untrack calls and after them',
	program: [
		act({ new: { map: [['a', 1]] } }, { new: { set: [1] } }, { new: { params: [['a', '1']] } }),
		effect([untrack(call(0, 'get', 'a'), untrack(call(1, 'size')), call(2, 'p.get', 'a')), call(1, 'has', 1)]),
		act(call(0, 'set', 'a', 2)),
		act(call(1, 'add', 2)),
		act(call(2, 'p.set', 'a', '2')),
		act(call(1, 'delete', 1))
	]
});

/** Other methods that perform a reading method of the model. */
const ALIASES = /** @type {Record<string, string[]>} */ ({
	map: ['forEach', 'entries', '@@iterator', 'values'].map((n) => `values via ${n}`),
	set: ['forEach', 'entries', '@@iterator', 'keys'].map((n) => `values via ${n}`),
	url: ['toString', 'toJSON'].map((n) => `get href via ${n}`),
	params: ['forEach', '@@iterator'].map((n) => `p.entries via ${n}`)
});
for (const [cls, names] of Object.entries(ALIASES)) {
	const all = names.map((n) => call(0, n));
	cases.push({
		name: `untracked-iterators-${cls}`,
		spec: [REQ('builtins.untracked')],
		description: `The other methods that read the whole content (${cls}): the effect that calls them in untrack never runs again, and each effect that calls one of them runs again after each write; the results are the same`,
		program: [act({ new: CLASSES[cls].init }), effect([untrack(...all)]), ...all.map((c) => effect([c])), act(...all), ...CLASSES[cls].writes.slice(0, 2).map((w) => act(...calls(0, [w])))]
	});
}
cases.push({
	name: 'untracked-set-argument',
	spec: [REQ('builtins.untracked')],
	description: 'In untrack, a set method reads neither its set nor an argument that is itself an instance; outside untrack it depends on both',
	program: [
		act({ new: { set: [1, 2] } }, { new: { set: [1, 2, 3] } }, { new: { map: [[7, 1]] } }),
		effect([untrack(call(0, 'isSubsetOf', { ref: 1 }), call(0, 'isSupersetOf', { ref: 1 }), call(0, 'isDisjointFrom', { ref: 2 }), call(0, 'union', { ref: 1 }), call(0, 'intersection', { ref: 2 }))]),
		effect([call(0, 'isSubsetOf', { ref: 1 })]),
		effect([call(0, 'isDisjointFrom', { ref: 2 })]),
		act(call(1, 'delete', 2)),
		act(call(2, 'set', 1, 1)),
		act(call(0, 'delete', 1))
	]
});

// ---- instances of the current run ---------------------------------------------------------------
for (const [cls, { init, reads, writes, same }] of Object.entries(CLASSES)) {
	const url = cls === 'url' ? [{ call: ['o', 'get searchParams'], as: 'q' }] : [];
	const params = cls === 'url' ? [...calls('q', PARAM_WRITES), ...calls('q', PARAM_READS)] : [];
	const body = [make(init, 'o'), ...url, ...calls('o', same), ...calls('o', reads), ...calls('o', writes), ...params, ...calls('o', reads)];
	cases.push(
		{
			name: `owned-derived-${cls}`,
			spec: [REQ('owned.derived')],
			description: `A derived that creates an instance (${cls}) can call every writing method on it while it is evaluated${cls === 'url' ? ', and those of its searchParams' : ''}`,
			program: [effect([run('derived', ...body)])]
		},
		{
			name: `owned-effect-${cls}`,
			spec: [REQ('owned.effect')],
			description: `An effect that creates an instance (${cls}), reads it and then writes it${cls === 'url' ? ' or its searchParams' : ''} runs once; a later write outside does not run it either`,
			program: [effect(body), act(...calls(0, writes))]
		}
	);
}
for (const [cls, read, write] of /** @type {[string, any[], any[]][]} */ ([
	['map', ['get', 'a'], ['set', 'a', 5]],
	['set', ['has', 1], ['delete', 1]],
	['date', ['date getTime'], ['date setTime', 1000]]
])) {
	cases.push({
		name: `owned-effect-nested-read-${cls}`,
		spec: [REQ('owned.effect')],
		description: `An effect that creates an instance (${cls}), reads it after a derived has read it first, and then writes it runs once`,
		program: [effect([make(CLASSES[cls].init, 'o'), run('derived', call(0, read[0], ...read.slice(1))), ...calls('o', [read, write, read])], [])]
	});
}
for (const [cls, read, write] of /** @type {[string, any[], any[]][]} */ ([
	['map', ['get', 'a'], ['set', 'a', 5]],
	['set', ['has', 1], ['delete', 1]],
	['date', ['date getTime'], ['date setTime', 1000]],
	['url', ['get host'], ['set host', 'b.test:81']],
	['params', ['p.get', 'a'], ['p.set', 'a', '3']]
])) {
	const on = cls === 'url' ? [make(CLASSES.url.init, 'o'), { ...run('derived', call(0, 'get host'), call(1, 'p.get', 'a')), elsewhere: true }, call(0, 'set host', 'b.test:81'), call(1, 'p.set', 'a', '3')] : [make(CLASSES[cls].init, 'o'), { ...run('derived', call(0, read[0], ...read.slice(1))), elsewhere: true }, call('o', write[0], ...write.slice(1))];
	cases.push({
		name: `owned-effect-derived-elsewhere-${cls}`,
		spec: [REQ('owned.effect')],
		description: `An effect that creates an instance (${cls}), reads it through a derived that was created outside the effect, and then writes it runs once`,
		program: [effect(on, [])]
	});
}
/** One instance of each class: 0 map, 1 set, 2 date, 3 URL, 4 its searchParams, 5 search params. */
const createAll = Object.values(CLASSES).map(({ init }) => ({ new: init }));
const inOrder = Object.entries(CLASSES).map(([cls, c]) => /** @type {const} */ ([cls === 'params' ? 5 : ['map', 'set', 'date', 'url'].indexOf(cls), c]));
cases.push({
	name: 'owned-created-in-untrack',
	spec: [REQ('owned.derived'), REQ('owned.effect')],
	description: 'Instances that a run creates in untrack are instances of that run too: a derived can write them, and an effect that reads and writes them runs once',
	program: [
		effect([run('derived', untrack(...createAll), ...inOrder.flatMap(([i, c]) => calls(i, c.writes)), ...calls(4, PARAM_WRITES))]),
		effect([untrack(...createAll), ...inOrder.flatMap(([i, c]) => [...calls(i + 6, c.reads.filter((r) => r[0] !== 'get searchParams' && !/^(union|intersection|difference|symmetricDifference)$/.test(r[0]))), ...calls(i + 6, c.writes)]), call(10, 'p.size'), ...calls(10, PARAM_WRITES)], [])
	]
});
cases.push(
	{
		name: 'owned-derived-async-mode',
		spec: [REQ('owned.derived')],
		description: 'With experimental.async too, a derived can write the instances that it creates',
		async: true,
		program: [effect([run('derived', ...Object.entries(CLASSES).flatMap(([cls, { init, writes }]) => [make(init, cls), ...calls(cls, writes.slice(0, 3))]))])]
	},
	{
		name: 'owned-effect-async-mode',
		spec: [REQ('owned.effect'), 'sec-createsource', 'sec-createinstancesource'],
		description: 'With experimental.async, the run of an effect does not own the sources that it creates (step 3 of CreateSource): an effect that creates an instance, reads it and then writes it is scheduled again',
		async: true,
		program: Object.values(CLASSES).map(({ init, reads, writes }) => effect([make(init, 'o'), ...calls('o', [reads[0], [...writes].reverse()[0]])], []))
	},
	{
		name: 'owned-effect-nested-write',
		spec: [REQ('owned.effect')],
		description: 'An effect that creates and reads a map and a set does not run again when a child $effect.pre writes them during its run',
		program: [
			effect([make({ map: [['a', 1]] }, 'm'), make({ set: [1] }, 's'), call('m', 'get', 'a'), call('s', 'values'), run('pre', call(0, 'set', 'a', 2), call(1, 'add', 2)), call('m', 'get', 'a'), call('s', 'size')])
		]
	},
	{
		name: 'owned-effect-previous-run',
		spec: [REQ('owned.effect'), REQ('owned.derived')],
		description: 'The instances of an earlier run of the same effect are not those of the current run: the second run depends on the map that the first one created, and its own write runs it again',
		program: [
			act({ new: { set: [1] } }),
			effect([call(0, 'size'), make({ map: [['a', 1]] }, 'm'), call('m', 'get', 'a'), call('m', 'set', 'a', 2)], [call(0, 'size'), call(1, 'get', 'a'), call(1, 'set', 'a', 3)], [call(1, 'get', 'a')]),
			act(call(1, 'set', 'a', 0)),
			act(call(0, 'add', 2)),
			act(call(1, 'set', 'a', 4))
		]
	},
	{
		name: 'owned-effect-outer-write',
		spec: [REQ('owned.effect')],
		description: 'The same reads and writes on instances that the effect did not create do run it again',
		program: [
			...Object.values(CLASSES).map(({ init }) => act({ new: init })),
			// the instance 3 is the URL, 4 its searchParams
			...Object.entries(CLASSES).map(([cls, { reads, writes }], i) => {
				const read = cls === 'url' ? ['get host'] : reads[0];
				return effect(calls(i > 3 ? 5 : i, [read, writes[1]]), calls(i > 3 ? 5 : i, [read]));
			})
		]
	}
);

// ---- unsafe mutations ---------------------------------------------------------------------------
for (const [cls, { init, reads, writes, same }] of Object.entries(CLASSES)) {
	const params = cls === 'url' ? [...calls(1, PARAM_WRITES), ...calls(1, PARAM_READS)] : [];
	cases.push({
		name: `unsafe-derived-${cls}`,
		spec: [REQ('unsafe-mutation')],
		description: `Every writing method (${cls}) throws state_unsafe_mutation in a derived when the instance was created outside, also when it would change nothing, and leaves the instance unchanged`,
		program: [act({ new: init }), effect([run('derived', ...calls(0, same), ...calls(0, writes), ...params, ...calls(0, reads))]), act(...calls(0, reads))]
	});
}
/** One instance of each class: 0 map, 1 set, 2 date, 3 URL, 4 its searchParams, 5 search params. */
const everything = act(...Object.values(CLASSES).map(({ init }) => ({ new: init })));
const TARGETS = /** @type {[number, any[][]][]} */ ([[0, CLASSES.map.writes], [1, CLASSES.set.writes], [2, CLASSES.date.writes], [3, CLASSES.url.writes.slice(8)], [4, PARAM_WRITES], [5, PARAM_WRITES]]);
const writeAll = TARGETS.flatMap(([i, ws]) => calls(i, ws));
const writeSome = TARGETS.flatMap(([i, ws]) => calls(i, ws.slice(0, 2)));
const readAll = [call(0, 'values'), call(1, 'values'), call(2, 'date getTime'), call(3, 'get href'), call(4, 'p.entries'), call(5, 'p.entries')];
cases.push(
	{
		name: 'unsafe-block',
		spec: [REQ('unsafe-mutation')],
		description: 'The writing methods throw while a block effect evaluates its expression in a runes-mode component',
		program: [everything, reaction('block', true, writeAll), act(...readAll)]
	},
	{
		name: 'unsafe-block-legacy',
		spec: [REQ('unsafe-mutation')],
		description: 'The same calls do not throw while a block effect of a component that is not in runes mode evaluates its expression',
		program: [everything, reaction('block', false, writeAll), act(...readAll)]
	},
	{
		name: 'unsafe-async',
		spec: [REQ('unsafe-mutation')],
		description: 'The writing methods throw in an async expression before its first await',
		async: true,
		program: [everything, reaction('async', true, writeAll), act(...readAll)]
	},
	{
		name: 'unsafe-untrack',
		spec: [REQ('unsafe-mutation')],
		description: 'In untrack inside a derived the writing methods do not throw, and after it they throw again',
		program: [everything, effect([run('derived', untrack(...writeSome), ...writeSome)]), act(...readAll)]
	},
	{
		name: 'unsafe-effect',
		spec: [REQ('unsafe-mutation')],
		description: 'The writing methods do not throw in an effect',
		program: [everything, effect(writeSome), act(...readAll)]
	},
	{
		name: 'unsafe-enclosing-run',
		spec: [REQ('unsafe-mutation'), REQ('owned.derived')],
		description: 'An instance that the enclosing run created is an instance from outside for a derived evaluated in that run; the instances that the derived creates are its own, and are not those of a derived nested in it',
		program: [
			effect([
				make({ map: [['a', 1]] }, 'm'),
				make({ url: HREF }, 'u'),
				run('derived', call(0, 'set', 'a', 2), call(1, 'set hash', '#i'), call(2, 'p.append', 'b', '2'), make({ set: [1] }, 's'), call('s', 'add', 2), run('derived', call(3, 'add', 3), call(3, 'values')), call('s', 'add', 4)),
				call('m', 'set', 'a', 3),
				call('m', 'get', 'a')
			])
		]
	},
	{
		name: 'unsafe-set-method-result',
		spec: [REQ('owned.derived'), REQ('unsafe-mutation')],
		description: 'The set that union returns in a derived is an instance of that run: it can be written there, and not in a derived evaluated later',
		program: [
			act({ new: { set: [1] } }),
			effect([run('derived', { call: [0, 'union', { native: [2] }], as: 'r' }, call('r', 'add', 3), call('r', 'values'), call(0, 'add', 3)), run('derived', call(1, 'add', 4), call(1, 'values'))])
		]
	},
	{
		name: 'unsafe-get-or-insert',
		spec: [REQ('unsafe-mutation'), REQ('builtins.untracked')],
		description: 'getOrInsert of a key that is there writes nothing and does not throw in a derived',
		program: [act({ new: { map: [['a', 1]] } }), effect([run('derived', call(0, 'getOrInsert', 'a', 2), call(0, 'getOrInsert', 'b', 2), call(0, 'keys'))])]
	}
);

// ---- getOrInsertComputed ------------------------------------------------------------------------
const computed = (/** @type {number | string} */ on, /** @type {any} */ key, /** @type {any} */ value, /** @type {Ins[]} */ body = [], /** @type {boolean} */ throws = false) => ({
	computed: [on, key],
	body,
	value,
	...(throws ? { throws } : {})
});
const COMPUTED = [REQ('map.getorinsertcomputed')];
cases.push(
	{
		name: 'computed-calls',
		spec: COMPUTED,
		description: 'getOrInsertComputed calls the callback once with the key and inserts its result for an absent key, and does not call it for a key that is there, also when its value is undefined or the key is NaN',
		program: [
			act({ new: { map: [['a', 1], ['u', undef], [nan, 0]] } }),
			act(computed(0, 'a', 9), computed(0, 'u', 9), computed(0, nan, 9), computed(0, 'b', 2), computed(0, 'b', 3), computed(0, 'v', undef), computed(0, 'v', 5), call(0, 'values'))
		]
	},
	{
		name: 'computed-callback',
		spec: COMPUTED,
		description: 'A callback that inserts the key itself, deletes another one, or throws: its result replaces the value; an exception propagates and nothing is inserted',
		program: [
			act({ new: { map: [['a', 1]] } }),
			act(
				computed(0, 'b', 2, [call(0, 'set', 'b', 7), call(0, 'delete', 'a'), computed(0, 'c', 3, [call(0, 'size')])]),
				computed(0, 'd', 'x', [call(0, 'keys')], true),
				call(0, 'values')
			)
		]
	},
	{
		name: 'computed-unsafe',
		spec: [...COMPUTED, REQ('unsafe-mutation')],
		description: 'In a derived, getOrInsertComputed of an absent key throws before it calls the callback; a key that is there is read; in untrack, and on a map of the derived itself, the callback is called',
		program: [
			act({ new: { map: [['a', 1]] } }),
			effect([
				run('derived', computed(0, 'a', 9), computed(0, 'b', 2), call(0, 'keys'), untrack(computed(0, 'c', 3)), make({ map: [] }, 'm'), computed('m', 'b', 2), call('m', 'values'))
			]),
			act(call(0, 'values'))
		]
	},
	{
		name: 'computed-in-block',
		spec: [...COMPUTED, REQ('unsafe-mutation')],
		description: 'While a block effect evaluates its expression, getOrInsertComputed of an absent key throws before it calls the callback',
		program: [act({ new: { map: [['a', 1]] } }), reaction('block', true, [computed(0, 'b', 2), computed(0, 'a', 2)]), act(call(0, 'values'))]
	},
	{
		name: 'computed-in-effect',
		spec: COMPUTED,
		description: 'In an effect, the callback runs in the run of the effect: what it reads is a dependency',
		program: [
			act({ new: { map: [] } }, { new: { set: [1] } }),
			effect([computed(0, 'a', 1, [call(1, 'size')])], [call(1, 'size'), computed(0, 'a', 2)]),
			act(call(0, 'set', 'b', 1)),
			act(call(1, 'add', 2)),
			act(call(0, 'set', 'a', 3))
		]
	}
);

// ---- search params ------------------------------------------------------------------------------
for (const [name, on, create] of /** @type {[string, number, any][]} */ ([['standalone', 0, { new: { params: [['a', '1'], ['b', '1']] } }], ['of-url', 1, { new: { url: 'https://a.test/?a=1&b=1' } }]])) {
	cases.push({
		name: `params-write-only-${name}`,
		spec: [REQ('params.write-no-read')],
		description: `Effects that only write search params (${name}), one for each writing method, run once: none depends on the list, so neither their own writes nor later ones run them again; an effect that also reads does run again`,
		program: [
			act(create),
			...[['p.append', 'c', '1'], ['p.set', 'a', '2'], ['p.delete', 'b'], ['p.sort']].map((w) => effect(calls(on, [w]))),
			act(call(on, 'p.append', 'd', '1')),
			act(call(on, 'p.delete', 'a')),
			effect([call(on, 'p.has', 'd'), call(on, 'p.append', 'e', '1')], [call(on, 'p.has', 'd')]),
			act(call(on, 'p.append', 'f', '1'))
		]
	});
}

// ---- the oracle ---------------------------------------------------------------------------------
const pairs = (/** @type {URLSearchParams} */ p) => [...p];

/** @returns {any[]} the initial values and the calls of a program, in order */
function flatten(/** @type {any} */ x) {
	if (Array.isArray(x)) return x.flatMap(flatten);
	return [...flatten2(x)];
}
function* flatten2(/** @type {any} */ x) {
	if (x.new || x.call) yield x;
	for (const k of ['act', 'effect', 'body', 'untrack']) if (x[k]) yield* flatten(x[k]);
}

/** The tables of the built-in Date and URL for the calls of a program, and the program for the model. */
function input(/** @type {Case} */ c, /** @type {boolean} */ bump, /** @type {'fixed' | 'written'} */ rule = 'fixed') {
	const source = JSON.parse(JSON.stringify(c.program), (k, v) => (k === 'call' && Array.isArray(v) ? [v[0], v[1].replace(/ via .*/, ''), ...v.slice(2)] : v));
	const all = flatten(source);

	/** @type {Set<number | null>} */
	const times = new Set(all.filter((x) => x.new && 'date' in x.new).map((x) => x.new.date));
	const dateCalls = all.filter((x) => x.call?.[1].startsWith('date ')).map((x) => [x.call[1].slice(5), x.call.slice(2)]);
	/** @type {any[]} */
	const set = [];
	/** @type {any[]} */
	const get = [];
	const time = (/** @type {number} */ t) => (Number.isNaN(t) ? null : t);
	const apply = (/** @type {number | null} */ t, /** @type {string} */ m, /** @type {any[]} */ args) => {
		const d = new Date(t ?? NaN);
		// @ts-ignore
		const v = d[m](...args);
		return [time(d.getTime()), Number.isNaN(v) ? nan : v];
	};
	for (const [m, args] of dateCalls.filter(([m]) => m.startsWith('set'))) for (const t of [...times]) times.add(/** @type {any} */ (apply(t, m, args)[0]));
	for (const [m, args] of dateCalls) for (const t of times) (m.startsWith('set') ? set : get).push(m.startsWith('set') ? [m, args, t, ...apply(t, m, args)] : [m, args, t, apply(t, m, args)[1]]);

	/** @type {string[]} */
	const urls = [];
	const recs = /** @type {any[]} */ ([]);
	const record = (/** @type {string} */ href) => {
		if (!urls.includes(href)) {
			const u = new URL(href);
			urls.push(href);
			// @ts-ignore
			recs.push({ get: COMPONENTS.map((k) => u[k]), host: u.host, origin: u.origin, href, params: pairs(u.searchParams) });
		}
		return urls.indexOf(href);
	};
	const program = JSON.parse(JSON.stringify(source), (k, v) => (k === 'url' && typeof v === 'string' ? record(v) : v));
	/** @type {Map<string, any[]>} */
	const table = new Map();
	const setter = (/** @type {number} */ i, /** @type {string} */ m, /** @type {string} */ v) => {
		const u = new URL(urls[i]);
		// @ts-ignore
		u[m] = v;
		table.set(JSON.stringify([i, m, v]), [i, m, v, record(u.href)]);
	};
	if (urls.length) {
		for (const { call } of all.filter((x) => x.call)) {
			const [, m, ...args] = call;
			for (let i = 0, n = urls.length; i < n; i++) {
				if (m.startsWith('set ')) setter(i, m.slice(4), args[0]);
				else if (/^p\.(append|set|delete|sort)$/.test(m)) {
					const p = new URL(urls[i]).searchParams;
					// @ts-ignore
					p[m.slice(2)](...args);
					setter(i, 'search', p.size ? `?${p}` : '');
				}
			}
		}
	}
	return { async: !!c.async, bump, rule, program, dates: { get, set }, urls: { recs, set: [...table.values()] } };
}

function model(/** @type {any} */ data) {
	return JSON.parse(execFileSync(BIN, ['reactive-context'], { input: JSON.stringify(data), encoding: 'utf8', maxBuffer: 1 << 26 }));
}

/**
 * The programs in which the owner of sec-createinstancesource as printed (the rule `written` of the model)
 * breaks lib.reactivity.owned.effect: the expected results are those of the rule `fixed`.
 * It breaks it in owned-effect-derived-elsewhere-map and -set too (`written_through`), but there only through a derived
 * that the flush of the model does not record as a dependency.
 */
const DEFECTS = ['map', 'set', 'date'].map((cls) => `owned-effect-nested-read-${cls}`);

/** What the model says that each statement does. */
function observe(/** @type {Case} */ c) {
	const a = model(input(c, true));
	if (!Array.isArray(a)) throw new Error(`${c.name}: ${JSON.stringify(a)}`);
	const text = JSON.stringify(a);
	if (/MISSING|unknown name|bad call|bad kind/.test(text)) throw new Error(`${c.name}: ${text}`);
	if (a.some((s) => !s.ended)) throw new Error(`${c.name}: a flush does not end`);
	if (!isDeepStrictEqual(a, model(input(c, false)))) throw new Error(`${c.name}: depends on the implementation`);
	const differs = !isDeepStrictEqual(a, model(input(c, true, 'written')));
	if (differs !== DEFECTS.includes(c.name)) throw new Error(`${c.name}: the printed rule of sec-createinstancesource gives ${differs ? 'another' : 'the same'} result`);
	return a.map((s) => s.events);
}

// ---- the tests ----------------------------------------------------------------------------------

/** The components in which the reactions of a program are created, by kind and mode. */
const COMPONENT_FILES = /** @type {Record<string, [string, string]>} */ ({
	'user-true': ['Effect.svelte', `<script>\n\tlet { run } = $props();\n	$effect(() => {\n		run();\n	});\n</script>\n`],
	'block-true': ['Block.svelte', `<script>\n	// the empty effect gives the component a context (state.unsafe-mutation.mode)\n	$effect(() => {});\n	let { box } = $props();\n</script>\n\n<!-- a member access: the block effect itself evaluates the getter -->\n{#if box.value}yes{/if}\n`],
	'block-false': ['Legacy.svelte', `<svelte:options runes={false} />\n\n<script>\n	export let box;\n</script>\n\n{#if box.value}yes{/if}\n`],
	'async-true': ['Async.svelte', `<script>\n	$effect(() => {});\n	let { run } = $props();\n</script>\n\n{await run()}\n`]
});

const moduleFile = (/** @type {string[]} */ kinds) => `// Generated by tools/lean-packages/20-stdlib-reactivity-04.js. Do not edit: regenerate.
import { mount, unmount, untrack } from 'svelte';
import { SvelteDate, SvelteMap, SvelteSet, SvelteURL, SvelteURLSearchParams } from 'svelte/reactivity';
${kinds.map((k) => `import ${COMPONENT_FILES[k][0].replace('.svelte', '')} from './${COMPONENT_FILES[k][0]}';`).join('\n')}

const components = { ${kinds.map((k) => `'${k}': ${COMPONENT_FILES[k][0].replace('.svelte', '')}`).join(', ')} };

/**
 * Runs a program (see test.js). Instances have numbers in the order of their creation; a SvelteURL is followed by
 * its searchParams. Gives, for each statement, what happened during it and the flush after it: the
 * reactions that began to run, the calls of callbacks, and the results of all method calls.
 */
export function execute(program, target, flushSync) {
	const objects = [];
	const mounted = [];
	let names = {};
	let events = [];

	const add = (o) => {
		if (!objects.includes(o)) {
			objects.push(o);
			if (o instanceof URL) objects.push(o.searchParams);
		}
		return objects.indexOf(o);
	};
	const decode = (v) => {
		if (typeof v !== 'object' || v === null) return v;
		if ('ref' in v) return objects[v.ref];
		return 'native' in v ? new Set(v.native) : 'nan' in v ? NaN : undefined;
	};
	const encode = (v) => {
		if (v === undefined) return { undef: true };
		if (Number.isNaN(v)) return { nan: true };
		return typeof v === 'object' && v !== null ? { ref: untrack(() => add(v)) } : v;
	};
	const list = (l) => ({ list: [...l].map(encode) });
	const pairs = (l) => ({ pairs: [...l].map((p) => p.map(encode)) });
	const create = (init) =>
		init.map ? new SvelteMap(init.map.map((p) => p.map(decode)))
		: init.set ? new SvelteSet(init.set.map(decode))
		: init.url ? new SvelteURL(init.url)
		: init.params ? new SvelteURLSearchParams(init.params)
		: new SvelteDate(init.date);

	/** The whole content of an instance, read with the method called name. */
	const through = (o, name) => {
		if (o instanceof URL) return { val: o[name]() };
		const isSet = o instanceof Set;
		const all = [];
		if (name === 'forEach') o.forEach((v, k) => all.push(isSet ? v : [k, v]));
		else if (name === 'values' && !isSet) {
			const values = [...o.values()];
			all.push(...[...Map.prototype.keys.call(o)].map((k, i) => [k, values[i]]));
		} else for (const x of name === '@@iterator' ? o : o[name]()) all.push(isSet && name === 'entries' ? x[0] : x);
		return isSet ? list(all) : pairs(all);
	};

	/** The result of a method call: a value, or what an iterator gives. */
	const perform = (o, method, args) => {
		if (method.includes(' via ')) return through(o, method.split(' via ')[1]);
		const [kind, name] = method.split(' ');
		if (name && kind === 'get') return { val: encode(o[name]) };
		if (name && kind === 'set') {
			o[name] = args[0];
			return { val: encode(undefined) };
		}
		if (name) return { val: encode(o[name](...args.map(decode))) };
		const m = method.replace('p.', '');
		if (m === 'size') return { val: o.size };
		if (m === 'entries' || (m === 'values' && o instanceof Map)) return pairs(o.entries());
		if (m === 'keys' || m === 'values' || m === 'getAll') return list(o[m](...args));
		return { val: encode(o[m](...args.map(decode))) };
	};
	const attempt = (fn) => {
		try {
			events.push(fn());
		} catch (e) {
			events.push({ throws: e?.message?.match(/state_unsafe_mutation/)?.[0] ?? (e instanceof Error ? e.name : e) });
		}
	};
	const find = (on) => (typeof on === 'number' ? objects[on] : names[on]);

	/** The deriveds that are created here, outside every reaction, and read by an instruction later. */
	const elsewhere = new Map();
	const prepare = (x) => {
		if (typeof x !== 'object' || x === null) return;
		if (x.elsewhere) {
			const d = $derived.by(() => {
				events.push({ began: 'derived' });
				execute(x.body);
				// the value is the result of its last call
				return JSON.stringify(events.at(-1));
			});
			elsewhere.set(x, () => d);
		}
		Object.values(x).forEach(prepare);
	};

	/** Runs instructions; every call is in a try statement. */
	const execute = (instructions) => {
		for (const x of instructions) {
			if (x.new) {
				const o = create(x.new);
				untrack(() => add(o));
				if (x.as) names[x.as] = o;
			} else if (x.call) {
				attempt(() => {
					const [on, method, ...args] = x.call;
					const result = perform(find(on), method, args);
					if (x.as) names[x.as] = objects[result.val.ref];
					return result;
				});
			} else if (x.computed) {
				attempt(() => ({
					val: encode(
						find(x.computed[0]).getOrInsertComputed(decode(x.computed[1]), (key) => {
							events.push({ called: encode(key) });
							execute(x.body);
							if (x.throws) throw x.value;
							return decode(x.value);
						})
					)
				}));
			} else if (x.untrack) {
				untrack(() => execute(x.untrack));
			} else if (x.run === 'pre') {
				// runs at once, since the parent effect is running
				$effect.pre(() => {
					events.push({ began: 'pre' });
					execute(x.body);
				});
			} else if (x.elsewhere) {
				elsewhere.get(x)();
			} else {
				const d = $derived.by(() => {
					events.push({ began: 'derived' });
					execute(x.body);
				});
				d;
			}
		}
	};

	prepare(program);
	const log = [];
	for (const s of program) {
		events = [];
		if (s.act) execute(s.act);
		else {
			let runs = 0;
			const run = () => {
				events.push({ began: s.kind });
				execute(s.effect[Math.min(runs++, s.effect.length - 1)]);
			};
			const box = {
				get value() {
					// how often a legacy component evaluates an expression is not observed here
					if (s.runes || runs === 0) run();
					return true;
				}
			};
			const component = components[\`\${s.kind}-\${s.runes}\`];
			mounted.push(mount(component, { target, props: s.kind === 'block' ? { box } : { run } }));
		}
		flushSync();
		log.push(events);
	}
	mounted.forEach((c) => unmount(c));
	return log;
}
`;

function testFile(/** @type {Case} */ c, /** @type {any[][]} */ events) {
	const block = (/** @type {any} */ x, /** @type {string} */ close = '') => `	${JSON.stringify(x)}${close}`;
	return `// Generated by tools/lean-packages/20-stdlib-reactivity-04.js from the Lean model of the classes of svelte/reactivity
// in a context (formal/lean/SvelteStdlib/Pkg20StdlibReactivity04.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * The statements, one a line: code outside every reaction (act), or a reaction with the code of its first run, its
 * second run, ...; see execute in main.svelte.js. Instances are numbered in the order of their creation.
 */
const program = [
${c.program.map((s) => block(s)).join(',\n')}
];

/** For each statement, the runs that begin, the calls of callbacks and the results of all calls, in order. */
const expected = [
${events.map((e) => block(e)).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model; client only, since no reaction runs on the server)`)},
	kind: 'runtime',
	modes: ['client'],${c.async ? '\n	compileOptions: { experimental: { async: true } },' : ''}

	test({ module: m, target, assert, flushSync }) {
		const log = m.execute(program, target, flushSync);
		program.forEach((s, i) => assert.deepEqual(log[i], expected[i], \`statement \${i}: \${JSON.stringify(s)}\`));
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	if (files.has(`${c.name}/test.js`)) throw new Error(`duplicate name ${c.name}`);
	files.set(`${c.name}/test.js`, testFile(c, observe(c)));
	const kinds = [...new Set(c.program.flatMap((s) => ('effect' in s ? [`${s.kind}-${s.runes}`] : [])))];
	files.set(`${c.name}/main.svelte.js`, moduleFile(kinds));
	for (const k of kinds) files.set(`${c.name}/${COMPONENT_FILES[k][0]}`, COMPONENT_FILES[k][1]);
}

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
	console.log(`${NAME}: ${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${NAME}: ${cases.length} tests written`);
}
