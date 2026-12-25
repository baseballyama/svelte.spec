#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-05) for SvelteDate
 * (sec-sveltedate) from the Lean model of SvelteStdlib/Pkg20StdlibReactivity05*.lean: the command
 * `svelte-model date-world`, which runs `runW`, the function that the theorems are about.
 *
 * - constructor-*: argument lists, in every reaction context, and those that throw
 *   (lib.reactivity.date.constructor);
 * - between-*: writes that change a result and change it back, with and without a call in between
 *   (lib.reactivity.date.getter-read-between);
 * - coercion-*: conversions with each hint in effects and deriveds (lib.reactivity.date.coercion);
 * - setter-*: every UTC writing method and `setTime`, with their results and exceptions
 *   (lib.reactivity.date.setter-returns);
 * - shared-*: several readers of one method, first called by a derived or an effect, some of them
 *   destroyed (lib.reactivity.date.shared);
 * - random-NNN: random programs of all these operations.
 *
 * The host's Date is the oracle of the model: the generator computes, with the Date of Node.js, the
 * time value and the return value of each write and the result of each method for each time value.
 * Results that depend on the time zone are not written into a test: a result of `toString` is
 * replaced by the instant that it names, in the oracle and in the test.
 *
 * The model also computes the observations under the algorithm of the specification as it is written
 * (`Rule.written`). Where they differ from those that lib.reactivity.date.shared requires, or a
 * `derived_inert` warning is emitted, the reference fails too; only the programs of `DEFECTS` are such, and the script fails if another
 * program is or if one of them is not.
 *
 *   node tools/lean-packages/20-stdlib-reactivity-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-20-stdlib-reactivity-05');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');
const RANDOM = 30;

const REQ = (/** @type {string} */ s) => `lib.reactivity.date.${s}`;

/** The programs on which the algorithm as written breaks lib.reactivity.date.shared. */
const DEFECTS = new Set(['shared-first-effect-destroyed', 'shared-first-derived-destroyed', 'shared-created-in-derived', 'shared-first-in-nested-effect']);

/**
 * @typedef {{ m: string, a?: string } | { coerce: 'number' | 'string' | 'default' }} Read
 * @typedef {{ op: 'set', n: string, args: string[] } | { op: 'call', rd: Read }
 *   | { op: 'start', kind: 'eff' | 'der', reads: Read[] } | { op: 'destroy', i: number } | { op: 'flush' }} Op
 * @typedef {{ name: string, args: string[], isNew?: boolean, creator?: null | 'eff' | 'der' | 'run', now?: boolean, ops: Op[], spec: string[], description: string }} Case
 *
 * `creator: 'run'`: the date is created by an effect that starts the first reactions, up to the first flush,
 * as nested `$effect.pre` effects, which run at once. `now`: the date is made without arguments; the model
 * runs with the time value 0, and the test puts 0 in the place of the time value that the date got.
 */
/** @type {Case[]} */
const cases = [];

const set = (/** @type {string} */ n, /** @type {any[]} */ ...args) => /** @type {Op} */ ({ op: 'set', n, args: args.map(String) });
const call = (/** @type {Read | string} */ rd) => /** @type {Op} */ ({ op: 'call', rd: typeof rd === 'string' ? { m: rd } : rd });
const start = (/** @type {'eff' | 'der'} */ kind, /** @type {Array<Read | string>} */ ...reads) =>
	/** @type {Op} */ ({ op: 'start', kind, reads: reads.map((r) => (typeof r === 'string' ? { m: r } : r)) });
const destroy = (/** @type {number} */ i) => /** @type {Op} */ ({ op: 'destroy', i });
const flush = /** @type {Op} */ ({ op: 'flush' });

// ---- the host -----------------------------------------------------------------------------------

/** The value of an argument, written as JavaScript source; `date(t)` is an instance of the class. */
const evaluate = (/** @type {string} */ source) => new Function('date', `return (${source});`)((/** @type {any} */ t) => new Date(t));
const nameOf = (/** @type {any} */ e) => e.name;
const time = (/** @type {number} */ t) => (Number.isNaN(t) ? null : t);
/** The instant that a result of `toString` names, which does not depend on the time zone. */
const instant = (/** @type {any} */ v) => (typeof v === 'string' && /GMT[+-]/.test(v) ? new Date(v).toISOString() : v);
const encode = (/** @type {any} */ v) => (typeof v === 'number' && Number.isNaN(v) ? { nan: true } : instant(v));

/** The input of `date-world`: the program and the tables of the host that it needs. */
function input(/** @type {Case} */ c) {
	const isNew = c.isNew ?? true;
	/** @type {any} */
	let ctor;
	/** @type {Date} */
	let d = new Date(NaN);
	try {
		// @ts-ignore
		d = new Date(...c.args.map(evaluate));
		if (c.now) d = new Date(0); // see `now`
		ctor = { time: time(d.getTime()) };
	} catch (e) {
		ctor = { throws: nameOf(e) };
	}
	const times = new Set([d.getTime()]);
	const sets = new Map();
	for (const o of c.ops) {
		if (o.op !== 'set') continue;
		const t = time(d.getTime());
		/** @type {any[]} */
		let row;
		try {
			// @ts-ignore
			const r = d[o.n](...o.args.map(evaluate));
			row = [o.n, o.args, t, time(d.getTime()), encode(r)];
		} catch (e) {
			row = [o.n, o.args, t, { throws: nameOf(e) }];
		}
		sets.set(JSON.stringify(row.slice(0, 3)), row);
		times.add(d.getTime());
	}
	const reads = c.ops.flatMap((o) => (o.op === 'call' ? [o.rd] : o.op === 'start' ? o.reads : []));
	const methods = new Set(['getTime', 'toString', 'valueOf']);
	const withArgs = new Map();
	for (const r of reads)
		if ('m' in r) {
			if (r.a === undefined) methods.add(r.m);
			else withArgs.set(JSON.stringify([r.m, r.a]), [r.m, r.a]);
		}
	if (methods.has('toJSON')) methods.add('toISOString'); // called by the built-in method
	const at = (/** @type {number} */ t, /** @type {string} */ m, /** @type {any[]} */ ...a) => encode(/** @type {any} */ (new Date(t))[m](...a));
	return {
		args: c.args,
		ctor,
		new: isNew,
		creator: c.creator ?? null,
		res: [...methods].flatMap((m) => [...times].flatMap((t) => (m === 'toISOString' && Number.isNaN(t) ? [] : [[m, time(t), at(t, m)]]))),
		resA: [...withArgs.values()].flatMap(([m, a]) => [...times].map((t) => [m, a, time(t), at(t, m, evaluate(a))])),
		set: [...sets.values()],
		ops: c.ops
	};
}

// ---- constructor --------------------------------------------------------------------------------
{
	const utc = ['getTime', 'getUTCFullYear', 'getUTCMilliseconds', 'toJSON', 'toUTCString'];
	const local = ['getFullYear', 'getMonth', 'getDate', 'getHours', 'getMinutes', 'getSeconds', 'getMilliseconds', 'getDay'];
	/** @type {Array<[string, string[], string, string[]]>} */
	const lists = [
		['number', ['1705314600123'], 'a number', utc],
		['fraction', ['-1.9'], 'a number that is not an integer', utc],
		['limit', ['8.64e15'], 'the largest time value', utc],
		['out-of-range', ['8.64e15 + 1'], 'a number beyond the largest time value', utc],
		['nan', ['NaN'], 'NaN', utc],
		['undefined', ['undefined'], 'undefined', utc],
		['null', ['null'], 'null', utc],
		['boolean', ['true'], 'a Boolean', utc],
		['string', ['"2024-01-15T10:30:00.123Z"'], 'a string with a date and a time', utc],
		['string-date', ['"2024-01-15"'], 'a string with a date only', utc],
		['string-invalid', ['"nonsense"'], 'a string that is no date', utc],
		['date', ['new Date(5)'], 'a Date', utc],
		['svelte-date', ['date(5)'], 'a SvelteDate', utc],
		['object', ['{ valueOf: () => 7 }'], 'an object with a valueOf method', utc],
		['components', ['2024', '1', '29', '12', '34', '56', '789'], 'seven components', local],
		['components-two', ['2024', '1'], 'two components', ['getFullYear', 'getMonth', 'getDate']],
		['components-year', ['99', '0', '2', '12'], 'a year between 0 and 99', local],
		['components-overflow', ['2023', '14', '35', '12'], 'components out of their ranges', local],
		['components-nan', ['2024', 'NaN'], 'a component that is NaN', local]
	];
	for (const [key, args, what, methods] of lists) {
		const reads = methods === utc ? [...utc, { coerce: /** @type {const} */ ('number') }, { coerce: /** @type {const} */ ('string') }] : methods;
		cases.push({
			name: `constructor-${key}`,
			args,
			creator: key === 'number' ? 'eff' : null,
			ops: [start('eff', ...reads), start('der', ...reads), flush, ...reads.map(call)],
			spec: [REQ('constructor')],
			description: `new SvelteDate with ${what}: every read gives the result of the same read of the built-in Date`
		});
	}
	cases.push({
		name: 'constructor-no-arguments',
		args: [],
		now: true,
		ops: [start('eff', 'getTime', { coerce: 'number' }), start('der', 'valueOf'), flush, call('getTime'), call({ coerce: 'number' }), set('setTime', 5), flush, call('valueOf')],
		spec: [REQ('constructor')],
		description: 'new SvelteDate without arguments has the current time, as new Date without arguments'
	});
	/** @type {Array<[string, string[], string]>} */
	const bad = [
		['bigint', ['10n'], 'a BigInt'],
		['symbol', ["Symbol('s')"], 'a Symbol'],
		['component-symbol', ['2024', "Symbol('s')"], 'a component that is a Symbol'],
		['object', ["{ valueOf() { throw new RangeError('x'); } }"], 'an object whose valueOf method throws']
	];
	for (const [key, args, what] of bad)
		cases.push({ name: `constructor-throws-${key}`, args, ops: [], spec: [REQ('constructor')], description: `new SvelteDate with ${what} throws the exception of the built-in constructor` });
	cases.push({ name: 'constructor-without-new', args: ['0'], isNew: false, ops: [], spec: [REQ('constructor'), 'sec-sveltedate-constructor'], description: 'SvelteDate called without new throws a TypeError' });
}

const BASE = Date.UTC(2024, 0, 15, 10, 30, 20, 500);

// ---- a call between the writes ------------------------------------------------------------------
{
	/** @type {Array<[string, Read, Op, Op]>} */
	const methods = [
		['hours', { m: 'getUTCHours' }, set('setUTCHours', 11), set('setUTCHours', 10)],
		['day', { m: 'getUTCDay' }, set('setUTCDate', 16), set('setUTCDate', 15)],
		['date-string', { m: 'toUTCString' }, set('setUTCSeconds', 21), set('setUTCSeconds', 20)],
		['time', { m: 'getTime' }, set('setTime', BASE + 1), set('setTime', BASE)],
		['number', { coerce: 'number' }, set('setTime', BASE + 1), set('setTime', BASE)],
		['template', { coerce: 'string' }, set('setUTCMinutes', 31), set('setUTCMinutes', 30)]
	];
	/** @type {Array<[string, (rd: Read) => Op[], string]>} */
	const between = [
		['none', () => [], 'without a call of the method in between'],
		['other', () => [call('getUTCFullYear'), call({ m: 'getUTCHours', a: '0' })], 'with calls of another method and of a method with an argument in between'],
		['call', (rd) => [call(rd)], 'with a call outside every reaction in between'],
		['reaction', (rd) => [start('der', rd), flush], 'with a derived that calls the method, and a flush, in between']
	];
	for (const [key, rd, away, back] of methods)
		for (const kind of /** @type {const} */ (['eff', 'der'])) {
			const spec = [REQ('getter-read-between'), REQ('getter'), REQ('getter-isolated')];
			if ('coerce' in rd) spec.push(REQ('coercion'));
			for (const [how, ops, what] of between)
				cases.push({
					name: `between-${key}-${how}-${kind}`,
					args: [String(BASE)],
					ops: [start(kind, rd), flush, away, ...ops(rd), back, flush, away, flush],
					spec,
					description: `Writes that change a result and change it back, read by ${kind === 'eff' ? 'an effect' : 'a derived'}, ${what}`
				});
		}
	cases.push({
		name: 'between-same-result',
		args: [String(BASE)],
		ops: [start('eff', 'getUTCHours'), flush, set('setUTCMinutes', 31), call('getUTCHours'), set('setUTCMinutes', 30), flush],
		spec: [REQ('getter-read-between'), REQ('getter-isolated')],
		description: 'A call between writes, made while the result was the one that the effect saw, does not run the effect again'
	});
	cases.push({
		name: 'between-away-twice',
		args: [String(BASE)],
		ops: [start('eff', 'getUTCHours'), flush, set('setUTCHours', 11), set('setUTCHours', 10), call('getUTCHours'), set('setUTCHours', 12), set('setUTCHours', 10), flush],
		spec: [REQ('getter-read-between'), REQ('getter-isolated')],
		description: 'A call between writes, made after the first change was undone, does not run the effect again'
	});
}

// ---- coercion -----------------------------------------------------------------------------------
for (const [key, coerce, what] of /** @type {const} */ ([
	['number', 'number', 'unary plus'],
	['template', 'string', 'a template literal'],
	['concat', 'default', 'date + ""']
])) {
	for (const kind of /** @type {const} */ (['eff', 'der']))
		cases.push({
			name: `coercion-${key}-${kind}`,
			args: [String(BASE)],
			ops: [
				start(kind, { coerce }),
				flush,
				set('setUTCMilliseconds', 501), // no change of toString()
				flush,
				set('setUTCHours', 11),
				flush,
				set('setTime', 'NaN'),
				flush,
				set('setTime', 'NaN'), // NaN is not IsStrictlyEqual to NaN, "Invalid Date" is to itself
				flush,
				set('setTime', 0),
				call({ coerce }),
				flush
			],
			spec: [REQ('coercion'), 'sec-sveltedate-reading'],
			description: `${kind === 'eff' ? 'An effect' : 'A derived'} that converts a SvelteDate with ${what} runs again when the result of the method that the conversion calls changes`
		});
}

// ---- setters ------------------------------------------------------------------------------------
{
	/** @type {Array<[string, any[][]]>} */
	const setters = [
		['setUTCDate', [[31], [0], [32]]],
		['setUTCDay', []],
		['setUTCFullYear', [[2025], [2023, 1], [2023, 1, 31]]],
		['setUTCHours', [[5], [25, 61], [1, 2, 3], [1, 2, 3, 4]]],
		['setUTCMilliseconds', [[7], [-1]]],
		['setUTCMinutes', [[5], [61, 2], [1, 2, 3]]],
		['setUTCMonth', [[1], [13, 2]]],
		['setUTCSeconds', [[5], [61, 2]]],
		['setTime', [[42], [1.9], ['8.64e15 + 1'], ['"17"'], ['null'], [0]]]
	];
	for (const [n, lists] of setters)
		if (lists.length)
			cases.push({
				name: `setter-${n.slice(3).replace(/UTC/, 'utc').replace(/([a-z])([A-Z])/g, '$1-$2').toLowerCase()}`,
				args: [String(BASE)],
				ops: [start('eff', 'getTime'), flush, ...lists.flatMap((a) => [set(n, ...a), call('getTime')]), set(n, 'NaN'), call('getTime'), set(n, 3), call('getTime'), flush],
				spec: [REQ('setter-returns')],
				description: `${n} returns what the built-in method returns, the new time value`
			});
	const all = ['setDate', 'setHours', 'setMilliseconds', 'setMinutes', 'setMonth', 'setSeconds', 'setUTCDate', 'setUTCHours', 'setUTCMilliseconds', 'setUTCMinutes', 'setUTCMonth', 'setUTCSeconds'];
	cases.push({
		name: 'setter-invalid-date',
		args: ['NaN'],
		ops: all.flatMap((n) => [set(n, 1), call('getTime')]),
		spec: [REQ('setter-returns')],
		description: 'The writing methods that set a part of an invalid date return NaN'
	});
	cases.push({
		name: 'setter-throws',
		args: [String(BASE)],
		ops: [start('eff', 'getTime'), flush, set('setTime', '10n'), call('getTime'), set('setUTCHours', 1, "Symbol('s')"), call('getTime'), flush, set('setUTCHours', 1), flush],
		spec: [REQ('setter-returns'), 'sec-sveltedate-writing'],
		description: 'A writing method whose argument is not convertible to a number throws the exception of the built-in method and changes nothing'
	});
}

// ---- shared deriveds ----------------------------------------------------------------------------
{
	const spec = [REQ('shared')];
	const writes = [set('setUTCHours', 11), flush, set('setUTCHours', 12), flush, call('getUTCHours')];
	cases.push(
		{
			name: 'shared-first-in-derived',
			args: [String(BASE)],
			ops: [start('der', 'getUTCHours'), flush, start('eff', 'getUTCHours'), start('der', 'getUTCHours', 'getTime'), start('eff', 'getUTCMinutes'), flush, ...writes],
			spec,
			description: 'A derived calls a reading method first; effects and a derived that call it later observe every write'
		},
		{
			name: 'shared-first-outside',
			args: [String(BASE)],
			creator: 'der',
			ops: [call('getUTCHours'), start('eff', 'getUTCHours'), start('der', 'getUTCHours'), flush, ...writes],
			spec,
			description: 'A date created while a derived is evaluated, whose reading method is first called outside every reaction: every reader observes every write'
		},
		{
			name: 'shared-created-in-effect',
			args: [String(BASE)],
			creator: 'eff',
			ops: [start('der', 'getUTCHours'), start('eff', 'getUTCHours'), flush, ...writes],
			spec,
			description: 'A date created while an effect runs, whose reading method is first called by a derived: every reader observes every write'
		},
		{
			name: 'shared-later-reader-destroyed',
			args: [String(BASE)],
			ops: [start('der', 'getUTCHours'), start('eff', 'getUTCHours'), start('eff', 'getUTCHours'), flush, destroy(1), ...writes],
			spec,
			description: 'The destruction of a reaction that called a reading method after another one does not affect the other readers'
		},
		{
			name: 'shared-first-effect-destroyed',
			args: [String(BASE)],
			ops: [start('eff', 'getUTCHours'), flush, start('eff', 'getUTCHours'), start('der', 'getUTCHours'), flush, destroy(0), ...writes],
			spec,
			description: 'After the destruction of the effect that called a reading method first, the other readers observe every write'
		},
		{
			name: 'shared-first-derived-destroyed',
			args: [String(BASE)],
			ops: [start('der', 'getUTCHours'), flush, start('eff', 'getUTCHours'), flush, destroy(0), ...writes],
			spec,
			description: 'After the destruction of the derived that called a reading method first, the other readers observe every write'
		},
		{
			name: 'shared-created-in-derived',
			args: [String(BASE)],
			creator: 'der',
			ops: [start('eff', 'getUTCHours'), start('eff', 'getUTCHours'), flush, ...writes],
			spec,
			description: 'A date created while a derived is evaluated: the effect that calls a reading method first observes every write, as the others do'
		},
		{
			name: 'shared-first-in-nested-effect',
			args: [String(BASE)],
			creator: 'run',
			ops: [start('eff', 'getUTCHours'), start('eff', 'getUTCHours'), flush, ...writes],
			spec,
			description: 'A date created by an effect that is still running when a nested effect calls a reading method first: every nested effect observes every write'
		}
	);
}

// ---- the model ----------------------------------------------------------------------------------

function run(/** @type {Case} */ c) {
	const o = JSON.parse(execFileSync(BIN, ['date-world'], { input: JSON.stringify(input(c)), encoding: 'utf8', maxBuffer: 1 << 26 }));
	if (o.error) throw new Error(`${c.name}: ${o.error}`);
	if (JSON.stringify(o).includes('"missing"')) throw new Error(`${c.name}: a value is missing in the tables`);
	if (o.log && !o.ret) throw new Error(`${c.name}: a writing method of the host does not return the new time value`);
	return o;
}
const sound = (/** @type {any} */ o) => !o.inert && JSON.stringify(o.log) === JSON.stringify(o.written);

// ---- random programs ----------------------------------------------------------------------------
{
	let a = 0x20050;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	const int = (/** @type {number} */ n) => Math.floor(next() * n);
	const pick = (/** @type {any[]} */ xs) => xs[int(xs.length)];
	/** @type {Array<() => Op>} */
	const writes = [
		() => set('setUTCHours', pick([10, 11])),
		() => set('setUTCHours', pick([10, 11])),
		() => set('setUTCMinutes', pick([30, 31])),
		() => set('setUTCMilliseconds', pick([500, 501])),
		() => set('setUTCDate', pick([15, 16])),
		() => set('setTime', pick([BASE, BASE + 3600000, 'NaN', 0]))
	];
	/** @type {Read[]} */
	const reads = [
		{ m: 'getUTCHours' }, { m: 'getUTCHours' }, { m: 'getUTCMinutes' }, { m: 'getUTCDay' }, { m: 'getTime' }, { m: 'toJSON' }, { m: 'toUTCString' },
		{ m: 'getUTCHours', a: '0' }, { coerce: 'number' }, { coerce: 'string' }, { coerce: 'default' }
	];
	for (let n = 0; n < RANDOM; ) {
		/** @type {Op[]} */
		const ops = [];
		let readers = 0;
		const add = () => {
			ops.push(start(pick(['eff', 'der']), ...Array.from({ length: 1 + int(2) }, () => pick(reads))));
			readers++;
		};
		add();
		add();
		ops.push(flush);
		const length = 10 + int(8);
		for (let k = 0; k < length; k++) {
			const r = int(20);
			if (r < 9) ops.push(pick(writes)());
			else if (r < 12) ops.push(call(pick(reads)));
			else if (r < 13) add();
			else if (r < 14) ops.push(destroy(int(readers)));
			else ops.push(flush);
		}
		ops.push(flush);
		/** @type {Case} */
		const c = { name: `random-${String(n).padStart(3, '0')}`, args: [String(pick([BASE, BASE, 'NaN']))], creator: pick([null, null, 'eff', 'der']), ops, spec: [], description: '' };
		const o = run(c);
		if (!sound(o)) continue; // see DEFECTS
		n++;
		const spec = new Set(['sec-sveltedate-reading', 'sec-sveltedate-writing', REQ('setter-returns')]);
		/** the reads of each reader, and what its last run saw */
		const rx = ops.flatMap((op) => (op.op === 'start' ? [{ reads: op.reads, last: /** @type {any} */ (null) }] : []));
		for (const e of o.log)
			if (e.flush)
				e.flush.forEach((/** @type {any} */ vs, /** @type {number} */ i) => {
					if (!vs) return;
					const { reads: rs, last } = rx[i];
					if (last) {
						if (rs.some((r) => 'coerce' in r)) spec.add(REQ('coercion'));
						if (rs.some((r) => 'a' in r)) spec.add(REQ('getter-args'));
						else if (JSON.stringify(last) !== JSON.stringify(vs)) spec.add(REQ('getter'));
						else if (!/nan/.test(JSON.stringify(vs))) spec.add(REQ('getter-read-between'));
					}
					rx[i].last = vs;
				});
		const names = rx.map((r) => new Set(r.reads.flatMap((x) => ('m' in x ? [x.m] : []))));
		if (names.some((s, i) => names.some((t, j) => i < j && [...s].some((m) => t.has(m))))) spec.add(REQ('shared'));
		c.spec = [...spec].sort();
		c.description = `A random program over a SvelteDate with ${rx.length} reactions`;
		cases.push(c);
	}
}

// ---- the tests ----------------------------------------------------------------------------------

const MODULE = `// Generated by tools/lean-packages/20-stdlib-reactivity-05.js. Do not edit: regenerate.
import { SvelteDate } from 'svelte/reactivity';
export { SvelteDate };

/**
 * Calls \`make\` outside every reaction, while an effect runs, or while a derived is evaluated.
 * @param {null | 'eff' | 'der'} creator
 * @param {() => any} make
 * @param {() => void} flushSync
 */
export function create(creator, make, flushSync) {
	if (creator === null) return make();
	let made;
	if (creator === 'eff') {
		$effect.root(() => {
			$effect(() => {
				made = make();
			});
		});
		flushSync();
	} else {
		const d = $derived.by(make);
		made = d;
	}
	return made;
}

/**
 * Starts a reaction that calls \`run\`: an effect, or a derived that an effect reads.
 * @param {'eff' | 'der'} kind
 * @param {() => void} run
 * @param {boolean} [now] whether the effect runs at once, as \`$effect.pre\` does in a running effect
 */
export function start(kind, run, now = false) {
	if (now) {
		return $effect.root(() => {
			$effect.pre(run);
		});
	}
	return $effect.root(() => {
		if (kind === 'eff') {
			$effect(() => {
				run();
			});
		} else {
			const d = $derived.by(() => {
				run();
				return {};
			});
			$effect(() => {
				d;
			});
		}
	});
}
`;

const source = (/** @type {Read} */ r) =>
	'coerce' in r
		? { number: '(d) => +d', string: '(d) => `${d}`', default: "(d) => d + ''" }[r.coerce]
		: `(d) => d.${r.m}(${r.a ?? ''})`;
const opSource = (/** @type {Op} */ o) => {
	if (o.op === 'set') return `{ op: 'set', write: (d) => d.${o.n}(${o.args.join(', ')}) }`;
	if (o.op === 'call') return `{ op: 'call', read: ${source(o.rd)} }`;
	if (o.op === 'start') return `{ op: 'start', kind: '${o.kind}', reads: [${o.reads.map(source).join(', ')}] }`;
	if (o.op === 'destroy') return `{ op: 'destroy', i: ${o.i} }`;
	return `{ op: 'flush' }`;
};

function testFile(/** @type {Case} */ c, /** @type {any} */ o) {
	const construct = `${(c.isNew ?? true) ? 'new ' : ''}m.SvelteDate(${c.args.join(', ')})`;
	const head = `// Generated by tools/lean-packages/20-stdlib-reactivity-05.js from the Lean model of SvelteDate
// (formal/lean/SvelteStdlib/Pkg20StdlibReactivity05World.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
	const meta = `	spec: ${JSON.stringify([...new Set(c.spec)])},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model; client only, since the server variant is the built-in Date)`)},
	kind: 'runtime',
	modes: ['client'],
`;
	if (o.throws)
		return `${head}
export default defineTest({
${meta}
	test({ module: m, assert }) {
		assert.throws(() => ${construct}, (e) => e.name === ${JSON.stringify(o.throws)});
	}
});
`;
	const nested = c.creator === 'run' ? c.ops.findIndex((op) => op.op === 'flush') : -1;
	const usesDate = c.args.some((a) => a.includes('date('));
	return `${head}
/** The program: writing methods, reads outside every reaction, reactions with their reads, flushes. */
const program = [
${c.ops.map((op) => `	${opSource(op)}`).join(',\n')}
];

/** What the model observes: the return value or the exception of each writing method, the result of
 * each read outside a reaction, and for each flush the results of the run of each reaction, or null
 * if it does not run. A string that names an instant in a time zone is replaced by the instant. */
const expected = [
${o.log.map((/** @type {any} */ e) => `	${JSON.stringify(e)}`).join(',\n')}
];

${c.now ? '' : `const encode = (v) =>
	typeof v === 'number' && Number.isNaN(v) ? { nan: true } : typeof v === 'string' && /GMT[+-]/.test(v) ? new Date(v).toISOString() : v;

`}export default defineTest({
${meta}
	test({ module: m, assert, flushSync }) {
${usesDate ? '		const date = (t) => new m.SvelteDate(t);\n' : ''}${c.now ? '		const before = Date.now();\n' : ''}${nested < 0 ? `		const d = m.create(${JSON.stringify(c.creator ?? null)}, () => ${construct}, flushSync);
${c.now ? `		const time = Date.prototype.getTime.call(d);
		assert.ok(before <= time && time <= Date.now());
		const encode = (v) => (v === time ? 0 : v); // the model ran with the time value 0
` : ''}` : `		let d;
`}		const log = [];
		const stops = [];
		let runs = [];
${nested < 0 ? '' : `		// the first effects are nested in the effect that creates the date, which is still running
		runs = [${c.ops.slice(0, nested).map(() => 'null').join(', ')}];
		m.create('eff', () => {
			d = ${construct};
			for (const o of program.slice(0, ${nested})) {
				const i = stops.length;
				stops.push(m.start(o.kind, () => (runs[i] = o.reads.map((read) => encode(read(d)))), true));
			}
		}, flushSync);
		log.push({ flush: runs });
`}		for (const o of program${nested < 0 ? '' : `.slice(${nested + 1})`}) {
			if (o.op === 'set') {
				try {
					log.push({ ret: encode(o.write(d)) });
				} catch (e) {
					log.push({ throws: e.name });
				}
			} else if (o.op === 'call') {
				log.push({ call: encode(o.read(d)) });
			} else if (o.op === 'start') {
				const i = stops.length;
				stops.push(
					m.start(o.kind, () => {
						const results = o.reads.map((read) => encode(read(d)));
						runs[i] = runs[i] ? ['ran twice', runs[i], results] : results;
					})
				);
			} else if (o.op === 'destroy') {
				stops[o.i]();
			} else {
				runs = stops.map(() => null);
				flushSync();
				log.push({ flush: runs });
			}
		}
		stops.forEach((stop) => stop());
		assert.deepEqual(log, expected);
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	const o = run(c);
	if (!o.throws && sound(o) === DEFECTS.has(c.name)) throw new Error(`${c.name}: the algorithm as written ${sound(o) ? 'agrees' : 'differs'}`);
	if (files.has(`${c.name}/test.js`)) throw new Error(`duplicate name ${c.name}`);
	files.set(`${c.name}/test.js`, testFile(c, o));
	files.set(`${c.name}/main.svelte.js`, MODULE);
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
	console.log(`90-formal-pkg-20-stdlib-reactivity-05: ${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`90-formal-pkg-20-stdlib-reactivity-05: ${cases.length} tests written`);
}
