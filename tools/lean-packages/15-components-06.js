#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-15-components-06) for the context functions,
 * their keys, `createContext` and the isolation of mounted trees (chapter 15, sec-context) from the Lean
 * model.
 *
 * A case is a program: statements `x[d] = ...` that call the context functions, component instances and
 * `mount` calls, nested in any way. The expected result of every statement is the one that
 * `svelte-model contexts` computes (formal/lean/SvelteRender/Pkg15Components06*.lean). Families:
 *
 * - key-*: keys of every type, and SameValueZero (context.key);
 * - set-*: the results of setContext (context.set.returns);
 * - all-*: the entries of getAllContexts and their order (context.all);
 * - create-*: createContext (context.create, context.create.set, .get, .has, .missing);
 * - mount-*: trees mounted by an event handler and by components (context.mount-isolation);
 * - random-*: random programs.
 *
 * In a `tree` case the program is the main component, and it runs in every mode; in a `page` case an event
 * handler runs it, outside of a component. In a `page` case where no component sets context after a `mount`
 * call (what an instance sees of context that an ancestor sets later is implementation-defined), an effect
 * of every instance also reads all its context, after all trees are mounted (`Ctx.later`).
 *
 *   node tools/lean-packages/15-components-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-15-components-06';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- programs ------------------------------------------------------------------------------------

/** An operand: the JSON of the model and its JavaScript. @typedef {{ json: any, js: string }} Arg */
/** The right side of a statement. @typedef {{ json: any, js: string, uses: string[] }} Op */
/** @typedef {{ op: Op, d: number } | { comp: Node[] } | { mount: Array<[Arg, Arg]> | null, body: Node[] }} Node */

/** @param {any} json @param {string} js @returns {Arg} */
const lit = (json, js) => ({ json: { lit: { l: json } }, js });
/** @param {number} n */
const num = (n) => lit({ num: [n, 1] }, String(n));
/** @param {string} s */
const str = (s) => lit({ str: s }, `'${s}'`);
/** The variable x[i]. @param {number} i @returns {Arg} */
const x = (i) => ({ json: { var: { i } }, js: `x[${i}]` });
const L = {
	undef: lit('undefined', 'undefined'),
	null: lit('null', 'null'),
	true: lit('true', 'true'),
	false: lit('false', 'false'),
	nan: lit('NaN', 'NaN'),
	zero: num(0),
	negZero: lit('-0', '-0'),
	inf: lit('Infinity', 'Infinity'),
	negInf: lit('-Infinity', '-Infinity'),
	half: lit({ num: [1, 2] }, '0.5'),
	big: lit({ big: 1 }, '1n'),
	bigZero: lit({ big: 0 }, '0n'),
	sym: lit({ sym: 1 }, `Symbol.for('1')`),
	sym2: lit({ sym: 2 }, `Symbol.for('2')`)
};

/** @param {string} name @param {any} fields @param {string} js @param {string[]} [uses] */
const op = (name, fields, js, uses = []) => ({ json: fields === null ? name : { [name]: fields }, js, uses });
const O = {
	/** @param {Arg} a */
	copy: (a) => op('copy', { a: a.json }, a.js),
	object: () => op('object', null, '{}'),
	create: () => op('create', null, 'createContext()', ['createContext']),
	/** @param {Arg} a @param {number} i */
	elem: (a, i) => op('elem', { a: a.json, i }, `${a.js}[${i}]`),
	/** @param {Arg} f @param {Arg[]} args */
	call: (f, ...args) => op('call', { f: f.json, args: args.map((a) => a.json) }, `${f.js}(${args.map((a) => a.js).join(', ')})`),
	/** @param {Arg} k @param {Arg} v */
	set: (k, v) => op('set', { k: k.json, v: v.json }, `setContext(${k.js}, ${v.js})`, ['setContext']),
	/** @param {Arg} k */
	get: (k) => op('get', { k: k.json }, `getContext(${k.js})`, ['getContext']),
	/** @param {Arg} k */
	has: (k) => op('has', { k: k.json }, `hasContext(${k.js})`, ['hasContext']),
	all: () => op('all', null, 'getAllContexts()', ['getAllContexts']),
	/** @param {number} i */
	keyAt: (i) => op('keyAt', { i }, `[...getAllContexts().keys()][${i}]`, ['getAllContexts']),
	/** @param {number} i */
	valAt: (i) => op('valAt', { i }, `[...getAllContexts().values()][${i}]`, ['getAllContexts'])
};

/** The statement x[d] = o. @param {number} d @param {Op} o @returns {Node} */
const st = (d, o) => ({ op: o, d });
/** A statement whose value is only logged: x[99] = o. @param {Op} o */
const log = (o) => st(99, o);
/** @param {Node[]} body @returns {Node} */
const comp = (...body) => ({ comp: body });
/** @param {Array<[Arg, Arg]> | null} opt @param {Node[]} body the code of a wrapper function, then the component @returns {Node} */
const mount = (opt, ...body) => ({ mount: opt, body });

/** The functions of the context x[i]: `get`, `set` and `has` in x[i + 1], x[i + 2] and x[i + 3]. @param {number} i */
const context = (i) => [st(i, O.create()), st(i + 1, O.elem(x(i), 0)), st(i + 2, O.elem(x(i), 1)), st(i + 3, O.elem(x(i), 2))];

/** @typedef {{ name: string, spec: string[], description: string, tree?: Node[], page?: Node[] }} Case */

const everyKey = [
	L.undef, L.null, L.true, L.nan, L.zero, num(1), L.half, L.inf, L.negInf, L.big, L.bigZero, str(''), str('1'), str('NaN'),
	str('undefined'), str('a'), str('\u{1F600}'), L.sym, L.sym2, x(0), x(1), x(4)
];
const [a, b, c, z, one, two, three] = [str('a'), str('b'), str('c'), str('z'), num(1), num(2), num(3)];
const reads = (/** @type {Arg} */ k) => [log(O.get(k)), log(O.has(k))];

/** @type {Case[]} */
const cases = [
	{
		name: 'key-every-type',
		spec: ['context.key', 'context.all'],
		description: 'Values of every type are keys: a descendant reads each one with an equal value, and keys that differ in type or are different objects are different keys',
		tree: [
			st(0, O.object()),
			st(1, O.object()),
			...context(3),
			...everyKey.map((k, i) => log(O.set(k, num(100 + i)))),
			comp(...everyKey.map((k) => log(O.get(k))), st(2, O.object()), ...[x(2), L.false, two, str('A'), str('0')].flatMap(reads), log(O.all()))
		]
	},
	{
		name: 'key-same-value-zero',
		spec: ['context.key', 'context.set.returns'],
		description: 'NaN is one key, +0 and -0 are one key, stored as +0 whichever comes first, and 0n is another; setting the same key again replaces the value and keeps its place',
		tree: [
			log(O.set(L.negZero, str('minus'))),
			log(O.set(L.nan, one)),
			...[L.zero, L.negZero, L.bigZero, L.false, str('')].flatMap(reads),
			comp(log(O.set(L.zero, str('plus'))), log(O.set(L.nan, L.nan)), ...reads(L.negZero), ...reads(L.nan), log(O.all())),
			comp(log(O.keyAt(0)), log(O.all()))
		]
	},
	{
		name: 'set-returns',
		spec: ['context.set.returns'],
		description: 'setContext returns its second argument, whatever the key and the value are; outside of a component it throws and returns nothing',
		page: [
			st(0, O.object()),
			st(1, O.set(a, x(0))),
			mount(
				null,
				st(2, O.set(a, x(0))),
				comp(st(3, O.set(b, x(0))), log(O.copy(x(2))), ...[L.undef, L.null, L.nan, L.negZero, L.false, L.big, str(''), L.sym].map((v) => log(O.set(a, v))), ...reads(b))
			),
			st(3, O.set(b, one)),
			log(O.copy(x(3)))
		]
	},
	{
		name: 'all-order',
		spec: ['context.all'],
		description: 'getAllContexts gives the inherited entries in the order in which they were first set, with the value of the nearest setter, and then those of the instance; siblings do not add entries',
		tree: [
			log(O.all()),
			log(O.set(c, one)),
			log(O.set(a, one)),
			log(O.all()),
			comp(
				log(O.set(z, two)),
				log(O.set(a, two)),
				comp(log(O.set(b, three)), log(O.set(z, three)), log(O.set(c, L.undef)), log(O.all()), comp(log(O.all()))),
				comp(log(O.all()), log(O.set(b, L.null)), log(O.all()))
			),
			comp(log(O.set(b, two)), log(O.all()))
		]
	},
	{
		name: 'create-result',
		spec: ['context.create', 'context.create.set', 'context.create.get', 'context.create.has'],
		description: 'createContext returns an Array of three functions; the key is a value that only the context map gives: with it, getContext, hasContext and setContext are get, has and set',
		tree: [
			...context(0),
			...context(4),
			log(O.elem(x(0), 3)),
			...[x(0), x(1), x(2), x(3)].flatMap(reads),
			log(O.call(x(6), str('other'))),
			comp(
				log(O.call(x(2), str('value'))),
				log(O.all()),
				st(8, O.keyAt(1)),
				st(9, O.valAt(1)),
				...reads(x(8)),
				comp(log(O.set(x(8), str('by setContext'))), log(O.call(x(1))), log(O.call(x(3))), log(O.call(x(5)))),
				comp(log(O.call(x(1))))
			)
		]
	},
	{
		name: 'create-nearest',
		spec: ['context.create.set', 'context.create.get', 'context.create.has', 'context.create.missing'],
		description: 'get returns the value of the nearest component that called set, at any depth, and has is true below it, also for undefined; elsewhere get throws missing_context and has is false; set returns its argument',
		tree: [
			...context(0),
			...context(4),
			log(O.call(x(3))),
			log(O.call(x(1))),
			comp(
				log(O.call(x(2), one)),
				log(O.call(x(1))),
				comp(
					comp(log(O.call(x(1))), log(O.call(x(3))), log(O.call(x(5))), log(O.call(x(7)))),
					comp(log(O.call(x(1))), log(O.call(x(2), two)), log(O.call(x(1))), comp(log(O.call(x(1))))),
					comp(log(O.call(x(1))))
				)
			),
			comp(log(O.call(x(2))), log(O.call(x(3))), log(O.call(x(1))), comp(log(O.call(x(3))), log(O.call(x(1))))),
			comp(log(O.call(x(3))), log(O.call(x(1))))
		]
	},
	{
		name: 'create-outside',
		spec: ['context.create.set', 'context.create.get', 'context.create.has', 'context.create.missing'],
		description: 'Outside of a component the functions of createContext throw lifecycle_outside_component, before and after a tree that set the context was mounted; in a tree without the context get throws missing_context',
		page: [
			...context(0),
			log(O.call(x(1))),
			log(O.call(x(2), one)),
			log(O.call(x(3))),
			mount(null, comp(log(O.call(x(2), one)), log(O.call(x(1))))),
			log(O.call(x(1))),
			log(O.call(x(3))),
			mount(null, comp(log(O.call(x(1))), log(O.call(x(3)))))
		]
	},
	{
		name: 'mount-wrappers',
		spec: ['context.mount-isolation', 'context.create.missing'],
		description: 'The context that a wrapper function sets is visible to every instance of its tree, and not to the trees mounted before or after it (which also read all their context in an effect when every tree is mounted), with another wrapper, with a context option or with neither',
		page: [
			...context(0),
			mount(null, comp(log(O.all()), log(O.set(c, L.null)))),
			mount(null, log(O.set(a, one)), log(O.call(x(2), str('wrapped'))), comp(log(O.set(b, one)), comp(...reads(a), log(O.call(x(1))), log(O.all())))),
			mount(null, comp(...reads(a), log(O.call(x(3))), log(O.call(x(1))), comp(log(O.all())))),
			mount(null, log(O.set(b, two)), comp(comp(log(O.all())))),
			mount([[c, three]], log(O.set(a, two)), comp(log(O.set(c, one)), comp(log(O.all())))),
			mount([], comp(comp(log(O.all()))))
		]
	},
	{
		name: 'mount-in-component',
		spec: ['context.mount-isolation'],
		description: 'A wrapper function of a tree that a component mounts sets context for this tree only, not for the component, its children or the next tree; without a context option the trees also see the context of the component',
		page: [
			mount(
				null,
				log(O.set(a, one)),
				comp(
					log(O.set(b, one)),
					mount(null, log(O.set(a, two)), log(O.set(c, two)), comp(log(O.set(z, two)), comp(log(O.all())))),
					log(O.all()),
					mount(null, comp(log(O.all()))),
					mount([[z, three]], log(O.set(b, three)), comp(comp(log(O.all())))),
					log(O.all()),
					comp(log(O.all()))
				)
			),
			mount(null, comp(log(O.all())))
		]
	}
];

// ---- random programs -----------------------------------------------------------------------------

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

/** @param {number} seed @param {boolean} page @returns {Node[]} */
function randomProgram(seed, page) {
	const { below, pick } = random(seed);
	const free = () => 8 + below(3);
	const key = () => pick([a, a, b, L.zero, L.negZero, L.nan, x(free()), x(1)]);
	const value = () => pick([one, two, str('v'), L.undef, x(free()), x(0)]);
	/** @returns {Node} */
	const statement = () =>
		pick([
			() => log(O.set(key(), value())),
			() => log(O.set(key(), value())),
			() => log(O.get(key())),
			() => log(O.has(key())),
			() => log(O.all()),
			() => log(O.call(x(pick([1, 5])))),
			() => log(O.call(x(pick([1, 5])))),
			() => log(O.call(x(pick([2, 6])), value())),
			() => log(O.call(x(pick([2, 6])), value())),
			() => log(O.call(x(pick([3, 7])))),
			() => st(free(), pick([O.object(), O.keyAt(below(3)), O.valAt(below(3)), O.elem(x(free()), below(3))]))
		])();
	/** @param {number} n @param {number} depth @returns {Node[]} */
	const code = (n, depth) => Array.from({ length: n }, () => (page && depth > 0 && below(5) === 0 ? tree(depth - 1) : statement()));
	/** @param {number} depth @returns {Node} */
	const instance = (depth) => comp(...code(1 + below(3), depth), ...Array.from({ length: depth > 0 ? below(3) : 0 }, () => instance(depth - 1)));
	/** @param {number} depth @returns {Node} */
	const tree = (depth) => mount(below(3) ? null : [[key(), value()]], ...code(below(3), 0), instance(depth));
	const start = [...context(0), ...context(4)];
	return page ? [...start, ...Array.from({ length: 4 }, () => pick([statement, () => tree(2), () => tree(2)])())] : [...start, ...code(3, 0), instance(3), instance(2)];
}

const RANDOM = 4;
const every = ['context.all', 'context.key', 'context.set.returns', 'context.create', 'context.create.set', 'context.create.get', 'context.create.has', 'context.create.missing'];
for (let i = 0; i < RANDOM; i++) {
	cases.push({ name: `random-tree-${i}`, spec: every, description: 'A random tree of components that set and read context by keys and by the functions of createContext', tree: randomProgram(100 + i, false) });
	cases.push({ name: `random-page-${i}`, spec: ['context.mount-isolation', ...every], description: 'Random trees mounted by an event handler and by components, with wrapper functions and context options', page: randomProgram(500 + i, true) });
}

// ---- the model -----------------------------------------------------------------------------------

/** @param {Node} n @returns {any} */
function json(n) {
	if ('op' in n) return { op: { d: n.d, o: n.op.json } };
	if ('comp' in n) return { comp: { body: n.comp.map(json) } };
	return { mount: { opt: n.mount && n.mount.map(([k, v]) => [k.json, v.json]), body: n.body.map(json) } };
}
const inputs = cases.map((t) => (t.page ?? [mount(null, comp(...(t.tree ?? [])))]).map(json));
/** @type {Array<{ log: any[], heap: string[], later: any[] }>} */
const answers = JSON.parse(execFileSync(BIN, ['contexts'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** Whether no component sets context after a mount call in its script. @param {Node[]} nodes @returns {boolean} */
const settled = (nodes, inComponent = false) =>
	nodes.every((n, i) => {
		if ('comp' in n) return settled(n.comp, true);
		if ('mount' in n) return settled(n.body);
		return !inComponent || !(n.op.json.set || n.op.json.call) || !nodes.slice(0, i).some((m) => 'mount' in m);
	});

/** For every component context in the order of creation, whether it is that of an instance (or the root context of a mount call). @param {Node[]} nodes @returns {boolean[]} */
const instances = (nodes) => nodes.flatMap((n) => ('comp' in n ? [true, ...instances(n.comp)] : 'mount' in n ? [false, ...instances(n.body)] : []));

/** What the helper `run` logs for the results of a program: objects are numbered as they appear. @param {{ log: any[], heap: string[] }} answer @param {any[]} later the results that the helper `report` logs */
function expected({ log, heap }, later) {
	/** @type {Map<number, number>} */
	const ids = new Map();
	/** @param {any} v @returns {string} */
	const show = (v) => {
		if (typeof v === 'string') return v;
		if (v.num) return String(v.num[0] / v.num[1]);
		if ('big' in v) return `${v.big}n`;
		if ('str' in v) return JSON.stringify(v.str);
		if ('sym' in v) return `Symbol(${v.sym})`;
		if (!ids.has(v.obj)) ids.set(v.obj, ids.size + 1);
		return `${heap[v.obj] === 'object' ? '' : `${heap[v.obj]} `}#${ids.get(v.obj)}`;
	};
	return [...log, ...later].map((o) => ('err' in o ? `throws ${o.err}` : 'map' in o ? `Map {${o.map.map((/** @type {any[]} */ [k, v]) => `${show(k)} => ${show(v)}`).join(', ')}}` : show(o.val)));
}

// ---- the files -----------------------------------------------------------------------------------

const HEADER = `Generated by tools/lean-packages/15-components-06.js from the Lean model\n// (formal/lean/SvelteRender/Pkg15Components06*.lean, Annex D). Do not edit: regenerate.\n`;

const RUN = `/** The variables of the program. */
export const x = [];
/** The numbers of the objects, in the order in which they are logged. */
let ids = new Map();
/** What the effects have read: the number of the component, and the entries. */
const later = [];

export function reset() {
	x.length = 0;
	later.length = 0;
	ids = new Map();
}

function show(value) {
	if (Object.is(value, -0)) return '-0';
	if (typeof value === 'string') return JSON.stringify(value);
	if (typeof value === 'bigint') return \`\${value}n\`;
	if (typeof value === 'symbol' && Symbol.keyFor(value) !== undefined) return String(value);
	if (value === null || !['object', 'function', 'symbol'].includes(typeof value)) return String(value);
	if (!ids.has(value)) ids.set(value, ids.size + 1);
	// the kind of value that createContext uses as its key is implementation-defined
	const kind = Array.isArray(value) ? \`array of \${value.length} \` : typeof value === 'function' ? 'function ' : '';
	return \`\${kind}#\${ids.get(value)}\`;
}

/** In an effect of component C<n>: keeps the entries of the Map. */
export function keep(n, map) {
	later.push([n, new Map(map)]);
}

/** Logs what the effects have read, in the order of the components, not of the effects. */
export function report() {
	later.sort((a, b) => a[0] - b[0]).forEach(([, map]) => run(99, () => map));
}

/** The statement x[d] = fn(): logs the value, the entries of a Map (which is not assigned), or the error. */
export function run(d, fn) {
	let value;
	try {
		value = fn();
	} catch (e) {
		// the format of the message is that of the reference; the test reads the code at the reference level only
		console.log(\`throws \${e instanceof TypeError ? 'TypeError' : (/\\w+_\\w+/.exec(e.message)?.[0] ?? e.message)}\`);
		return;
	}
	if (value instanceof Map) {
		console.log(\`Map {\${[...value].map(([k, v]) => \`\${show(k)} => \${show(v)}\`).join(', ')}}\`);
	} else {
		x[d] = value;
		console.log(show(value));
	}
}
`;

/** @type {Map<string, string>} */
const files = new Map();

cases.forEach((t, i) => {
	const later = !!t.page && settled(t.page);
	const owners = later ? instances(t.page ?? []) : [];
	const results = expected(answers[i], answers[i].later.filter((_, j) => owners[j]));
	/** The statements in the order of their execution. @type {string[]} */
	const labels = [];
	let components = 0;

	/** The lines of statements and mount calls. @param {Node[]} nodes @param {string} who @param {Set<string>} uses @param {Set<string>} imports @returns {string[]} */
	const code = (nodes, who, uses, imports) =>
		nodes.flatMap((n) => {
			if ('op' in n) {
				n.op.uses.forEach((u) => uses.add(u));
				labels.push(`${who}: x[${n.d}] = ${n.op.js}`);
				return [`run(${n.d}, () => ${n.op.js === '{}' ? '({})' : n.op.js});`];
			}
			if ('comp' in n) throw new Error('a component between statements');
			uses.add('mount');
			const inner = n.body.at(-1);
			if (!inner || !('comp' in inner)) throw new Error('a tree without a component');
			const name = `C${components + 1}`;
			const wrapper = code(n.body.slice(0, -1), `wrapper of ${name}`, uses, imports);
			if (component(inner.comp) !== name) throw new Error('a mount call in a wrapper function');
			imports.add(name);
			const opt = n.mount ? `, context: new Map([${n.mount.map(([k, v]) => `[${k.js}, ${v.js}]`).join(', ')}])` : '';
			const target = `{ target: document.createElement('div')${opt} }`;
			if (!wrapper.length) return [`mount(${name}, ${target});`];
			return ['mount((...args) => {', ...wrapper.map((l) => `\t${l}`), `\treturn ${name}(...args);`, `}, ${target});`];
		});

	/** Writes the component, and returns its name. @param {Node[]} body @param {string} [main] @returns {string} */
	function component(body, main) {
		const name = main ?? `C${++components}`;
		/** @type {Set<string>} */
		const uses = new Set();
		/** @type {Set<string>} */
		const imports = new Set();
		const at = body.findIndex((n) => 'comp' in n);
		const script = code(at < 0 ? body : body.slice(0, at), name, uses, imports);
		const children = (at < 0 ? [] : body.slice(at)).map((n) => {
			if (!('comp' in n)) throw new Error('a statement after a component');
			return component(n.comp);
		});
		children.forEach((c) => imports.add(c));
		if (later) {
			uses.add('getAllContexts');
			script.push(`$effect(() => keep(${name.slice(1)}, getAllContexts()));`);
		}
		files.set(`${t.name}/${name}.svelte`, file([...(main ? ['reset();'] : []), ...script], uses, imports, main ? ['reset'] : []) + (children.length ? `\n${children.map((c) => `<${c} />\n`).join('')}` : ''));
		return name;
	}
	/** @param {string[]} lines @param {Set<string>} uses @param {Set<string>} imports @param {string[]} helpers */
	function file(lines, uses, imports, helpers) {
		const text = lines.join('\n');
		const names = [...helpers, ...(/\bkeep\(/.test(text) ? ['keep'] : []), ...(/\brun\(/.test(text) ? ['run'] : []), ...(/\bx\[/.test(text) ? ['x'] : [])];
		const head = [
			...(uses.size ? [`import { ${[...uses].sort().join(', ')} } from 'svelte';`] : []),
			...(names.length ? [`import { ${names.join(', ')} } from './run.js';`] : []),
			...[...imports].map((c) => `import ${c} from './${c}.svelte';`)
		];
		return `<script>\n${[...head, ...(head.length && lines.length ? [''] : []), ...lines].map((l) => (l ? `\t${l}\n` : '\n')).join('')}</script>\n`;
	}

	if (t.tree) component(t.tree, 'main');
	else {
		/** @type {Set<string>} */
		const uses = new Set();
		/** @type {Set<string>} */
		const imports = new Set();
		const lines = code(t.page ?? [], 'handler', uses, imports);
		files.set(`${t.name}/main.svelte`, `${file(['function go() {', '\treset();', ...lines.map((l) => `\t${l}`), '}'], uses, imports, [...(later ? ['report'] : []), 'reset'])}\n<button onclick={go}>go</button>\n${later ? '<button onclick={report}>report</button>\n' : ''}`);
		if (later) for (let n = 1; n <= components; n++) labels.push(`C${n}, in an effect: getAllContexts()`);
	}
	if (labels.length !== results.length) throw new Error(`${t.name}: ${labels.length} statements, ${results.length} results`);
	files.set(`${t.name}/run.js`, `// ${HEADER}\n${RUN}`);
	const errors = results.some((r) => /_/.test(r) && r.startsWith('throws'));
	files.set(
		`${t.name}/test.js`,
		`// ${HEADER}import { defineTest } from '#harness';\n\n` +
			`/** The statements in the order of their execution, and what they log. */\nconst expected = [\n${labels.map((l, j) => `\t${JSON.stringify([l, results[j]])}`).join(',\n')}\n];\n\n` +
			`function check(assert, logs${errors ? ', level' : ''}) {\n` +
			(errors
				? `\t// below the reference level, only that an error is thrown\n\tconst relax = (/** @type {string} */ s) => (level === 'reference' ? s : s.replace(/^throws .*/, 'throws'));\n`
				: '') +
			`\tassert.deepEqual(logs.map((s, i) => [expected[i]?.[0], ${errors ? 'relax(s)' : 's'}]), expected${errors ? '.map(([code, s]) => [code, relax(s)])' : ''});\n}\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(t.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${t.description} (generated from the Lean model${t.page ? '; client only: an event handler runs the program' : ''})`)},\n` +
			`\tkind: 'runtime',\n${t.page ? `\tmodes: ['client', 'hydrate'],\n` : ''}\n` +
			`\ttest({ ${t.page ? 'target, ' : ''}assert, logs${later ? ', flushSync' : ''}${errors ? ', level' : ''} }) {\n${t.page ? `\t\ttarget.querySelector('button').click();\n` : ''}${later ? `\t\tflushSync();\n\t\ttarget.querySelectorAll('button')[1].click();\n` : ''}\t\tcheck(assert, logs${errors ? ', level' : ''});\n\t}` +
			(t.page ? '' : `,\n\n\ttestServer({ assert, logs${errors ? ', level' : ''} }) {\n\t\tcheck(assert, logs${errors ? ', level' : ''});\n\t}`) +
			`\n});\n`
	);
});

const names = cases.map((t) => t.name);
if (new Set(names).size !== names.length) throw new Error('two cases have the same name');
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
	console.log(`${NAME}: ${names.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: names.length, results: answers.reduce((n, r) => n + r.log.length, 0) }));
}
