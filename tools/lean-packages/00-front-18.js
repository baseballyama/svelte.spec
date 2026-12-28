#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-18) for conformance.runtime.exports: the
 * behavior of the exports of the public modules in each runtime, from the Lean model of
 * SvelteElements/Pkg00Front18.lean and SvelteSSR/Pkg00Front18.lean.
 *
 * What the theorem says about each export is a list of requirement ids (`svelte-model
 * export-requirements`). Before it writes, the generator compares this list with
 * - the specification: every id is a requirement of it; and in a section from which an export takes a
 *   requirement, every other requirement belongs to an export too, or the section is in MIXED, or the
 *   requirement is in NOT_AN_EXPORT; and every requirement of any section that names an export belongs
 *   to an export too, or is in ONLY_NAMES with the reason;
 * - the map of the requirements (formal/reqmap): the theorems of each `Req` are those that the map gives for its id;
 * - the reference: in Node.js, with the conditions of each runtime, the value of every export is that of the declaration that the
 *   model links it to.
 * The requirements themselves are tested by the packages that prove them; the names and types of the
 * exports by 00-front-10. The tests of this package are those of the context functions during server
 * rendering, whose model is new (`svelte-model server-contexts`). A case is a program: statements
 * `x[d] = ...`, component instances and `render` calls, nested in any way. In a `tree` case the program
 * is the main component; in a `page` case the code of a module, outside of any component.
 *
 *   node tools/lean-packages/00-front-18.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-00-front-18';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const SRC = path.join(ROOT, 'node_modules/svelte/src');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const model = (/** @type {string} */ command, /** @type {any} */ input) => {
	const o = JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (o.error) throw new Error(o.error);
	return o;
};

// ---- the requirements of the exports are those of the clauses ---------------------------------------

/** @typedef {{ spec: string, name: string, type: string, ids: string[], module: string, local: string }} Export */
/** @type {{ client: Export[], server: Export[] }} */
const required = model('export-requirements', null);

/** Sections about another feature, from which an export takes single requirements. */
const MIXED = new Set([
	'sec-state-unsafe-mutation', 'sec-initializederiveddeclarator', 'sec-evaluatederived', 'sec-effects-requirements', 'sec-host-rune-runtime',
	'sec-props-conventions', 'sec-adddependency', 'sec-checkmutation', 'sec-reactivity-update-depth', 'sec-reactivity-error-requirements',
	'sec-runscriptsteps', 'sec-evaluatedeclarationtag', 'sec-bindthis', 'sec-event-delegation-requirements', 'sec-event-special-elements',
	'sec-outros-requirements', 'sec-instantiatecomponent', 'sec-svelte-head-server', 'sec-svelte-boundary-client-requirements',
	'sec-svelte-boundary-hydration', 'sec-hydration-repairs', 'sec-hydration-mismatch', 'sec-addcomponenteventlistener',
	'sec-custom-renderer-constructs', 'sec-renderer-crossings-requirements', 'sec-custom-renderer-foreign-snippets', 'sec-dispatchcomponentevent',
	'sec-conformance-profiles', 'sec-component-module-exports', 'sec-effect-ordering', 'sec-teardownvalue', 'sec-microtask-flush',
	'sec-reactivity-invariant-reruns', 'sec-reactivity-invariant-teardowns', 'sec-createifblock', 'sec-transition-deferred', 'sec-applyanimation',
	'sec-instantiatetitleelement', 'sec-custom-element-accessors', 'sec-custom-element-styles', 'sec-host-connected', 'sec-host-disconnected',
	'sec-createslotsnippet'
]);
/** Requirements of the clauses of the exports that are not about an export of a module. */
const NOT_AN_EXPORT = new Map([
	['api.misuse.new', 'constructs a component with new'],
	['legacy.api.v4.new', 'constructs a component with new'],
	['legacy.api.v4.accessors', 'accessors of a component'],
	['legacy.api.v4.server-render', 'the static method render of a component'],
	['renderer.mount.class-component-new', 'constructs a component with new'],
	['renderer.mount.class-component-new-dom-target', 'constructs a component with new'],
	['renderer.ce.crossing', 'a custom element']
]);

/** Requirements that name an export, but do not say what it does. */
const ONLY_NAMES = new Map([
	['conformance.runtime.client', 'the whole client semantics; the requirements about mount are listed one by one'],
	['conformance.profile.hydration', 'the whole hydration semantics; the requirements about hydrate are listed one by one'],
	['source.import.before-after-update', 'an early error for the import'],
	['options.compile.removed-warning', 'the compile option hydratable'],
	['effect.teardown.values', 'flushSync as a cause of a flush; reactivity.effect.teardown-previous-values is listed'],
	['reactivity.effect.no-dependencies', 'flushSync as a cause of a flush'],
	['reactivity.effect.paused-not-run', 'flushSync as a cause of a flush'],
	['ce.attr.change', 'flushSync as a cause of a flush'],
	['async.warn.reactivity-loss', 'a warning for reads outside of untrack'],
	['async.warn.reactivity-loss-for-await', 'a warning for reads outside of untrack'],
	['svelte-boundary.catch.update', 'an exception after mount'],
	['svelte-boundary.onerror-throws', 'unmount as a cause of a destruction'],
	['ssr.output.head-empty', 'the server output; hydratable is one of its sources'],
	['ssr.output.markers', 'the server output; hydratable is one of its sources'],
	['hydrate.attribute.repair', 'compared with mount'],
	['ce.lifecycle.creation-error', 'compared with mount'],
	['legacy.state.classification', 'an assignment that causes no callback']
]);
/** The exports whose name is no other word of the document in code font. */
const DISTINCT = `mount unmount hydrate flushSync settled untrack onMount onDestroy getContext setContext hasContext getAllContexts createContext
	createRawSnippet getAbortSignal createEventDispatcher beforeUpdate afterUpdate fork hydratable asClassComponent createClassComponent createBubbler
	createRenderer fromStore toStore SvelteMap SvelteSet SvelteDate SvelteURL SvelteURLSearchParams MediaQuery createSubscriber Spring Tween tweened
	prefersReducedMotion crossfade createAttachmentKey fromAction`.split(/\s+/);
/** Such a name, alone or called, or a call of `render` or `tick`, in code font. */
const NAMED = new RegExp(`\`(?:new |await )?(?:(?:${DISTINCT.join('|')})(?:\\([^\`]*)?|(?:render|tick)\\([^\`]*)\``);

/** The section of every requirement. @type {Map<string, string>} */
const sections = new Map();
/** The requirements that name an export. @type {Set<string>} */
const naming = new Set();
for (const file of fs.readdirSync(path.join(ROOT, 'spec'), { recursive: true, encoding: 'utf8' }).filter((f) => f.endsWith('.md'))) {
	let section = file;
	for (const line of fs.readFileSync(path.join(ROOT, 'spec', file), 'utf8').split('\n')) {
		section = /^(?:#+ .*\{#|id: )(sec-[\w-]+)/.exec(line)?.[1] ?? section;
		const id = /^\s*(?:[-*]|\d+\.) \[\[req:([^\]]+)\]\]/.exec(line)?.[1];
		if (id) sections.set(id, section);
		if (id && NAMED.test(line)) naming.add(id);
	}
}
{
	const used = new Set([...required.client, ...required.server].flatMap((e) => e.ids));
	const problems = [...used].filter((id) => !sections.has(id)).map((id) => `${id} is not a requirement of the specification`);
	const clauses = new Set([...used].map((id) => sections.get(id)));
	for (const [id, section] of sections) {
		if (clauses.has(section) && !used.has(id) && !MIXED.has(section) && !NOT_AN_EXPORT.has(id)) problems.push(`${id} (${section}) belongs to no export`);
	}
	for (const id of naming) {
		// conformance.runtime.exports itself and the presence of the exports (00-front-10)
		if (!used.has(id) && !NOT_AN_EXPORT.has(id) && !ONLY_NAMES.has(id) && !id.startsWith('conformance.runtime.exports')) problems.push(`${id} names an export, and belongs to none`);
	}
	for (const id of ONLY_NAMES.keys()) if (used.has(id) || !naming.has(id)) problems.push(`${id} should not be in ONLY_NAMES`);

	// the `Req` values: `exports_behave` says of each id that a `Req` with this id holds, so what it states is what the `Req` has
	const LEAN = path.resolve(path.dirname(BIN), '../../../SvelteElements');
	/** @type {Map<string, string[]>} */
	const stated = new Map();
	for (const file of fs.readdirSync(LEAN).filter((f) => /^Pkg00Front18Reqs[A-Z]\.lean$/.test(f))) {
		for (const m of fs.readFileSync(path.join(LEAN, file), 'utf8').matchAll(/ : Req := \.of "([^"]+)"([^]*?)(?=\n\n|$)/g)) {
			stated.set(m[1], [...(stated.get(m[1]) ?? []), [...m[2].matchAll(/@([\w.']+)/g)].map((t) => t[1]).sort().join(' ')]);
		}
	}
	/** @type {Map<string, string>} */
	const proved = new Map();
	const MAP = path.join(ROOT, 'formal/reqmap');
	for (const file of fs.readdirSync(MAP).filter((f) => f.endsWith('.json'))) {
		for (const [id, e] of Object.entries(JSON.parse(fs.readFileSync(path.join(MAP, file), 'utf8')))) if (e.kind === 'proved') proved.set(id, [...e.theorems].sort().join(' '));
	}
	for (const id of used) {
		const theorems = proved.get(id);
		if (theorems === undefined) problems.push(`${id} is not proved in formal/reqmap`);
		// a second Req with the same id is that of the server runtime
		else if (!stated.get(id)?.includes(theorems)) problems.push(`${id}: no Req in Pkg00Front18Reqs*.lean has exactly the theorems of formal/reqmap`);
	}
	if (problems.length) throw new Error(problems.join('\n'));
}

// ---- the bindings are those of the reference -----------------------------------------------------------

// The condition `browser` needs window.matchMedia (svelte/motion creates a MediaQuery).
const PROBE = `globalThis.window = globalThis;
globalThis.matchMedia = (media) => Object.assign(new EventTarget(), { media, matches: false });
const out = [];
for (const [spec, name, file, local] of JSON.parse(process.argv[1])) {
	const value = (await import(spec))[name];
	const module = await import(file);
	// a declaration that its module exports under other names only (noop of svelte/legacy) is known by its name
	if (value === undefined || (local in module ? value !== module[local] : value.name !== local)) out.push(name + ' of ' + spec + ' is not ' + local + ' of ' + file);
}
console.log(JSON.stringify(out));`;
for (const [side, flags] of /** @type {const} */ ([['client', ['--conditions', 'browser']], ['server', []]])) {
	const list = required[side].map((e) => [e.spec, e.name, `file://${path.join(SRC, e.module)}`, e.local]);
	const wrong = JSON.parse(execFileSync(process.execPath, [...flags, '--input-type=module', '-e', PROBE, JSON.stringify(list)], { cwd: ROOT, encoding: 'utf8' }));
	if (wrong.length) throw new Error(`${side}: ${wrong.join('\n')}`);
}

// ---- programs ------------------------------------------------------------------------------------

/** An operand: the JSON of the model and its JavaScript. @typedef {{ json: any, js: string }} Arg */
/** The right side of a statement. @typedef {{ json: any, js: string, uses: string[] }} Op */
/** @typedef {{ op: Op, d: number } | { comp: Node[] } | { render: Array<[Arg, Arg]> | null, body: Node[] }} Node */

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
/** A call `render(C, { context }).body`. @param {Array<[Arg, Arg]> | null} opt @param {Node} root @returns {Node} */
const render = (opt, root) => ({ render: opt, body: [root] });

/** The functions of the context x[i]: `get`, `set` and `has` in x[i + 1], x[i + 2] and x[i + 3]. @param {number} i */
const context = (i) => [st(i, O.create()), st(i + 1, O.elem(x(i), 0)), st(i + 2, O.elem(x(i), 1)), st(i + 3, O.elem(x(i), 2))];

/** @typedef {{ name: string, spec: string[], description: string, tree?: Node[], page?: Node[] }} Case */

const [a, b, c, one, two, three] = [str('a'), str('b'), str('c'), num(1), num(2), num(3)];
const reads = (/** @type {Arg} */ k) => [log(O.get(k)), log(O.has(k))];
const E = 'conformance.runtime.exports';

/** @type {Case[]} */
const cases = [
	{
		name: 'server-reads',
		spec: [E, 'context.get', 'context.get.missing', 'context.get.nearest', 'context.has', 'context.set.own-component'],
		description: 'During server rendering getContext gives the value of the nearest component that has set the key, and undefined when none has; hasContext is true exactly if one has, also for the value undefined; a component sees its own value only after its setContext call',
		tree: [
			log(O.set(a, one)),
			log(O.set(b, L.undef)),
			comp(...reads(a), log(O.set(a, two)), ...reads(a), comp(...reads(a), ...reads(b), ...reads(c), comp(log(O.set(a, three)), comp(...reads(a)))), comp(...reads(a))),
			comp(...reads(a), log(O.set(c, L.null)), comp(...reads(c)))
		]
	},
	{
		name: 'server-key',
		spec: [E, 'context.key', 'context.set.returns', 'context.all'],
		description: 'During server rendering keys are compared with SameValueZero, setContext returns its second argument, and setting a key again keeps its place among the entries',
		tree: [
			st(0, O.object()),
			...[L.negZero, L.nan, one, str('1'), L.undef, L.null, L.sym, x(0), L.big].map((k, i) => log(O.set(k, num(i)))),
			comp(...[L.zero, L.nan, str('1'), L.sym, L.sym2, x(0), L.false].flatMap(reads), log(O.set(L.zero, L.nan)), log(O.set(str(''), L.negZero)), log(O.all())),
			comp(st(1, O.object()), ...reads(x(1)), log(O.all()))
		]
	},
	{
		name: 'server-siblings',
		spec: [E, 'context.set.no-effect-on-ancestors', 'context.parent.render-tree', 'context.all'],
		description: 'During server rendering the context that a component sets is visible below it and not in its siblings and their descendants, and getAllContexts gives the inherited entries first',
		tree: [
			log(O.set(c, one)),
			comp(log(O.set(a, one)), log(O.set(b, one)), log(O.all()), comp(log(O.set(b, two)), log(O.set(c, two)), log(O.all()))),
			comp(log(O.all()), comp(log(O.set(b, three)), log(O.all()))),
			comp(log(O.all()))
		]
	},
	{
		name: 'server-render-in-component',
		spec: [E, 'context.parent.render-tree', 'context.set.no-effect-on-ancestors', 'api.render.context', 'context.create.missing'],
		description: 'A render call in a component starts from the context option alone, or from no entries, and not from the context of the component; afterwards the component reads its own context, without what the tree has set',
		tree: [
			...context(0),
			log(O.set(a, one)),
			log(O.call(x(2), one)),
			render(null, comp(...reads(a), log(O.call(x(3))), log(O.call(x(1))), log(O.set(a, two)), log(O.set(b, two)), comp(log(O.all())))),
			log(O.all()),
			render([[c, three], [a, L.undef], [c, two]], comp(log(O.all()), log(O.call(x(2), two)), comp(...reads(a), log(O.call(x(1)))), comp(log(O.set(a, two)), render([], comp(log(O.all()))), log(O.get(a))))),
			...reads(b),
			comp(...reads(a), log(O.call(x(1))), ...reads(c))
		]
	},
	{
		name: 'server-outside',
		spec: [E, 'context.outside', 'context.create.get', 'context.create.set', 'context.create.has'],
		description: 'In the server runtime the context functions and those of createContext throw lifecycle_outside_component outside of a component, before, between and after render calls',
		page: [
			...context(0),
			...[O.get(a), O.has(a), O.set(a, one), O.all(), O.call(x(1)), O.call(x(2), one), O.call(x(3))].map(log),
			render(null, comp(...[O.set(a, one), O.get(a), O.call(x(2), one), O.call(x(1)), O.call(x(3))].map(log))),
			...[O.get(a), O.call(x(1)), O.call(x(3)), O.all()].map(log),
			render([[b, one]], comp(...[O.get(a), O.call(x(3)), O.call(x(1)), O.all()].map(log))),
			log(O.has(b))
		]
	},
	{
		name: 'server-create',
		spec: [E, 'context.create', 'context.create.key', 'context.create.get', 'context.create.set', 'context.create.has', 'context.create.missing'],
		description: 'createContext in the server runtime returns an Array of three functions with a key of its own; get gives the value of the nearest component that called set and throws missing_context when there is none, set returns its argument, has is true for undefined; with the key the three functions are getContext, setContext and hasContext',
		tree: [
			...context(0),
			...context(4),
			log(O.elem(x(0), 3)),
			log(O.call(x(1))),
			log(O.call(x(3))),
			comp(
				log(O.call(x(2), L.undef)),
				st(8, O.keyAt(0)),
				...reads(x(8)),
				comp(log(O.call(x(1))), log(O.call(x(3))), log(O.call(x(5))), log(O.call(x(7))), log(O.set(x(8), str('by setContext'))), log(O.call(x(1))), comp(log(O.call(x(2), two)), log(O.call(x(1))))),
				comp(log(O.call(x(1))), log(O.call(x(6), three)), log(O.all()))
			),
			comp(log(O.call(x(3))), log(O.call(x(1))))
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
			() => log(O.call(x(pick([2, 6])), value())),
			() => log(O.call(x(pick([3, 7])))),
			() => st(free(), pick([O.object(), O.keyAt(below(3)), O.valAt(below(3)), O.elem(x(free()), below(3))]))
		])();
	/** @param {number} n @param {number} depth @returns {Node[]} */
	const code = (n, depth) => Array.from({ length: n }, () => (depth > 0 && below(4) === 0 ? tree(depth - 1) : statement()));
	/** @param {number} depth @returns {Node} */
	const instance = (depth) => comp(...code(1 + below(3), depth), ...Array.from({ length: depth > 0 ? below(3) : 0 }, () => instance(depth - 1)));
	/** @param {number} depth @returns {Node} */
	const tree = (depth) => render(below(3) ? null : [[key(), value()], [key(), value()]], instance(depth));
	const start = [...context(0), ...context(4)];
	return page ? [...start, ...Array.from({ length: 4 }, () => pick([statement, () => tree(2), () => tree(2)])())] : [...start, ...code(3, 1), instance(3), instance(2)];
}

for (let i = 0; i < 2; i++) {
	cases.push({ name: `random-tree-${i}`, spec: [E], description: 'A random tree of components that set and read context, and call render, during server rendering', tree: randomProgram(200 + i, false) });
	cases.push({ name: `random-page-${i}`, spec: [E], description: 'Random trees that code outside of a component renders, with context options', page: randomProgram(300 + i, true) });
}

// ---- the model -----------------------------------------------------------------------------------

/** @param {Node} n @returns {any} */
function json(n) {
	if ('op' in n) return { op: { d: n.d, o: n.op.json } };
	if ('comp' in n) return { comp: { body: n.comp.map(json) } };
	return { render: { opt: n.render && n.render.map(([k, v]) => [k.json, v.json]), body: n.body.map(json) } };
}
const inputs = cases.map((t) => (t.page ?? [render(null, comp(...(t.tree ?? [])))]).map(json));
/** @type {Array<{ log: any[], heap: string[] }>} */
const answers = model('server-contexts', inputs);

/** What the helper `run` logs for the results of a program: objects are numbered as they appear. @param {{ log: any[], heap: string[] }} answer */
function expected({ log, heap }) {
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
	return log.map((o) => ('err' in o ? `throws ${o.err}` : 'map' in o ? `Map {${o.map.map((/** @type {any[]} */ [k, v]) => `${show(k)} => ${show(v)}`).join(', ')}}` : show(o.val)));
}

// ---- the files -----------------------------------------------------------------------------------

const HEADER = `Generated by tools/lean-packages/00-front-18.js from the Lean model\n// (formal/lean/SvelteSSR/Pkg00Front18.lean, Annex D). Do not edit: regenerate.\n`;

const RUN = `/** The variables of the program. */
export const x = [];
/** The numbers of the objects, in the order in which they are logged. */
let ids = new Map();

export function reset() {
	x.length = 0;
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
	const results = expected(answers[i]);
	/** The statements in the order of their execution. @type {string[]} */
	const labels = [];
	let components = 0;

	/** @param {Node[]} nodes @param {string} who @param {Set<string>} uses @param {Set<string>} imports @returns {string[]} */
	const code = (nodes, who, uses, imports) =>
		nodes.map((n) => {
			if ('op' in n) {
				n.op.uses.forEach((u) => uses.add(u));
				labels.push(`${who}: x[${n.d}] = ${n.op.js}`);
				return `run(${n.d}, () => ${n.op.js === '{}' ? '({})' : n.op.js});`;
			}
			if ('comp' in n) throw new Error('a component between statements');
			const [root] = n.body;
			if (!('comp' in root)) throw new Error('a tree without a component');
			const name = component(root.comp);
			imports.add(name);
			// the reference renders when the result is read
			return `render(${name}${n.render ? `, { context: new Map([${n.render.map(([k, v]) => `[${k.js}, ${v.js}]`).join(', ')}]) }` : ''}).body;`;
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
		const lines = [...head(script, uses, imports, main ? ['reset'] : []), '', ...(main ? ['reset();'] : []), ...script];
		files.set(`${t.name}/${name}.svelte`, `<script>\n${lines.map((l) => (l ? `\t${l}\n` : '\n')).join('')}</script>\n${children.length ? `\n${children.map((c) => `<${c} />\n`).join('')}` : ''}`);
		return name;
	}

	/** @param {string[]} lines @param {Set<string>} uses @param {Set<string>} imports @param {string[]} helpers */
	function head(lines, uses, imports, helpers) {
		const text = lines.join('\n');
		const names = [...helpers, ...(/\brun\(/.test(text) ? ['run'] : []), ...(/\bx\[/.test(text) ? ['x'] : [])];
		return [
			...(uses.size ? [`import { ${[...uses].sort().join(', ')} } from 'svelte';`] : []),
			...(/\brender\(/.test(text) ? [`import { render } from 'svelte/server';`] : []),
			...(names.length ? [`import { ${names.join(', ')} } from './run.js';`] : []),
			...[...imports].map((c) => `import ${c} from './${c}.svelte';`)
		];
	}

	if (t.tree) component(t.tree, 'main');
	else {
		/** @type {Set<string>} */
		const uses = new Set();
		/** @type {Set<string>} */
		const imports = new Set();
		const lines = code(t.page ?? [], 'module', uses, imports);
		files.set(`${t.name}/main.svelte.js`, `// ${HEADER}${[...head(lines, uses, imports, ['reset']), '', 'export function go() {', '\treset();', ...lines.map((l) => `\t${l}`), '}', ''].join('\n')}`);
	}
	if (labels.length !== results.length) throw new Error(`${t.name}: ${labels.length} statements, ${results.length} results`);
	files.set(`${t.name}/run.js`, `// ${HEADER}\n${RUN}`);
	files.set(
		`${t.name}/test.js`,
		`// ${HEADER}import { defineTest } from '#harness';\n\n` +
			`/** The statements in the order of their execution, and what they log. */\nconst expected = [\n${labels.map((l, j) => `\t${JSON.stringify([l, results[j]])}`).join(',\n')}\n];\n\n` +
			`// below the reference level, only that an error is thrown\n` +
			`const relax = (level, s) => (level === 'reference' ? s : s.replace(/^throws .*/, 'throws'));\n\n` +
			`export default defineTest({\n\tspec: ${JSON.stringify(t.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${t.description} (generated from the Lean model)`)},\n` +
			`\tkind: 'runtime',\n\tmodes: ['server'],\n\n` +
			`\ttestServer({ assert, logs, level${t.page ? ', module' : ''} }) {\n${t.page ? '\t\tmodule.go();\n' : ''}` +
			`\t\tassert.deepEqual(\n\t\t\tlogs.map((s, i) => [expected[i]?.[0], relax(level, s)]),\n\t\t\texpected.map(([code, s]) => [code, relax(level, s)])\n\t\t);\n\t}\n});\n`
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
