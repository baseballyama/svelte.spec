#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-06) for assignments to store subscriptions
 * (sec-store-subscription-assignment), reassigned store names in legacy mode and store subscriptions during server
 * rendering from the Lean model of SvelteStdlib/Pkg03Scoping06*.lean: the command `svelte-model store-assignments`,
 * which runs `runProg` and `eval`, the functions that the theorems are about.
 *
 * The code of a case is written once, as an expression of the model (the syntax is described in
 * SvelteStdlib/Pkg03Scoping06Command.lean); `source` prints it as JavaScript for the component. The first list of
 * operations is the creation of the component, and each following one a click of a button or an input event, with a
 * flush. After each the test compares, in order, the calls of `subscribe`, of unsubscribers and of `set`, and the
 * values and errors that the component logs.
 *
 * No test is generated for a result that the specification leaves open (whether `set` is called when a logical
 * assignment operator short-circuits, whether an assignment of a store name unsubscribes at once), nor for one that
 * depends on the corrections of StoreGet: the generator runs the model with each choice and fails if the results
 * differ. The defects of svelte 5.59.2 in Annex F are not generated either: update expressions on values that are no
 * Numbers, and store subscriptions in the head of a `for` statement. No test logs the value of an assignment to a
 * context binding of an each block or to a member of one: svelte 5.59.2 evaluates it to `undefined`.
 *
 *   node tools/lean-packages/03-scoping-06.js [--check]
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
const NAME = '90-formal-pkg-03-scoping-06';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- the syntax of the model ----------------------------------------------------------------------

const undef = { undef: true };
const obj = (/** @type {number} */ n) => ({ obj: n });
const store = (/** @type {number} */ n) => ({ store: n });
const big = (/** @type {number} */ n) => ({ big: n });
/** The store subscriptions `$a`, `$b`, `$c`. */
const $a = { sub: 0 };
const $b = { sub: 1 };
const $c = { sub: 2 };
const lit = (/** @type {any} */ v) => ['lit', v];
const get = (/** @type {any} */ root, /** @type {string[]} */ ...keys) => keys.reduce((e, k) => ['mem', e, k], ['get', root]);
const say = (/** @type {any} */ e) => ['say', e];
const seq = (/** @type {any[]} */ ...es) => ['seq', ...es];
/** `root.path op value`; a value that is no expression is a literal. */
const assign = (/** @type {any} */ root, /** @type {string[]} */ keys, /** @type {string} */ op, /** @type {any} */ e) => ['assign', op, root, keys, e];
const update = (/** @type {'++' | '--'} */ op, /** @type {boolean} */ pre, /** @type {any} */ root, /** @type {string[]} */ ...keys) => ['update', op, pre, root, keys];
const to = (/** @type {any} */ root, /** @type {string[]} */ ...keys) => ({ to: [root, keys] });
const dflt = (/** @type {any} */ p, /** @type {any} */ e) => ({ default: [p, e] });
const destr = (/** @type {any} */ p, /** @type {any} */ e) => ['destr', p, e];
const run = (/** @type {any} */ e) => [{ run: e }, 'flush'];

/**
 * The names of the identifiers in the component.
 * @typedef {{ sub?: string[], loc?: string[], sig?: string[], item?: string[], prop?: string[] }} Names
 */

const key = (/** @type {string} */ k) => (/^\d+$/.test(k) ? `[${k}]` : `.${k}`);

function value(/** @type {any} */ v) {
	if (v === null || typeof v !== 'object') return typeof v === 'string' ? `'${v}'` : String(v);
	if (v.undef) return 'undefined';
	if (v.nan) return 'NaN';
	if (v.negz) return '-0';
	if ('big' in v) return `${v.big}n`;
	if ('obj' in v) return `objects[${v.obj}]`;
	return `stores[${v.store}]`;
}

function target(/** @type {any} */ root, /** @type {string[]} */ keys, /** @type {Names} */ names) {
	const [kind, n] = Object.entries(root)[0];
	const name = kind === 'sub' ? `$${names.sub?.[n]}` : kind === 'name' ? names.sub?.[n] : /** @type {any} */ (names)[kind]?.[n];
	if (!name || name === '$undefined') throw new Error(`no name for ${JSON.stringify(root)}`);
	return name + keys.map(key).join('');
}

function pattern(/** @type {any} */ p, /** @type {Names} */ names) {
	const rest = (/** @type {any} */ x) => `...${pattern(x.rest, names)}`;
	if (p.to) return target(p.to[0], p.to[1], names);
	if (p.default) return `${pattern(p.default[0], names)} = ${source(p.default[1], names)}`;
	if (p.arr) return `[${p.arr.map((/** @type {any} */ x) => (x === null ? '' : x.rest ? rest(x) : pattern(x, names))).join(', ')}]`;
	return `{ ${p.obj.map((/** @type {any} */ x) => (x.rest ? rest(x) : `${x[0]}: ${pattern(x[1], names)}`)).join(', ')} }`;
}

/** The JavaScript expression of an expression of the model. */
function source(/** @type {any} */ e, /** @type {Names} */ names) {
	const s = (/** @type {any} */ x) => source(x, names);
	switch (e[0]) {
		case 'lit':
			return value(e[1]);
		case 'get':
			return target(e[1], [], names);
		case 'mem':
			return s(e[1]) + key(e[2]);
		case 'assign':
			return `(${target(e[2], e[3], names)} ${e[1]} ${s(e[4])})`;
		case 'update':
			return e[2] ? `${e[1]}${target(e[3], e[4], names)}` : `${target(e[3], e[4], names)}${e[1]}`;
		case 'destr':
			return `(${pattern(e[1], names)} = ${s(e[2])})`;
		case 'seq':
			return `(${e.slice(1).map(s).join(', ')})`;
		case 'say':
			return `say(() => ${s(e[1])})`;
		case 'set':
			return `stores[${e[1]}].set(${s(e[2])})`;
		default:
			throw new Error(`no source for ${e[0]}`);
	}
}

/** The statements of an expression. */
const statements = (/** @type {any} */ e, /** @type {Names} */ names) => (e[0] === 'seq' ? e.slice(1) : [e]).map((/** @type {any} */ x) => `${source(x, names)};`);

// ---- cases ----------------------------------------------------------------------------------------

/**
 * `code`: the script (`script`), the effects (`effects`) and the event handlers (`clicks`) of the main component.
 * @typedef {{
 *   name: string, spec: string[], description: string, runes?: boolean, server?: boolean, html?: string,
 *   stores: any[], objects?: any[], program: any, steps?: ('click' | { input: string })[], files: Record<string, string>
 * }} Case
 */

/** @type {Case[]} */
const cases = [];

const lines = (/** @type {string[]} */ ls, indent = '\t') => ls.map((l) => (l ? indent + l : l)).join('\n');
const button = (/** @type {any} */ e, /** @type {Names} */ names, legacy = false) =>
	`<button ${legacy ? 'on:click' : 'onclick'}={() => { ${statements(e, names).join(' ')} }}></button>`;

/**
 * A component whose store subscriptions belong to the stores 0, 1, ..., with a script, effects and one button for each
 * handler.
 * @param {Omit<Case, 'program' | 'files' | 'steps'> & { script?: any, effects?: any[], clicks: any[], signals?: any[], locals?: any[], names?: Names }} c
 */
function simple(c) {
	const { script, effects = [], clicks, signals, locals, names: more, ...rest } = c;
	/** @type {Names} */
	const names = { sub: c.stores.map((_, i) => 'abc'[i]), ...more };
	const subs = c.stores.map((_, i) => ({ ref: store(i) }));
	cases.push({
		...rest,
		program: {
			subs,
			signals,
			locals,
			effects,
			ops: [[...(script ? [{ run: script }] : []), ...effects.map((_, i) => ({ mount: i })), 'flush'], ...clicks.map(run)]
		},
		steps: clicks.map(() => 'click'),
		files: {
			'main.svelte': `<script>
	import { say, stores, objects } from './data.js';
	const [${names.sub?.join(', ')}] = stores;
${lines([
	...(names.sig ?? []).map((n, i) => `let ${n} = $state.raw(${value(signals?.[i])});`),
	...(names.loc ?? []).map((n, i) => `let ${n} = ${value(locals?.[i])};`),
	...(script ? statements(script, names) : []),
	...effects.flatMap((e) => ['$effect(() => {', ...statements(e, names).map((/** @type {string} */ l) => `\t${l}`), '});'])
])}
</script>

${clicks.map((e) => button(e, names)).join('\n')}
`
		}
	});
}

const numbers = [{ init: 1 }];
const writables = (/** @type {any[]} */ ...init) => init.map((v) => ({ init: v, writable: true }));

simple({
	name: 'assign',
	spec: ['store.sub.assign'],
	description: 'An assignment calls set once with the value of the right-hand side, after its evaluation, and evaluates to it; if the right-hand side throws, set is not called',
	stores: [...writables(1), { init: 2 }],
	objects: [{ object: [['x', 1]] }],
	script: seq(say(assign($a, [], '=', lit(2))), say(get($a))),
	clicks: [
		seq(...['text', null, undef, true, big(3), obj(0), { nan: true }].map((v) => say(assign($a, [], '=', lit(v)))), say(get($a))),
		seq(say(assign($a, [], '=', assign($b, [], '=', lit(5)))), say(assign($b, [], '=', seq(assign($a, [], '=', lit(6)), get($a)))), say(get($b))),
		seq(say(assign($a, [], '=', ['mem', ['mem', lit(obj(0)), 'y'], 'z'])), say(get($a)))
	]
});

simple({
	name: 'compound',
	spec: ['store.sub.compound'],
	description: 'A compound assignment applies the operator to the value that the store had before the right-hand side ran, calls set with the result and evaluates to it; if the operator throws, set is not called',
	stores: writables(5, 'x', big(2)),
	clicks: [
		seq(say(assign($a, [], '+=', lit(2))), say(assign($a, [], '-=', lit(10))), say(assign($a, [], '*=', lit(-4))), say(get($a))),
		seq(say(assign($a, [], '+=', assign($a, [], '=', lit(100)))), say(assign($a, [], '*=', seq(assign($b, [], '=', lit('y')), lit(2))))),
		seq(say(assign($b, [], '+=', lit(1))), say(assign($a, [], '+=', lit('1'))), say(assign($b, [], '-=', lit(1)))),
		seq(say(assign($c, [], '*=', lit(big(4)))), say(assign($c, [], '+=', lit(1))), say(get($c)))
	]
});

simple({
	name: 'logical',
	spec: ['store.sub.compound'],
	description: 'A logical assignment that does not short-circuit calls set with the value of the right-hand side; one that does evaluates to the current value, without running the right-hand side',
	stores: [...writables(0, 1), { init: undef, writable: true }].map((s) => ({ ...s, quiet: true })).with(0, { init: 0 }),
	clicks: [
		seq(say(assign($a, [], '||=', lit(7))), say(assign($a, [], '&&=', lit(null))), say(assign($a, [], '??=', lit(0))), say(get($a))),
		seq(say(assign($b, [], '||=', seq(say(lit('not run')), lit(8)))), say(assign($b, [], '??=', seq(say(lit('not run')), lit(8)))), say(get($b))),
		seq(say(assign($c, [], '&&=', seq(say(lit('not run')), lit(8)))), say(get($c)), say(assign($c, [], '??=', lit(0))), say(assign($c, [], '??=', lit(4))), say(assign($c, [], '&&=', lit(4))), say(get($c)))
	]
});

simple({
	name: 'update',
	spec: ['store.sub.update-expression'],
	description: 'An update expression calls set with the number plus or minus 1; the postfix forms evaluate to the old value, the prefix forms to the new one',
	stores: numbers,
	clicks: [
		seq(...[true, false].flatMap((pre) => [say(update('++', pre, $a)), say(update('--', pre, $a))]), say(get($a))),
		seq(...[{ nan: true }, { negz: true }].flatMap((v) => [assign($a, [], '=', lit(v)), say(update('++', false, $a)), say(update('--', true, $a))])),
		seq(...[null, true, undef].flatMap((v) => [assign($a, [], '=', lit(v)), say(update('--', true, $a))]))
	]
});

const NESTED = [{ object: [['x', 1], ['o', obj(1)], ['l', obj(2)]] }, { object: [['y', 2]] }, { array: [3, 4] }];
simple({
	name: 'mutate',
	spec: ['store.sub.mutate'],
	description: 'An assignment to a member expression rooted at $a writes the property, then calls set once with the same object, and evaluates to its own value; an effect that reads $a runs again',
	stores: writables(obj(0)),
	objects: NESTED,
	effects: [say(get($a))],
	clicks: [
		seq(say(assign($a, ['x'], '=', lit(5))), say(get($a))),
		seq(say(assign($a, ['o', 'y'], '+=', get($a, 'x'))), say(update('--', false, $a, 'l', '1')), say(update('++', true, $a, 'x'))),
		seq(say(assign($a, ['o', 'z'], '??=', lit('new'))), say(assign($a, ['l', '0'], '&&=', lit(null)))),
		seq(say(assign($a, ['missing', 'y'], '=', lit(1))), say(assign($a, ['x', 'y'], '=', lit(1))), say(get($a)))
	]
});

simple({
	name: 'mutate-untracked',
	spec: ['store.sub.mutate'],
	description: 'An effect that assigns a member of $a depends on what the right-hand side reads, not on the store',
	stores: writables(obj(0), 1),
	objects: [{ object: [['x', 0]] }, { object: [['x', 10]] }],
	effects: [seq(say(lit('effect')), assign($a, ['x'], '=', get($b)))],
	clicks: [seq(['set', 0, lit(obj(1))]), seq(['set', 1, lit(2)]), seq(say(get($a)))]
});

const PATTERNS = [
	{ array: [1, 2, 3, 4] },
	{ object: [['x', 5], ['y', obj(2)], ['z', 6]] },
	{ array: [undef, obj(3)] },
	{ object: [['p', 7]] },
	{ object: [['q', 0]] }
];
const t = { loc: 0 };
simple({
	name: 'pattern',
	spec: ['store.sub.assign-pattern'],
	description: 'A destructuring assignment calls set once for each store subscription among its targets, from left to right, with the values of ECMA-262, and evaluates to the right-hand side',
	stores: writables(0, 0, 0),
	objects: PATTERNS,
	names: { loc: ['t', 'other'] },
	locals: [undef, obj(4)],
	clicks: [
		seq(say(destr({ arr: [to($b), null, to($a), { rest: to($c) }] }, lit(obj(0)))), say(get($c))),
		seq(say(destr({ obj: [['x', to($c)], ['y', { arr: [dflt(to($a), lit('default')), { obj: [['p', to($b)]] }] }], { rest: to($a) }] }, lit(obj(1)))), say(get($a))),
		seq(destr({ arr: [to($a), dflt(to(t), get($a)), to({ loc: 1 }, 'q'), dflt(to($b), lit('unused'))] }, lit(obj(0))), say(get(t)), say(lit(obj(4)))),
		seq(destr({ obj: [['none', dflt(to($a), lit(8))], ['x', to($b)], ['none', dflt(to($c), seq(get($a)))]] }, lit(obj(1)))),
		seq(say(destr({ arr: [to($a)] }, lit(null))), say(destr({ obj: [['x', to($a)]] }, lit(undef))))
	]
});

// ---- each blocks ----

/** An each block over `$a` (or `coll`), whose contents contain the buttons of the iteration 1 (or an input element). */
function each(/** @type {{ name: string, description: string, runes: boolean, objects: any[], coll?: any, context: string, items: any[], names: string[], clicks?: any[], bind?: { item: any, keys: string[], values: string[] } }} */ c) {
	const names = { sub: ['a'], item: c.names };
	const legacy = !c.runes;
	const inputs = c.bind;
	const coll = c.coll ?? get($a);
	cases.push({
		name: c.name,
		spec: ['store.sub.each-item-mutation', ...(inputs ? ['store.sub.bind'] : [])],
		description: c.description,
		runes: c.runes,
		stores: writables(obj(0)),
		objects: c.objects,
		program: {
			subs: [{ ref: store(0) }],
			items: c.items.map((i) => ({ block: 0, key: '1', ...i })),
			effects: [['each', 0, coll], say(get($a))],
			ops: [
				[{ mount: 0 }, { mount: 1 }, 'flush'],
				...(c.clicks ?? []).map(run),
				...(inputs?.values ?? []).map((v) => [{ input: [inputs?.item, inputs?.keys, v] }, 'flush'])
			]
		},
		steps: [...(c.clicks ?? []).map(() => /** @type {const} */ ('click')), ...(inputs?.values ?? []).map((v) => ({ input: v }))],
		files: {
			'main.svelte': `<script>
	import { say, stores, objects } from './data.js';
	const [a] = stores;
</script>

{#each ${source(coll, names)} as ${c.context}, i}
	{#if i === 1}
${(c.clicks ?? []).map((e) => `		${button(e, names, legacy)}\n`).join('')}${inputs ? `		<input bind:value={${target(inputs.item, inputs.keys, names)}} />\n` : ''}	{/if}
{/each}
{say(() => $a)}
`
		}
	});
}

const ITEMS = [{ array: [obj(1), obj(2)] }, { object: [['n', 1]] }, { object: [['n', 2], ['o', obj(3)]] }, { object: [['m', 0]] }];
const item = { item: 0 };
each({
	name: 'each-member',
	description: 'A write to a member of a context binding of an each block over $a writes the item, then calls set once with the array; in runes mode, also for a destructured context, with every operator and with bind:',
	runes: true,
	objects: ITEMS,
	context: '{ n, o }',
	items: [{ path: ['o'] }],
	names: ['o'],
	clicks: [assign(item, ['m'], '=', lit(5)), seq(update('++', false, item, 'm'), assign(item, ['m'], '*=', lit(3)))],
	bind: { item, keys: ['m'], values: ['typed', 'again'] }
});
each({
	name: 'each-collection-member',
	description: 'When the collection expression is a member expression of $a, a write to a member of the context binding calls set once with the value of $a, not with the collection',
	runes: true,
	objects: [{ object: [['l', obj(1)]] }, { array: [obj(2), obj(3)] }, { object: [['m', 1]] }, { object: [['m', 2]] }],
	coll: get($a, 'l'),
	context: 'item',
	items: [{ path: [] }],
	names: ['item'],
	clicks: [assign(item, ['m'], '=', lit(5)), update('++', false, item, 'm')],
	bind: { item, keys: ['m'], values: ['typed'] }
});
each({
	name: 'each-legacy-collection-member',
	description: 'In legacy mode, an assignment of the context binding of an each block over a member of $a writes the element, then calls set once with the value of $a',
	runes: false,
	objects: [{ object: [['l', obj(1)]] }, { array: [1, 2] }],
	coll: get($a, 'l'),
	context: 'item',
	items: [{ path: [] }],
	names: ['item'],
	clicks: [assign(item, [], '=', lit('new')), assign(item, [], '+=', lit('er'))]
});
each({
	name: 'each-legacy',
	description: 'In legacy mode, an assignment of the context binding of an each block over $a writes the element of the array, then calls set once with the array',
	runes: false,
	objects: [{ array: [1, 2] }, { object: [['k', 1]] }],
	context: 'item',
	items: [{ path: [] }],
	names: ['item'],
	clicks: [assign(item, [], '=', lit('new')), assign(item, [], '+=', lit('er')), seq(assign(item, [], '=', lit(obj(1))), assign(item, ['k'], '=', lit(2)))]
});
each({
	name: 'each-legacy-pattern',
	description: 'In legacy mode, an assignment of a destructured context binding, by an operator or by bind:, writes the property of the element, then calls set once',
	runes: false,
	objects: [{ array: [obj(1), obj(2)] }, { object: [['n', 1]] }, { object: [['n', 2]] }],
	context: '{ n }',
	items: [{ path: ['n'] }],
	names: ['n'],
	clicks: [assign(item, [], '=', lit(3)), assign(item, [], '-=', lit(5))],
	bind: { item, keys: [], values: ['typed'] }
});

// ---- bind: ----

cases.push({
	name: 'bind-element',
	spec: ['store.sub.bind'],
	description: 'An input event on elements with bind:value={$a} and bind:value={$b.o.y} calls set once, with the value and with the mutated object',
	runes: true,
	stores: writables('first', obj(0)),
	objects: NESTED,
	program: {
		subs: [{ ref: store(0) }, { ref: store(1) }],
		effects: [say(get($a)), say(get($b, 'o', 'y'))],
		ops: [[{ run: say(seq(get($a), get($b), lit('script'))) }, { mount: 0 }, { mount: 1 }, 'flush'], [{ input: [$a, [], 'typed'] }, 'flush'], [{ input: [$b, ['o', 'y'], 'member'] }, 'flush'], [{ input: [$a, [], ''] }, 'flush']]
	},
	steps: [{ input: 'typed' }, { input: 'member', at: 1 }, { input: '' }].map((x) => /** @type {any} */ (x)),
	files: {
		'main.svelte': `<script>
	import { say, stores } from './data.js';
	const [a, b] = stores;
	say(() => ($a, $b, 'script'));
	$effect(() => {
		say(() => $a);
	});
	$effect(() => {
		say(() => $b.o.y);
	});
</script>

<input bind:value={$a} />
<input bind:value={$b.o.y} />
`
	}
});

/** A component with a child whose prop is bound to a place of the parent. */
function child(/** @type {{ name: string, spec: string[], description: string, stores: any[], objects: any[], signals?: any[], props: any[], bound: string[], effects: any[], clicks: any[], names: Names, decls?: string }} */ c) {
	const names = { ...c.names, prop: ['p', 'q', 'r'] };
	cases.push({
		name: c.name,
		spec: c.spec,
		description: c.description,
		runes: true,
		stores: c.stores,
		objects: c.objects,
		program: {
			subs: c.stores.map((_, i) => ({ ref: store(i) })),
			signals: c.signals,
			props: c.props,
			effects: c.effects,
			ops: [[{ run: seq(...c.effects) }, ...c.effects.map((_, i) => ({ mount: i })), 'flush'], ...c.clicks.map(run)]
		},
		steps: c.clicks.map(() => 'click'),
		files: {
			'main.svelte': `<script>
	import { say, stores, objects } from './data.js';
	import Child from './Child.svelte';
	const [${names.sub?.join(', ')}] = stores;
${lines([
	...(names.sig ?? []).map((n, i) => `let ${n} = $state.raw(${value(c.signals?.[i])});`),
	...statements(seq(...c.effects), names),
	...c.effects.flatMap((e) => ['$effect(() => {', ...statements(e, names).map((/** @type {string} */ l) => `\t${l}`), '});'])
])}
</script>

<Child ${c.bound.map((b, i) => `bind:${'pqr'[i]}={${b}}`).join(' ')} />
`,
			'Child.svelte': `<script>
	import { say, objects } from './data.js';
	let { ${c.bound.map((_, i) => `${'pqr'[i]} = $bindable()`).join(', ')} } = $props();
</script>

${c.clicks.map((e) => button(e, names)).join('\n')}
`
		}
	});
}

const p = { prop: 0 };
const q = { prop: 1 };
const r = { prop: 2 };
child({
	name: 'bind-component',
	spec: ['store.sub.bind'],
	description: 'An assignment in a child component to a prop that is bound to $a or to $b.x calls set of the store once, and evaluates to the value',
	stores: writables(1, obj(0)),
	objects: [{ object: [['x', 2]] }],
	props: [[$a, []], [$b, ['x']]],
	bound: ['$a', '$b.x'],
	names: { sub: ['a', 'b'] },
	effects: [say(get($a)), say(get($b))],
	clicks: [seq(say(assign(p, [], '=', lit(5))), say(get(p))), seq(say(assign(p, [], '+=', lit(1))), say(update('++', false, p))), seq(say(assign(q, [], '=', lit(7))), say(get(q)))]
});
child({
	name: 'bind-component-mutation',
	spec: ['store.sub.bind-component-mutation'],
	description: 'A write to a member of a prop that is bound to $a calls set once with the same object and updates the readers of $a; the same write to a prop that is bound to raw state or to the member $a.o updates nothing',
	stores: writables(obj(0)),
	objects: [...NESTED, { object: [['x', 1]] }],
	signals: [obj(3)],
	props: [[$a, []], [{ sig: 0 }, []], [$a, ['o']]],
	bound: ['$a', 'raw', '$a.o'],
	names: { sub: ['a'], sig: ['raw'] },
	effects: [say(get($a)), say(get({ sig: 0 }))],
	clicks: [
		seq(say(assign(p, ['x'], '=', lit(5)))),
		seq(say(update('++', false, p, 'o', 'y'))),
		seq(say(assign(p, ['l', '1'], '-=', lit(1))), say(get(p))),
		seq(say(assign(q, ['x'], '=', lit(9))), say(get(q))),
		seq(say(assign(r, ['y'], '=', lit(8))), say(get(r)))
	]
});

// ---- legacy mode ----

/** A component that reads `$a` in the template and assigns `a`; `decl` declares `a` in the script or in the module script. */
function reassigned(/** @type {{ name: string, description: string, legacy: boolean, modul?: boolean, clicks: any[] }} */ c) {
	const names = { sub: ['a'] };
	const decl = '\tlet a = stores[0];\n';
	const imports = "\timport { say, stores, objects } from './data.js';\n";
	const module = `<script module>\n${imports}${decl}</script>\n\n<script>\n${c.clicks.map((e, i) => `	function click${i}() {\n${lines(statements(e, names), '\t\t')}\n	}\n`).join('')}</script>`;
	const instance = `<script>\n${imports}${decl}${c.clicks.map((e, i) => `	function click${i}() {\n${lines(statements(e, names), '\t\t')}\n	}\n`).join('')}</script>`;
	cases.push({
		name: c.name,
		spec: ['store.sub.legacy-reassigned-let'],
		description: c.description,
		runes: !c.legacy,
		stores: [...writables(1, 2), { init: 3 }],
		objects: [{ object: [['next', store(1)]] }],
		program: {
			legacy: c.legacy,
			subs: [{}],
			decls: [{ kind: 'let', module: !!c.modul }],
			signals: [store(0)],
			locals: [store(0)],
			effects: [say(get($a))],
			ops: [[{ mount: 0 }, 'flush'], ...c.clicks.map(run)]
		},
		steps: c.clicks.map(() => 'click'),
		files: {
			'main.svelte': `${c.modul ? module : instance}

${c.clicks.map((_, i) => `<button ${c.legacy ? 'on:click' : 'onclick'}={click${i}}></button>`).join('\n')}
{say(() => $a)}
`
		}
	});
}

const name = { name: 0 };
reassigned({
	name: 'legacy-reassigned',
	description: 'In legacy mode, a let that is the store name of $a is reactive when it is reassigned, although the template references only $a: the previous store is unsubscribed, the new one is subscribed, and the reader runs again',
	legacy: true,
	clicks: [assign(name, [], '=', lit(store(1))), seq(['set', 0, lit(10)], ['set', 1, lit(20)]), assign(name, [], '=', lit(store(2))), assign(name, [], '=', lit(null))]
});
reassigned({
	name: 'legacy-reassigned-module',
	description: 'The same for a let of the module script that is reassigned by a destructuring assignment',
	legacy: true,
	modul: true,
	clicks: [destr({ obj: [['next', to(name)]] }, lit(obj(0))), ['set', 1, lit(20)]]
});
reassigned({
	name: 'runes-reassigned',
	description: 'In runes mode the reassignment of a let that is no state updates nothing; the next evaluation of $a subscribes to the new store',
	legacy: false,
	clicks: [assign(name, [], '=', lit(store(1))), say(get($a))]
});

// ---- server ----

cases.push({
	name: 'server',
	spec: ['store.sub.server', 'store.sub.assign', 'store.sub.compound', 'store.sub.update-expression', 'store.sub.mutate', 'store.sub.assign-pattern'],
	description: 'During server rendering each instance subscribes once to a store, every kind of assignment calls set, reads give the latest value, and the end of each component ends its subscriptions',
	server: true,
	stores: [...writables(1), { init: obj(0), ret: 'object' }, { init: 3 }],
	objects: [{ object: [['x', 1]] }, { array: [30, 40] }],
	program: {
		subs: [{ ref: store(0) }, { ref: store(1) }, { ref: store(2) }, { inst: 1, ref: store(0) }, { inst: 2, ref: store(0) }],
		ops: [
			[
				{
					run: [
						'comp',
						0,
						seq(
							say(get($a)),
							say(assign($a, [], '=', lit(5))),
							say(assign($a, [], '+=', lit(2))),
							say(update('++', false, $a)),
							say(assign($b, ['x'], '=', lit('w'))),
							say(get($b)),
							say(destr({ arr: [to($c), to($a)] }, lit(obj(1)))),
							say(get($a)),
							['comp', 1, seq(say(get({ sub: 3 })), say(get({ sub: 3 })))],
							['set', 0, lit(50)],
							say(get($a)),
							['comp', 2, seq(say(get({ sub: 4 })), say(get({ sub: 4 })))],
							say(get($c))
						)
					]
				}
			]
		]
	},
	files: {
		'main.svelte': `<script>
	import { say, stores, objects } from './data.js';
	import Child from './Child.svelte';
	const [a, b, c] = stores;
	say(() => $a);
	say(() => ($a = 5));
	say(() => ($a += 2));
	say(() => $a++);
	say(() => ($b.x = 'w'));
	say(() => $b);
	say(() => ([$c, $a] = objects[1]));
</script>

{say(() => $a)}
<Child />
{(stores[0].set(50), say(() => $a))}
<Child />
{say(() => $c)}
`,
		'Child.svelte': `<script>
	import { say, stores } from './data.js';
	const [a] = stores;
</script>

{say(() => $a)}{say(() => $a)}
`
	}
});

cases.push({
	name: 'server-store-change',
	spec: ['store.sub.server'],
	description: 'During server rendering a store subscription whose store name gets another store ends the previous subscription and subscribes to the new store; a value that is no store throws store_invalid_shape',
	server: true,
	stores: [{ init: 1 }, { init: undef, first: [1, 2] }, null],
	program: {
		subs: [{ ref: { sig: 0 } }, { ref: 5 }, { ref: store(2) }],
		signals: [store(0)],
		ops: [
			[
				{
					run: [
						'comp',
						0,
						seq(say(get($a)), assign(name, [], '=', lit(store(1))), say(get($a)), say(assign($a, [], '=', lit(3))), say(get($a)), say(get($b)), say(get($c)))
					]
				}
			]
		]
	},
	files: {
		'main.svelte': `<script>
	import { say, stores } from './data.js';
	let a = $state.raw(stores[0]);
	const b = 5;
	const c = stores[2];
	say(() => $a);
	a = stores[1];
</script>

{say(() => $a)}{say(() => ($a = 3))}{say(() => $a)}{say(() => $b)}{say(() => $c)}
`
	}
});

// ---- the data of a case ---------------------------------------------------------------------------

function data(/** @type {Case} */ c) {
	const usesWritable = c.stores.some((s) => s?.writable);
	const objects = (c.objects ?? []).map((/** @type {any} */ o) => (o.array ? '[]' : '{}'));
	const fill = (c.objects ?? []).flatMap((/** @type {any} */ o, /** @type {number} */ i) =>
		o.array ? [`objects[${i}].push(${o.array.map(value).join(', ')});`] : o.object.map((/** @type {any[]} */ [k, v]) => `objects[${i}].${k} = ${value(v)};`)
	);
	const stores = c.stores.map((s, i) => {
		if (s === null) return '{ subscribe: 1 }';
		if (s.writable) return `logged(${i}, writable(${value(s.init)})${s.quiet ? ', () => {}' : ''})`;
		const opts = [...(s.first ? [`first: [${s.first.map(value).join(', ')}]`] : []), ...(s.ret ? [`returns: '${s.ret}'`] : [])];
		return `logged(${i}, custom(${value(s.init)}${opts.length ? `, { ${opts.join(', ')} }` : ''}))`;
	});
	const usesCustom = stores.some((s) => s.includes('custom('));
	return `${usesWritable ? "import { writable } from 'svelte/store';\n\n" : ''}/** The objects that are used as values. */
export const objects = [${objects.join(', ')}];

function show(v, deep) {
	if (Object.is(v, -0)) return '-0';
	if (typeof v === 'bigint') return \`\${v}n\`;
	if (typeof v !== 'object' || v === null) return String(v);
	if (Array.isArray(v)) return \`[\${v.map((x) => show(x, true)).join(',')}]\`;
	return \`{\${Object.keys(v).map((k) => \`\${k}:\${show(v[k], true)}\`).join(',')}}\`;
}

/** The argument of \`set\`: which object it is. */
function argument(v) {
	if (typeof v !== 'object' || v === null) return show(v);
	return objects.includes(v) ? \`object \${objects.indexOf(v)}\` : 'new object';
}

/** Log a value, or the error that its evaluation throws. */
export function say(get) {
	let text;
	try {
		text = show(get());
	} catch (e) {
		text = e instanceof TypeError ? 'TypeError' : /\\b[a-z]+(_[a-z]+)+\\b/.exec(e.message)[0];
	}
	console.log(text);
	return '';
}
${
	usesCustom
		? `
/** A store that passes every value that it is set to. */
function custom(value, { first, returns } = {}) {
	const subscribers = new Set();
	return {
		subscribe(run) {
			subscribers.add(run);
			for (const v of first ?? [value]) run(v);
			const stop = () => subscribers.delete(run);
			return returns === 'object' ? { unsubscribe: stop } : stop;
		},
		set(v) {
			value = v;
			for (const run of [...subscribers]) run(v);
		}
	};
}
`
		: ''
}
/** A store that logs the calls of the methods of \`store\`. */
function logged(id, store, log = console.log) {
	return {
		subscribe(run) {
			log(\`subscribe \${id}\`);
			const result = store.subscribe(run);
			const stop = () => {
				log(\`unsubscribe \${id}\`);
				if (typeof result === 'function') result();
				else result.unsubscribe();
			};
			return typeof result === 'function' ? stop : { unsubscribe: stop };
		},
		set(v) {
			log(\`set \${id} \${argument(v)}\`);
			store.set(v);
		}
	};
}

export const stores = [
${stores.map((s) => `	${s}`).join(',\n')}
];
${fill.length ? `\n${fill.join('\n')}\n` : ''}`;
}

// ---- expected values ------------------------------------------------------------------------------

function model(/** @type {any} */ program) {
	const out = JSON.parse(execFileSync(BIN, ['store-assignments'], { input: JSON.stringify(program), encoding: 'utf8' }));
	if (out.error) throw new Error(`${out.error}\n${JSON.stringify(program)}`);
	return out;
}

/** For each list of operations, the lines that the component and the stores log. */
function observe(/** @type {Case} */ c) {
	const lines = (/** @type {any} */ options) =>
		model({ ...c.program, stores: c.stores, objects: c.objects, ...options }).map((/** @type {any[][]} */ events) =>
			events
				.filter(([kind, s]) => kind === 'log' || kind === 'threw' || !c.stores[s]?.quiet)
				.map(([kind, ...x]) => {
					if (kind === 'threw') throw new Error(`${c.name}: an exception that nothing catches: ${x}`);
					return kind === 'log' ? x[0] : [kind, ...x].join(' ');
				})
		);
	const out = lines({});
	for (const option of ['fixed', 'eager', 'shortSet']) {
		if (!isDeepStrictEqual(out, lines({ [option]: false }))) throw new Error(`${c.name} depends on the option ${option}`);
	}
	return out;
}

function testFile(/** @type {Case} */ c) {
	const expected = observe(c);
	const head = `// Generated by tools/lean-packages/03-scoping-06.js from the Lean model of assignments to store subscriptions
// (formal/lean/SvelteStdlib/Pkg03Scoping06.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
	const common = `	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model of assignments to store subscriptions)`)},`;
	if (c.server) {
		return `${head}
export default defineTest({
${common}
	kind: 'ssr',
	level: 'diagnostic',
	compileOptions: { runes: true, dev: true },

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ${JSON.stringify(expected[0])});
	}
});
`.replace(c.name === 'server' ? "\n	level: 'diagnostic'," : '\0', '');
	}
	const inputs = (c.steps ?? []).some((s) => typeof s === 'object');
	return `${head}
/** What is logged when the component is created, and at each step. */
const expected = [
${expected.map((/** @type {string[]} */ e) => `	${JSON.stringify(e)}`).join(',\n')}
];
${
	inputs
		? `
/** The steps: a click of the next button, or an input event on an input element. */
const steps = ${JSON.stringify(c.steps?.map((/** @type {any} */ s) => (typeof s === 'string' ? s : { value: s.input, element: s.at ?? 0 })))};
`
		: ''
}
export default defineTest({
${common}
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: ${c.runes ?? true}, dev: true },

	test({ target, assert, logs, flushSync${inputs ? ', window' : ''} }) {
		assert.deepEqual(logs.splice(0), expected[0], 'creation');
${
	inputs
		? `		steps.forEach((step, i) => {
			if (typeof step === 'string') {
				target.querySelectorAll('button')[i].click();
			} else {
				const input = target.querySelectorAll('input')[step.element];
				input.value = step.value;
				input.dispatchEvent(new window.Event('input', { bubbles: true }));
			}
			flushSync();
			assert.deepEqual(logs.splice(0), expected[i + 1], \`step \${i + 1}\`);
		});`
		: `		for (let i = 1; i < expected.length; i += 1) {
			target.querySelectorAll('button')[i - 1].click();
			flushSync();
			assert.deepEqual(logs.splice(0), expected[i], \`click \${i}\`);
		}`
}
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	if (files.has(`${c.name}/test.js`)) throw new Error(`duplicate name ${c.name}`);
	files.set(`${c.name}/test.js`, testFile(c));
	files.set(`${c.name}/data.js`, data(c));
	for (const [f, text] of Object.entries(c.files)) files.set(`${c.name}/${f}`, text);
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
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${NAME}: wrote ${cases.length} tests`);
}
