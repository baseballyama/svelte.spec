#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-09-control-flow-06) for the binding patterns of
 * each and await blocks, and for bindings to members of each items, from the Lean model of client and
 * server rendering (formal/lean/SvelteRender/Pkg09ControlFlow06*.lean, `svelte-model patterns`):
 *
 * - each-*: an each block with a destructuring context, over elements of several shapes, keyed and
 *   unkeyed, with updates (each.context-pattern);
 * - once-*: the default values that are evaluated at the mount, at each update and during server
 *   rendering, in production and in development mode (each.context-pattern.default-once);
 * - tdz-*: default values and computed keys that refer to a later identifier, in development mode and
 *   during server rendering, and ones that are not evaluated (each.context-pattern.tdz);
 * - then-*, catch-*: await blocks with patterns (await.value-pattern);
 * - bind-*: `bind:value` with a member of the context, of a part of the element, or of the collection
 *   accessed through the index; the test types into an input (each.bind-member);
 * - legacy-*: the same in a component in legacy mode.
 *
 * The steps of a case are statements. The generator runs them on plain objects and passes the state
 * that they lead to to the model, which gives the DOM and the default values evaluated. A default value
 * is written `@n(expression)`: the test logs `n` when it is evaluated, and the model numbers the
 * default values of a pattern in their order of evaluation.
 *
 * Not generated, because the reference departs from the specification: a default value of a nested object
 * pattern with several identifiers, whose evaluations are counted; an identifier that is read before its
 * initialization at an update in development mode, or in a then clause on the client; in development
 * mode on the client, a default value without a call that is not evaluated and refers to a later
 * identifier, and one that is its own identifier; an array pattern over a value that is not iterable, on
 * the client; in legacy mode, a mutation of an array that an array pattern takes apart, which the client
 * does not show. Not generated, because it is implementation-defined: such an identifier in production mode
 * on the client. Not generated, because the model does not count them: the evaluations of the default
 * values of a keyed block (EachItemKey binds the pattern too) and of a component in legacy mode (where a
 * mutation of the collection evaluates them again).
 *
 *   node tools/lean-packages/09-control-flow-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-09-control-flow-06');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- the state: plain objects, and the JSON form of the model --------------------------------------

/** A promise in the state of the generator. */
class Settled {
	/** @param {boolean} ok @param {any} value */
	constructor(ok, value) {
		this.ok = ok;
		this.value = value;
	}
}
const FakePromise = {
	/** @param {any} v */
	resolve: (v) => new Settled(true, v),
	/** @param {any} v */
	reject: (v) => new Settled(false, v)
};

/** Run statements on the variables `vars`. @param {Record<string, any>} vars @param {string} code */
const exec = (vars, code) => new Function('vars', 'Promise', `with (vars) { ${code} }`)(vars, FakePromise);

/** The heap and the variables of the model for the state of the generator. */
class Store {
	/** @param {string[]} names */
	constructor(names) {
		this.names = names;
		/** @type {Record<string, any>} */
		this.vars = Object.fromEntries(names.map((n) => [n, undefined]));
		/** @type {Map<object, number>} */
		this.at = new Map();
		/** The contents that the model has. @type {string[]} */
		this.cells = [];
		/** @type {Record<string, string>} */
		this.known = {};
	}
	/** @param {any} v @returns {any} */
	value(v) {
		if (v === undefined) return ['undef'];
		if (v === null) return ['null'];
		if (typeof v === 'boolean') return ['bool', v];
		if (typeof v === 'string') return ['str', v];
		if (Number.isInteger(v) && !Object.is(v, -0)) return ['int', v];
		if (v instanceof Set) return ['iter', [...v].map((x) => this.value(x))];
		if (v instanceof Settled) return ['prom', [v.ok, this.value(v.value)]];
		if (typeof v !== 'object') throw new Error(`value ${String(v)}`);
		if (!this.at.has(v)) {
			this.at.set(v, this.at.size);
			for (const x of Object.values(v)) this.value(x);
		}
		return ['ref', this.at.get(v)];
	}
	/** The actions that bring the model to the current state. @returns {any[]} */
	sync() {
		const vars = this.names.map((n) => [n, this.value(this.vars[n])]);
		/** @type {any[]} */
		const actions = [];
		for (const [o, k] of this.at) {
			const json = Array.isArray(o)
				? ['arr', Array.from(o, (x) => this.value(x))]
				: ['obj', Object.keys(o).map((p) => [p, this.value(/** @type {any} */ (o)[p])])];
			if (this.cells[k] === JSON.stringify(json)) continue;
			this.cells[k] = JSON.stringify(json);
			actions.push(['cell', k, json]);
		}
		for (const [n, v] of vars) {
			if (this.known[n] === JSON.stringify(v)) continue;
			this.known[n] = JSON.stringify(v);
			actions.push(['var', n, v]);
		}
		return actions;
	}
}

// ---- cases -------------------------------------------------------------------------------------

const SP = { start: 0, stop: 0 };
/** @param {string} text */
const J = (text, kind = 'expression') => ({ kind, span: SP, text });
/** @param {string} s */
const textAst = (s) => ({ text: { t: { raw: s, data: s, span: SP } } });
/** @param {string} e */
const exprAst = (e) => ({ expressionTag: { t: { expr: J(e), span: SP } } });
/** @param {string} name @param {any[]} children */
const elAst = (name, children) => ({
	element: { e: { form: 'regular', name, nameSpan: SP, attributes: [], children, ending: 'endTag', span: SP } }
});
/** The fragment `<p>{a}|{b}</p>`. @param {string[]} es */
const pAst = (es) => elAst('p', es.flatMap((e, i) => (i ? [textAst('|'), exprAst(e)] : [exprAst(e)])));
/** @param {string[]} es */
const pSrc = (es) => `<p>${es.map((e) => `{${e}}`).join('|')}</p>`;

/** The pattern in the source of a test. @param {string} p */
const logged = (p) => p.replace(/@(\d+)\(/g, '(console.log($1), ');
/** The pattern for the model. @param {string} p */
const pure = (p) => p.replace(/@\d+\(/g, '(');

/**
 * @typedef {string | { type: [number, number, string], then: string }} Step statements, or a text typed
 *   into the input for binding `[1]` of the item at position `[0]`; `then` is its effect on the state
 * @typedef {{ name: string, spec: string[], description: string, dev: boolean, count: boolean,
 *   vars: Record<string, string>, steps: Step[], modes: string[], legacy?: boolean, lazy?: boolean,
 *   each?: { pattern: string, index?: string, key?: string, body: string[], binds: string[] },
 *   await?: { then: string, body: string[], catch: string, catchBody: string[] } }} Case
 */
/** @type {Case[]} */
const cases = [];

const PATTERN = 'each.context-pattern';
const ONCE = 'each.context-pattern.default-once';
const TDZ = 'each.context-pattern.tdz';
const AWAIT = 'await.value-pattern';
const BIND = 'each.bind-member';

/**
 * @param {string} name @param {string} description @param {string} pattern @param {string[]} body
 * @param {string} items the source of the collection @param {Step[]} steps @param {any} [o] `legacy`: a
 *   component in legacy mode; `lazy`: the content comes from the items of the model (`Block.flush`) only,
 *   because `mount` binds the pattern without the index
 */
function each(name, description, pattern, body, items, steps, o = {}) {
	cases.push({
		name, description, spec: o.spec ?? [PATTERN], dev: o.dev ?? false, count: o.count ?? false,
		vars: { items, ...o.vars }, steps, modes: o.modes ?? ['client', 'server', 'hydrate'], legacy: o.legacy, lazy: o.lazy,
		each: { pattern, index: o.index, key: o.key, body, binds: o.binds ?? [] }
	});
}

each('each-properties', 'Identifiers of an object pattern refer to the properties of the element, also under another name, and follow them', '{ a, b: c }', ['a', 'J(c)'],
	"[{ a: 1, b: 'x' }, { b: null, a: 2 }]", ['items[1].b = 3;', 'items[0] = { a: 4 };', "items.push({ a: 5, b: 'y', c: 'z' });", 'items.reverse();', 'items.shift();']);
each('each-keys', 'String, numeric and computed keys of an object pattern', "{ 'x-y': a, 3: b, [k]: c, [k + 1]: d }", ['a', 'b', 'J(c)', 'J(d)'],
	"[{ 'x-y': 'a', 3: 'b', m: 'c', m1: 'd', n: 'e' }]", ["k = 'n';", 'items[0].n1 = 5;', 'items[0][3] = 6;', 'k = 3;'], { vars: { k: "'m'" } });
each('each-nested', 'Nested object and array patterns', '{ p: { q: [a, { b }] }, r: [[c]] }', ['a', 'b', 'c'],
	'[{ p: { q: [1, { b: 2 }] }, r: [[3]] }]', ['items[0].p.q[1].b = 4;', 'items[0].p = { q: [5, { b: 6 }] };', 'items[0].r[0][0] = 7;']);
each('each-array', 'Elements of an array pattern are matched by position: holes are skipped, missing elements are undefined, and the rest is an array', '[a, , b, ...r]', ['J(a)', 'J(b)', 'J(r)'],
	'[[1, 2, 3, 4, 5], [6], []]', ['items[0][2] = 7;', 'items[1] = [8, 9, 10];', 'items[2].push(11, 12, 13, 14);', 'items[0].length = 4;']);
each('each-iterable', 'An array pattern takes the values of an iterable', '[a, b = @0(7), ...r]', ['a', 'b', 'J(r)'],
	'[new Set([1, 2, 3, 4]), new Set([5])]', ['items[1] = [6, 0];', 'items[0] = new Set([8, undefined, 9]);']);
each('each-rest-pattern', 'The rest of an array pattern can be a pattern', '[a, ...[b, , c = @0(a + 1)]]', ['a', 'J(b)', 'c'],
	'[[1, 2, 3, 4], [5]]', ['items[0].length = 3;', 'items[1].push(6, 7, 8);']);
each('each-rest-object', 'The rest of an object pattern has the own properties that the pattern does not name, in order', '{ a, [k]: b, 3: c, ...r }', ['a', 'J(b)', 'J(c)', 'J(r)'],
	"[{ z: 0, a: 1, m: 2, n: 3 }, { 3: 4, a: 5, 1: 6 }]", ["k = 'z';", 'items[0].y = 7;', 'items[1] = { n: 8 };', 'items[1].n = 9;'], { vars: { k: "'m'" } });
each('each-default-undefined', 'A default value applies to undefined and missing parts only, not to null, 0, false or the empty string', '{ a = @0(1) }', ['J(a)'],
	"[{ a: undefined }, {}, { a: null }, { a: 0 }, { a: false }, { a: '' }]", ['items[0].a = 2;', 'items[0].a = undefined;', 'items[2].a = undefined;', 'items[1].a = null;']);
each('each-default-earlier', 'A default value may refer to earlier identifiers of the pattern, and follows them', '{ a, b = @0(a + 1), c: [d = @1(b + a)] }', ['a', 'b', 'd'],
	'[{ a: 1, c: [] }, { a: 2, b: 5, c: [] }, { a: 3, c: [9] }]', ['items[0].a = 10;', 'items[1].b = undefined;', 'items[2].c = [];', 'items[0].b = 20;']);
each('each-default-pattern', 'A default value of a nested pattern', '{ p: [a, b] = @0([n, 2]), q: { c } = @1({ c: a }) }', ['a', 'b', 'c'],
	'[{}, { p: [3, 4] }, { q: { c: 5 } }]', ['n = 6;', 'items[0].p = [7, 8];', 'items[1].p = undefined;'], { vars: { n: '1' } });
each('each-shadow', 'The identifiers of the pattern shadow the variables of the component in the pattern and in the body', '{ n, m = @0(n), k: o = @1(z) }', ['n', 'm', 'o', 'z'],
	"[{ n: 'inner' }, { n: 'other', m: 1, k: 2 }]", ["n = 'changed';", "z = 'z2';", "items[1].m = undefined;"], { vars: { n: "'outer'", z: "'z'" } });

each('each-keyed', 'The identifiers of a keyed block refer to the element that has moved with its key, or that replaces an element with the same key', '{ id, a = @0(id + 1), p: [b = @1(a)] = @2([]), ...r }', ['id', 'a', 'b', 'J(r)'],
	"[{ id: 1, a: 'x' }, { id: 5, p: [2], z: 3 }, { id: 9 }]", ['items.reverse();', "items[0].a = 'y';", 'items = [items[2], { id: 20, p: [7] }, items[0]];', "items[2] = { id: 9, a: 'w', q: 8 };", 'items.shift();'], { key: 'id' });
each('each-keyed-computed', 'The key expression uses the identifiers of the pattern: a renamed property, a nested part and a default value', '{ k: { n }, m: o = @0(n) }', ['n', 'o'],
	'[{ k: { n: 1 } }, { k: { n: 2 }, m: 1 }]', ['items.reverse();', 'items.push({ k: { n: 3 } });', 'items[1].m = 6;'], { key: "n + '-' + o" });
each('each-default-index', 'A default value and a computed key may refer to the index of the block, and follow it', '{ a = @0(i), b = @1(a + i), [k + i]: c }', ['i', 'a', 'b', 'c'],
	"[{ x0: 'p' }, { b: 4, x1: 'q', x2: 's' }]", ["items.unshift({ a: 7, x0: 'r' });", 'items[2].b = undefined;', 'items.reverse();'], { index: 'i', lazy: true, vars: { k: "'x'" } });
each('legacy-each', 'Binding patterns in legacy mode', '{ a = @0(n), p: [b, c = @1(a)], ...r }', ['a', 'b', 'c', 'J(r)'],
	'[{ p: [1] }, { a: 2, p: [3, 4], q: 5 }]', ['items[0].a = 6;', 'items[0].p = [7];', 'n = 8;', 'items = [{ p: [] }, ...items];', 'items[2].q = 9;'], { vars: { n: "'n'" }, legacy: true });

for (const dev of [false, true]) {
	const mode = dev ? 'dev' : 'prod';
	const where = dev ? 'in development mode' : 'in production mode';
	const o = { dev, count: true, spec: [ONCE, PATTERN] };
	each(`once-reads-${mode}`, `A default value is evaluated once for an item that reads it three times, and not when other state changes, ${where}`, '{ a = @0(1), b, c = @1(b + a) }', ['a', 'a', 'c', 'b', 'c', 'a', 'n'],
		'[{ b: 1 }, { a: 5, b: 2 }, { b: 3, c: 4 }]', ['n = 1;', 'items[0].x = 1;', 'items[1].c = 6;', 'items[2].b = 7;', 'items[0].b = 8;'], { ...o, vars: { n: '0' } });
	each(`once-replace-${mode}`, `A default value is evaluated again for an element that replaces another or is added, and only for it, ${where}`, '{ a = @0(1), b = @1(a) }', ['a', 'b', 'a', 'b'],
		'[{}, { a: 2 }]', ['items[0] = {};', 'items.push({ b: 3 });', 'items[1] = { a: undefined };', 'items.pop();', 'items.reverse();'], o);
	each(`once-state-${mode}`, `A default value that reads state is evaluated once more when the state changes, ${where}`, '[a = @0(n), b = @1(m)]', ['a', 'a', 'b', 'b'],
		'[[], [undefined, 1], [2]]', ['n = 5;', 'm = 6;', 'n = 7; m = 8;'], { ...o, vars: { n: '1', m: '2' } });
}

/** @param {string} name @param {string} description @param {string} pattern @param {string[]} body @param {string} p
 * @param {string[]} steps @param {any} [o] */
function then(name, description, pattern, body, p, steps, o = {}) {
	cases.push({
		name, description, spec: [AWAIT], dev: o.dev ?? false, count: false, vars: { p, ...o.vars }, steps, modes: ['client', 'server', 'hydrate'],
		await: { then: pattern, body, catch: o.catch ?? 'error', catchBody: o.catchBody ?? ['J(error)'] }
	});
}
then('then-object', 'The identifiers of the value pattern refer to the parts of the value, for a value that is not a promise and for a promise', "{ a, b: { c }, 'x-y': d, [k]: e, ...r }", ['a', 'c', 'J(d)', 'e', 'J(r)'],
	"{ a: 1, b: { c: 2 }, m: 3, z: 4 }", ["p = Promise.resolve({ b: { c: 5 }, m: 6, a: 7, 'x-y': 8 });", "p = { a: 9, b: { c: 10 }, m: 11, y: 12, w: 13 };"], { vars: { k: "'m'" } });
then('then-array', 'An array pattern as value pattern: positions, holes, rest and iterables', '[a, , { b } = @0({ b: a }), ...r]', ['a', 'b', 'J(r)'],
	'[1, 2, { b: 3 }, 4, 5]', ['p = Promise.resolve([6]);', 'p = new Set([7, 8, undefined, 9]);']);
then('then-default', 'Default values of the value pattern apply to undefined parts and refer to earlier identifiers', '{ a = @0(1), b = @1(a + 1), n, m = @2(n) }', ['J(a)', 'J(b)', 'n', 'J(m)'],
	"{ n: 'x' }", ["p = Promise.resolve({ a: null, b: 0, n: 'y', m: false });", "p = Promise.resolve({ a: 5, n: 'z' });"], { vars: { n: "'outer'" } });
then('catch-object', 'The identifiers of the error pattern refer to the parts of the rejection reason', '{ v }', ['v'],
	"{ v: 'value' }", ["p = Promise.reject({ a: 1, b: [2, 3], c: 4 });", "p = Promise.reject({ a: 5, b: [], x: undefined });", "p = { v: 'again' };", "p = Promise.reject({ b: [6], a: null });"],
	{ catch: '{ a, b: [b = @0(a), ...s], ...r }', catchBody: ['J(a)', 'J(b)', 'J(s)', 'J(r)'] });
then('catch-array', 'An array pattern as error pattern', 'v', ['J(v)'], '0', ["p = Promise.reject([1, 2]);", 'p = Promise.reject([]);', 'p = Promise.reject(new Set([3, 4, 5]));'],
	{ catch: '[a = @0(7), b = @1(a)]', catchBody: ['a', 'b'] });

/** @param {string} name @param {string} description @param {string} pattern @param {string[]} body @param {string} items
 * @param {Step[]} steps @param {any} o */
const bind = (name, description, pattern, body, items, steps, o) => each(name, description, pattern, body, items, steps, { spec: [BIND], modes: ['client', 'hydrate'], ...o });
const NAMES = "[{ id: 1, name: 'a' }, { id: 2, name: 'b' }, { id: 3, name: 'c' }]";
for (const dev of [false, true]) {
	bind(`bind-context-${dev ? 'dev' : 'prod'}`, `bind:value={item.name} writes to the element of its item, and to no other, also after a reorder and a replacement, in ${dev ? 'development' : 'production'} mode`, 'item', ['item.id', 'item.name'], NAMES, [
		{ type: [1, 0, 'x'], then: "items[1].name = 'x';" }, 'items.reverse();', { type: [0, 0, 'y'], then: "items[0].name = 'y';" },
		"items[2] = { id: 4, name: 'd' };", { type: [2, 0, 'z'], then: "items[2].name = 'z';" }
	], { dev, binds: ['item.name'] });
}
bind('bind-context-keyed', 'bind:value={item.name} in a keyed block writes to the element that has moved with its key', 'item', ['item.id', 'item.name'], NAMES, [
	'items.reverse();', { type: [0, 0, 'x'], then: "items[0].name = 'x';" }, "items = [items[1], items[0]];", { type: [1, 0, 'y'], then: "items[1].name = 'y';" }
], { binds: ['item.name'], key: 'item.id' });
bind('bind-index', 'bind:value={items[i].name} writes to the element at the index of its item, also after a reorder', 'item', ['i', 'item.name'], NAMES, [
	{ type: [2, 0, 'x'], then: "items[2].name = 'x';" }, 'items.reverse();', { type: [2, 0, 'y'], then: "items[2].name = 'y';" }
], { binds: ['items[i].name'], index: 'i' });
bind('bind-index-keyed', 'bind:value={items[i].name} in a keyed block follows the index of an item that moves', 'item', ['i', 'item.id', 'item.name'], NAMES, [
	'items.reverse();', { type: [0, 0, 'x'], then: "items[0].name = 'x';" }, 'items.shift();', { type: [1, 0, 'y'], then: "items[1].name = 'y';" }
], { binds: ['items[i].name'], index: 'i', key: 'item.id' });
bind('bind-index-pattern', 'bind:value={items[i].name} in a block with a destructuring context', '{ id, name: n }', ['id', 'n'], NAMES, [
	{ type: [1, 0, 'x'], then: "items[1].name = 'x';" }, { type: [0, 0, 'y'], then: "items[0].name = 'y';" }
], { binds: ['items[i].name'], index: 'i' });
bind('bind-part', 'bind:value with a member of an identifier of a destructuring context writes to this part of the element', '{ address, tags: [first] }', ['address.city', 'first.t'],
	"[{ address: { city: 'a' }, tags: [{ t: 'b' }] }, { address: { city: 'c' }, tags: [{ t: 'd' }] }]", [
		{ type: [1, 0, 'x'], then: "items[1].address.city = 'x';" }, { type: [0, 1, 'y'], then: "items[0].tags[0].t = 'y';" },
		"items[0].address = { city: 'e' };", { type: [0, 0, 'z'], then: "items[0].address.city = 'z';" }
	], { binds: ['address.city', 'first.t'] });
bind('bind-computed', 'bind:value={item[k]} writes to the property that the key names at the time of the input', 'item', ['item.name', 'item.other'], "[{ name: 'a', other: 'b' }, { name: 'c', other: 'd' }]", [
	{ type: [0, 0, 'x'], then: "items[0].name = 'x';" }, "k = 'other';", { type: [1, 0, 'y'], then: "items[1].other = 'y';" }
], { binds: ['item[k]'], vars: { k: "'name'" } });
bind('bind-two', 'Two bindings to one property of one element, through the context and through the index, show the value that either writes', 'item', ['item.name'], "[{ name: 'a' }, { name: 'b' }]", [
	{ type: [0, 0, 'x'], then: "items[0].name = 'x';" }, { type: [0, 1, 'y'], then: "items[0].name = 'y';" }, { type: [1, 1, 'z'], then: "items[1].name = 'z';" }
], { binds: ['item.name', 'items[i].name'], index: 'i' });

bind('legacy-bind-context', 'bind:value={item.name} in legacy mode writes to the element of its item', 'item', ['item.id', 'item.name'], NAMES, [
	{ type: [1, 0, 'x'], then: "items[1].name = 'x';" }, 'items = [items[2], items[1], items[0]];', { type: [0, 0, 'y'], then: "items[0].name = 'y';" }
], { binds: ['item.name'], legacy: true });
bind('legacy-bind-index', 'bind:value={items[i].name} in legacy mode writes to the element at the index of its item', 'item', ['i', 'item.name'], NAMES, [
	{ type: [2, 0, 'x'], then: "items[2].name = 'x';" }, 'items = [items[2], items[0]];', { type: [0, 0, 'y'], then: "items[0].name = 'y';" }
], { binds: ['items[i].name'], index: 'i', key: 'item.id', legacy: true });

/**
 * Patterns for a single element: `[pattern, element, body]`, and `true` for one that only the server is
 * tested with (see the list of cases that are not generated).
 * @type {[string, string, string[], boolean?][]}
 */
const TDZ_CASES = [
	['{ a, b = c, c }', '{ a: 1, c: 2 }', ['a', 'b', 'c']],
	['{ a, b = c, c }', '{ a: 1, b: 3, c: 2 }', ['a', 'b', 'c'], true],
	['{ a, b = J(c), c }', '{ a: 1, b: 3, c: 2 }', ['a', 'b', 'c']],
	['{ a = a }', '{}', ['a'], true],
	['{ a = a }', '{ a: 1 }', ['a']],
	['[a = b, b]', '[undefined, 1]', ['a', 'b']],
	['[a = J(b), b]', '[null, 1]', ['J(a)', 'b']],
	['{ a = true ? 1 : b, b }', '{ b: 2 }', ['a', 'b']],
	['{ a = n || b, b }', '{ b: 2 }', ['a', 'b']],
	['{ p: { a = b }, b }', '{ p: {}, b: 2 }', ['a', 'b']],
	['{ a = r, ...r }', '{ b: 2 }', ['J(r)', 'J(a)']],
	['{ a = b, b = 1 }', '{}', ['a', 'b']],
	['{ a, b = a }', '{ a: 1 }', ['a', 'b']]
];

// ---- the model ---------------------------------------------------------------------------------

/** @param {any} b @param {string} coll */
const eachAst = (b, coll) => ({
	eachBlock: {
		b: {
			expression: J(coll), context: J(pure(b.pattern), 'pattern'), index: b.index ? { name: b.index, span: SP } : null,
			key: b.key ? J(b.key) : null, body: [pAst(b.body)], fallback: null, span: SP
		}
	}
});
/** @param {any} b @param {string} coll */
const blockIn = (b, coll) => ({ coll, pattern: pure(b.pattern), index: b.index ?? null, key: b.key ?? null, body: b.body, binds: b.binds });

/** @param {Case} c @param {boolean} server */
function input(c, server) {
	const store = new Store(Object.keys(c.vars));
	exec(store.vars, Object.entries(c.vars).map(([n, v]) => `${n} = ${v};`).join(' '));
	const first = store.sync();
	const steps = c.steps.map((s) => {
		if (typeof s === 'string') {
			exec(store.vars, s);
			return store.sync();
		}
		exec(store.vars, s.then);
		store.sync();
		return [['input', s.type[0], s.type[1], ['str', s.type[2]]]];
	});
	const a = c.await;
	return {
		fragment: c.lazy ? [] : [
			c.each
				? eachAst(c.each, 'items')
				: {
						awaitBlock: {
							b: {
								expression: J('p'), pending: [elAst('i', [textAst('pending')])],
								thenClause: { pattern: J(pure(/** @type {any} */ (a).then), 'pattern'), body: [pAst(/** @type {any} */ (a).body)], inOpeningTag: false, span: SP },
								catchClause: { pattern: J(pure(/** @type {any} */ (a).catch), 'pattern'), body: [elAst('b', [pAst(/** @type {any} */ (a).catchBody)])], inOpeningTag: false, span: SP },
								span: SP
							}
						}
					}
		],
		block: c.each ? blockIn(c.each, 'items') : null,
		dev: c.dev, server,
		heap: first.filter((x) => x[0] === 'cell').map((x) => x[2]),
		vars: first.filter((x) => x[0] === 'var').map((x) => [x[1], x[2]]),
		steps: server ? [] : steps
	};
}

/** @param {[string, string, string[], boolean?]} t @param {boolean} server */
const tdzInput = ([pattern, element, body], server) =>
	input({ name: 'tdz', spec: [], description: '', dev: true, count: false, vars: { items: `[${element}]`, n: '0' }, steps: [], modes: [], each: { pattern, body, binds: [] } }, server);

const inputs = [
	...cases.flatMap((c) => [input(c, false), input(c, true)]),
	...TDZ_CASES.flatMap((t) => [tdzInput(t, false), tdzInput(t, true)])
];
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['patterns'], { input: JSON.stringify(inputs), maxBuffer: 1 << 28 }).toString()).map((/** @type {any} */ o) => o.steps);

// ---- the files ---------------------------------------------------------------------------------

const HEADER =
	'// Generated by tools/lean-packages/09-control-flow-06.js from the Lean model of client and server\n' +
	'// rendering (formal/lean/SvelteRender/Pkg09ControlFlow06*.lean, Annex D). Do not edit: regenerate.\n' +
	"import { defineTest } from '#harness';\n\n";
const JSON_HELPER = 'const J = (v) => JSON.stringify(v);';

/** @param {any} b @param {string} coll @param {string} extra */
const eachSrc = (b, coll, extra = '') =>
	`{#each ${coll} as ${logged(b.pattern)}${b.index ? `, ${b.index}` : ''}${b.key ? ` (${b.key})` : ''}}${pSrc(b.body)}${extra}{/each}`;

/** @param {Case} c */
function source(c) {
	const lines = [
		JSON_HELPER,
		...Object.entries(c.vars).map(([n, v]) => (c.legacy ? `let ${n} = ${v};` : `let ${n} = $state(${v});`)),
		'const steps = [',
		...c.steps.map((s) => `\t() => { ${typeof s === 'string' ? s : ''} },`),
		'];'
	];
	const b = c.each;
	const a = c.await;
	const block = b
		? eachSrc(b, 'items', b.binds.map((e) => `<input bind:value={${e}}>`).join(''))
		: `{#await p}<i>pending</i>{:then ${logged(/** @type {any} */ (a).then)}}${pSrc(/** @type {any} */ (a).body)}{:catch ${logged(/** @type {any} */ (a).catch)}}<b>${pSrc(/** @type {any} */ (a).catchBody)}</b>{/await}`;
	return `<script>\n${lines.map((l) => '\t' + l).join('\n')}\n\tlet step = 0;\n</script>\n\n<output>${block}</output>\n<button onclick={() => steps[step++]()}>next</button>\n`;
}

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const steps = outs[2 * k];
	const server = outs[2 * k + 1][0];
	/** The content that the values of the items of the model give. @param {any} s */
	const lazyText = (s) => s.values.map((/** @type {string[]} */ vs) => `<p>${vs.slice(0, c.each?.body.length).join('|')}</p>`).join('');
	if (c.lazy) {
		for (const s of steps) if (!s.error) s.html = s.rendered = lazyText(s);
		server.html = steps[0].html;
	}
	const bad = [...steps, server].find((s) => s.error || s.rendered !== undefined && s.rendered !== s.html);
	if (bad || steps.length !== c.steps.length + 1) throw new Error(`${c.name}: ${JSON.stringify(bad ?? steps)}`);
	if (server.html !== steps[0].html) throw new Error(`${c.name}: the server and the client render different content`);
	const b = c.each;
	if (b) {
		for (const s of steps) {
			// the values of the lazy items of the model are those of its eager rendering
			const text = lazyText(s);
			if (text.replaceAll('"', '&quot;') !== s.html.replaceAll('"', '&quot;')) throw new Error(`${c.name}: ${text} is not ${s.html}`);
		}
	}
	const expected = steps.map((/** @type {any} */ s) => s.html);
	const inputs = b?.binds.length ? steps.map((/** @type {any} */ s) => s.values.flatMap((/** @type {string[]} */ vs) => vs.slice(b.body.length))) : null;
	const typed = c.steps.map((s) => (typeof s === 'string' ? null : [s.type[0] * (b?.binds.length ?? 0) + s.type[1], s.type[2]]));
	const counts = c.count ? steps.map((/** @type {any} */ s) => [...s.log].sort()) : null;
	const isAwait = !!c.await;

	const checks = [
		`assert.equal(output.innerHTML.replace(/<!--.*?-->|<input[^>]*>/g, ''), expected[i], 'content at step ' + i);`,
		...(inputs ? [`assert.deepEqual([...output.querySelectorAll('input')].map((el) => el.value), inputs[i], 'inputs at step ' + i);`] : []),
		...(counts ? ["assert.deepEqual(logs.splice(0).sort(), evaluated[i], 'default values evaluated at step ' + i);"] : [])
	];
	const settle = isAwait ? ['await new Promise((resolve) => setTimeout(resolve));', 'flushSync();'] : [];
	const act = inputs
		? ['if (typed[i - 1]) {', "\tconst input = output.querySelectorAll('input')[typed[i - 1][0]];", '\tinput.value = typed[i - 1][1];', "\tinput.dispatchEvent(new window.Event('input', { bubbles: true }));", '}', 'button.click();']
		: ['button.click();'];
	const names = ['target', 'assert', 'flushSync', ...(inputs ? ['window'] : []), ...(counts ? ['logs'] : [])];
	files.set(`${c.name}/main.svelte`, source(c));
	files.set(
		`${c.name}/test.js`,
		HEADER +
			`/** The content after the mount and after each step, as the model computes it. */\nconst expected = ${JSON.stringify(expected, null, '\t')};\n\n` +
			(inputs ? `/** The values of the inputs after the mount and after each step. */\nconst inputs = ${JSON.stringify(inputs)};\n\n/** The input and the text typed into it, for each step that types. */\nconst typed = ${JSON.stringify(typed)};\n\n` : '') +
			(counts ? `/** The numbers of the default values evaluated at the mount and at each step. */\nconst evaluated = ${JSON.stringify(counts)};\n\n` : '') +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n\tkind: 'runtime',\n` +
			`\tmodes: ${JSON.stringify(c.modes)},\n\tcompileOptions: { dev: ${c.dev} },\n` +
			(c.modes.includes('server')
				? `\ttestServer({ html, assert${counts ? ', logs' : ''} }) {\n\t\tassert.ok(html.replace(/<!--.*?-->/g, '').includes('<output>' + expected[0] + '</output>'), html);\n` +
					(counts ? `\t\tassert.deepEqual([...logs].sort(), ${JSON.stringify([...server.log].sort())}, 'default values evaluated by the server');\n` : '') + '\t},\n'
				: '') +
			`\t${isAwait ? 'async ' : ''}test({ ${names.join(', ')} }) {\n\t\tconst output = target.querySelector('output');\n\t\tconst button = target.querySelector('button');\n` +
			`\t\tflushSync();\n\t\tfor (let i = 0; i < expected.length; i++) {\n\t\t\tif (i > 0) {\n` +
			[...act, 'flushSync();', ...settle].map((l) => `\t\t\t\t${l}\n`).join('') + '\t\t\t}\n' +
			checks.map((l) => `\t\t\t${l}\n`).join('') + '\t\t}\n\t}\n});\n'
	);
});

// references to later identifiers
const tdz = TDZ_CASES.map((t, k) => {
	const at = 2 * cases.length + 2 * k;
	const [client, server] = [outs[at][0], outs[at + 1][0]];
	const result = (/** @type {any} */ s) => {
		if (s.error && s.error !== 'ReferenceError') throw new Error(JSON.stringify([t, s]));
		return s.error ?? s.html;
	};
	if (result(client) !== result(server)) throw new Error(`${t[0]}: ${JSON.stringify([client, server])}`);
	return result(client);
});
/** @param {string[]} list */
const expectedTdz = (list) => `/** The error or the content for each pattern, as the model computes it. */\nconst expected = ${JSON.stringify(list, null, '\t')};\n\n`;
const TDZ_TEXT = 'A default value that refers to an identifier that is declared later in the pattern, or to its own, is a ReferenceError if it is evaluated';
/** @param {[string, string, string[], boolean?]} t */
const tdzSrc = ([pattern, element, body]) => eachSrc({ pattern, body }, `[${element}]`);
files.set(
	'tdz-client-dev/main.svelte',
	`<script>\n\t${JSON_HELPER}\n\tconst n = 0;\n</script>\n\n{#snippet failed(error)}{error.name}{/snippet}\n\n${TDZ_CASES.filter((t) => !t[3]).map((t) => `<output><svelte:boundary {failed}>${tdzSrc(t)}</svelte:boundary></output>`).join('\n')}\n`
);
files.set(
	'tdz-client-dev/test.js',
	HEADER + expectedTdz(tdz.filter((_, k) => !TDZ_CASES[k][3])) +
		`export default defineTest({\n\tspec: ${JSON.stringify([TDZ])},\n\tdescription: ${JSON.stringify(`${TDZ_TEXT}, on the client in development mode (generated from the Lean model)`)},\n\tkind: 'runtime',\n\tmodes: ["client"],\n\tcompileOptions: { dev: true },\n` +
		"\ttest({ target, assert, flushSync }) {\n\t\tflushSync();\n\t\tassert.deepEqual([...target.querySelectorAll('output')].map((el) => el.innerHTML.replace(/<!--.*?-->/g, '')), expected);\n\t}\n});\n"
);
for (const dev of [false, true]) {
	const dir = `tdz-server-${dev ? 'dev' : 'prod'}`;
	TDZ_CASES.forEach((t, k) => files.set(`${dir}/C${k}.svelte`, `<script>\n\t${JSON_HELPER}\n\tconst n = 0;\n</script>\n\n${tdzSrc(t)}\n`));
	files.set(
		`${dir}/main.svelte.js`,
		"import { render } from 'svelte/server';\n" + TDZ_CASES.map((_, k) => `import C${k} from './C${k}.svelte';\n`).join('') +
			`\n/** The error or the content of each component. */\nexport const run = () =>\n\t[${TDZ_CASES.map((_, k) => `C${k}`).join(', ')}].map((C) => {\n\t\ttry {\n\t\t\treturn render(C).body.replace(/<!--.*?-->/g, '').trim();\n\t\t} catch (e) {\n\t\t\treturn e.name;\n\t\t}\n\t});\n`
	);
	files.set(
		`${dir}/test.js`,
		HEADER + expectedTdz(tdz) +
			`export default defineTest({\n\tspec: ${JSON.stringify([TDZ])},\n\tdescription: ${JSON.stringify(`${TDZ_TEXT}, during server rendering in ${dev ? 'development' : 'production'} mode (generated from the Lean model; server only: the client is tested by tdz-client-dev)`)},\n\tkind: 'runtime',\n\tmodes: ["server"],\n\tcompileOptions: { dev: ${dev} },\n` +
			'\ttestServer({ module, assert }) {\n\t\tassert.deepEqual(module.run(), expected);\n\t}\n});\n'
	);
}
const total = cases.length + 3;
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
	console.log(`90-formal-pkg-09-control-flow-06: ${total} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: total }));
}
