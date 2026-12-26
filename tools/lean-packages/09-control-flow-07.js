#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-09-control-flow-07) for the evaluation of the tests of if
 * blocks, for the content that an if or key block keeps, and for the content that a key block creates anew, from the
 * Lean model formal/lean/SvelteRender/Pkg09ControlFlow07*.lean (`svelte-model block-log`):
 *
 * - tests-*: which tests are evaluated at the mount, on the server and in each update, and in which order
 *   (if.test-order, if.test-reevaluation);
 * - kept-if-*, kept-key-*: a block runs again and keeps its content: the elements are the same ones, only texts and
 *   attributes that read a changed state are written, and only effects that read one run
 *   (if.update.same-branch, key.same);
 * - change-*: the key changes: new elements, new component instances, and the order of `$effect.pre`, teardowns and
 *   `$effect`, with and without outros (key.change);
 * - legacy-*: object, function and primitive keys in legacy mode (key.legacy-object);
 * - mixed-*: templates and updates chosen by a pseudorandom generator with a fixed seed.
 *
 * A step assigns variables and flushes, or lets the outros finish. After each step a test compares the content, the
 * log, the identity of each element (an element of the model that was there before is the same node, a new one is
 * a new node; an element that is kept and contains only text keeps its text nodes, too) and the elements in which a text or attribute was written (a MutationObserver sees no other). An entry of
 * the log that begins with `?` is the evaluation of a test for which the implementation may reuse the earlier value
 * (Annex E): it may be missing.
 *
 * A derived is read by a text as well: the model computes it after each step, but one that nothing reads is not
 * computed, so a value that it would have had in the meantime is no change of it.
 *
 * Not generated: a text that shows NaN. The reference compares the new text with `!==`, so it writes "NaN" again
 * whenever another text or attribute of the same template changes.
 *
 *   node tools/lean-packages/09-control-flow-07.js [--check]
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = process.env.PKG_OUT ?? path.join(ROOT, 'tests/suite/90-formal-pkg-09-control-flow-07');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const MIXED = Number(process.env.PKG_MIXED ?? 6);
const check = process.argv.includes('--check');

// ---- the language of the cases ------------------------------------------------------------------

/**
 * An expression as an array, with the names of the variables: `['v', name]`, `['lit', value]`, `['init', depth]`,
 * `['not', e]`, `['or' | 'and' | 'add' | 'gt', e, e]`, `['get', e, name]`.
 * @typedef {any[]} E
 */
/** @param {string} name @returns {E} */
const v = (name) => ['v', name];
/** @param {any} x @returns {E} */
const lit = (x) => ['lit', x];
/** @param {E} a @param {E} b @returns {E} */
const add = (a, b) => ['add', a, b];
/** @param {E} a @param {number} n @returns {E} */
const gt = (a, n) => ['gt', a, lit(n)];

/** An object with an identity. */
class Obj {
	/** @param {number} id @param {Record<string, any>} props */
	constructor(id, props) {
		this.id = id;
		this.props = props;
	}
}
/** An array, or a function, with an identity: `src` is its source. */
class Other {
	/** @param {'arr' | 'fn'} kind @param {number} id @param {string} src */
	constructor(kind, id, src) {
		this.kind = kind;
		this.id = id;
		this.src = src;
	}
}

/** The value for the model. @param {any} x @returns {any} */
function value(x) {
	if (x === undefined) return ['undef'];
	if (x === null) return ['null'];
	if (typeof x === 'boolean') return ['bool', x];
	if (typeof x === 'string') return ['str', x];
	if (Number.isNaN(x)) return ['nan'];
	if (Object.is(x, -0)) return ['-0'];
	if (typeof x === 'number') return ['num', x, 1];
	if (x instanceof Obj) return ['obj', x.id, Object.entries(x.props).map(([k, p]) => [k, value(p)]), null];
	if (x.kind === 'arr') return ['arr', x.id, []];
	return ['fn', x.id, 'f', 0];
}
/** The source of a value. @param {any} x @returns {string} */
function valueSrc(x) {
	if (Object.is(x, -0)) return '-0';
	if (typeof x === 'string') return `'${x}'`;
	if (x instanceof Obj) return `{ ${Object.entries(x.props).map(([k, p]) => `${k}: ${valueSrc(p)}`).join(', ')} }`;
	if (x instanceof Other) return x.src;
	return String(x);
}

/** @typedef {[string, E]} Named the name in the log and the expression */
/**
 * @typedef {{ t: 'text', e: E } | { t: 'attr', name: string, e: E } | { t: 'el', tag: string, out: boolean, kids: N[] }
 *   | { t: 'comp', name: string, init: E, pre: Named[], kids: N[], effects: Named[] }
 *   | { t: 'if', tests: (Named & { getter?: boolean })[], frags: N[][], els: N[] | null }
 *   | { t: 'key', name: string, e: E, kids: N[] }} N
 */
/** @param {E} e @returns {N} */
const text = (e) => ({ t: 'text', e });
/** An element with the given expressions as `title` attribute and text. @param {string} tag @param {E} e @param {E} [title] @returns {N} */
const p = (tag, e, title) => ({ t: 'el', tag, out: false, kids: [...(title ? [/** @type {N} */ ({ t: 'attr', name: 'title', e: title })] : []), text(e)] });
/** @param {string} tag @param {N[]} kids @param {boolean} [out] @returns {N} */
const el = (tag, kids, out = false) => ({ t: 'el', tag, out, kids });
/** @param {Named[]} tests @param {N[][]} frags @param {N[] | null} [els] @returns {N} */
const iff = (tests, frags, els = null) => ({ t: 'if', tests, frags, els });
/** @param {string} name @param {E} e @param {N[]} kids @returns {N} */
const key = (name, e, kids) => ({ t: 'key', name, e, kids });
/** @param {string} name @param {E} init @param {Named[]} pre @param {N[]} kids @param {Named[]} effects @returns {N} */
const comp = (name, init, pre, kids, effects) => ({ t: 'comp', name, init, pre, kids, effects });

/**
 * @typedef {{ js: string, set: [string, any][] } | 'finish'} Step
 * @typedef {{ name: string, spec: string[], description: string, legacy?: boolean, vars: Record<string, any>, ders?: Record<string, E>,
 *   decls?: string[], body: N[], steps: Step[], getters?: boolean, modes?: string[] }} Case
 */

/** A step that assigns variables. @param {Record<string, any>} o @returns {Step} */
const set = (o) => ({ js: Object.entries(o).map(([n, x]) => `${n} = ${valueSrc(x)};`).join(' '), set: Object.entries(o) });

/** @type {Case[]} */
const cases = [];
const ORDER = 'if.test-order';
const AGAIN = 'if.test-reevaluation';
const SAME = 'if.update.same-branch';
const KSAME = 'key.same';
const CHANGE = 'key.change';
const LEGACY = 'key.legacy-object';

// ---- the tests of if blocks ---------------------------------------------------------------------

const chain = (/** @type {E[]} */ es, els = true) => [iff(es.map((e, i) => [`t${i}`, e]), es.map((_, i) => [el('b', [text(lit(`branch ${i}`))])]), els ? [el('i', [text(lit('else'))])] : null)];
for (const getters of [false, true]) {
	const how = getters ? 'getters without a call' : 'tests with a call';
	cases.push({
		name: getters ? 'tests-chain-getters' : 'tests-chain', spec: [ORDER, AGAIN], getters,
		description: `An if block with four tests (${how}): the tests up to the first truthy one are evaluated in source order, for the first run and when any of them changes`,
		vars: { a: 0, b: '', c: null, d: 1 }, body: chain([v('a'), v('b'), v('c'), v('d')]),
		steps: [set({ b: 'x' }), set({ c: 1 }), set({ b: '' }), set({ d: 0 }), set({ c: 0 }), set({ a: 2, b: 'y' }), set({ a: NaN, d: 3 }), set({ b: undefined, c: false }), set({ d: false })]
	});
	cases.push({
		name: getters ? 'tests-shared-getters' : 'tests-shared', spec: [ORDER, AGAIN], getters,
		description: `Tests that read the same state, and tests that read some state only for some values of another (${how})`,
		vars: { a: 1, b: 0, c: 0 }, body: chain([['and', v('a'), v('b')], ['or', v('b'), v('c')], ['not', v('a')], ['and', ['not', v('c')], v('b')]]),
		steps: [set({ c: 1 }), set({ c: 0 }), set({ a: 0 }), set({ b: 1 }), set({ a: 1 }), set({ c: 2 }), set({ b: 0 }), set({ a: 0, c: 0 }), set({ a: 3 })]
	});
}
cases.push({
	name: 'tests-no-else', spec: [ORDER, AGAIN], description: 'An if block without an else fragment evaluates all its tests when none is truthy, and renders nothing',
	vars: { a: 0, b: 0 }, body: chain([v('a'), gt(v('b'), 1)], false), steps: [set({ b: 1 }), set({ b: 2 }), set({ a: 1 }), set({ a: 0, b: 0 })]
});
cases.push({
	name: 'tests-derived', spec: [AGAIN, ORDER], description: 'A test that reads a derived must be evaluated when the value of the derived has changed; when the derived is equal again nothing that the test read has changed',
	vars: { a: 1, b: 0 }, ders: { d: gt(v('a'), 2), s: add(v('a'), v('b')) }, body: [p('u', v('d'), v('s')), ...chain([v('d'), gt(v('s'), 1)])],
	steps: [set({ a: 0 }), set({ a: 1, b: 1 }), set({ a: 3 }), set({ a: 4 }), set({ a: 2, b: 0 }), set({ b: -5 })]
});
cases.push({
	name: 'tests-changed-back', spec: [AGAIN], description: 'A test is evaluated again when its state was changed and changed back before the block runs, also for a test that was not reached for a while',
	vars: { a: 0, b: 0 }, body: chain([v('a'), v('b')]),
	steps: [{ js: 'b = 1; b = 0;', set: [['b', 1], ['b', 0]] }, set({ a: 1 }), { js: 'b = 1; b = 0;', set: [['b', 1], ['b', 0]] }, set({ a: 0 })]
});
cases.push({
	name: 'tests-nested', spec: [ORDER, AGAIN], description: 'If blocks in a branch and in an else fragment evaluate their own tests, after those of the block around them, and a block that is created again evaluates them all',
	vars: { a: 1, b: 0, c: 1 },
	body: [iff([['a', v('a')]], [[iff([['b', v('b')], ['ac', ['and', v('a'), v('c')]]], [[p('b', lit('b'))], [p('b', lit('ac'))]])]], [iff([['c', v('c')], ['b2', v('b')]], [[p('i', lit('c'))], [p('i', lit('b2'))]], [p('i', lit('none'))])])],
	steps: [set({ b: 1 }), set({ a: 2 }), set({ a: 0 }), set({ c: 0 }), set({ b: 0 }), set({ a: 1 }), set({ c: 1, b: 2 }), set({ a: 0, c: 0 })]
});
cases.push({
	name: 'tests-legacy', spec: [ORDER, AGAIN], legacy: true, description: 'The order of the tests in legacy mode',
	vars: { a: 0, b: 1, c: 1 }, body: chain([v('a'), v('b'), v('c')]), steps: [set({ b: 0 }), set({ a: 1 }), set({ a: 0, b: 2 }), set({ b: 0, c: 0 })]
});

// ---- content that is kept -----------------------------------------------------------------------

/** A child with an `$effect.pre` and an `$effect`, that show the state `x` and `y`. @param {string} name @param {E} init @param {N[]} [kids] */
const child = (name, init, kids = []) => comp(name, init, [[`pre${name}`, v('x')]], [p('em', ['init', 0], v('y')), ...kids], [[`eff${name}`, v('y')]]);
const parts = [p('b', v('x'), v('y')), p('u', add(v('x'), v('n'))), child('C', v('y'))];
const partSteps = [set({ x: 11 }), set({ y: 21 }), set({ n: 2 }), set({ n: 3, x: 12 }), set({ z: 1 }), set({ n: 1, x: 13, y: 22 })];
cases.push({
	name: 'kept-if', spec: [SAME], description: 'An if block that runs again and selects the same branch keeps its elements and component instances; only the texts, attributes and effects that read a changed state are updated',
	vars: { n: 1, x: 10, y: 20, z: 0 }, body: [iff([['n', v('n')]], [parts]), p('s', v('z'))], steps: partSteps
});
cases.push({
	name: 'kept-if-else', spec: [SAME], description: 'The else fragment and the branch of an else-if clause are kept when they are selected again, also when another test changes',
	vars: { n: 0, m: 0, x: 10, y: 20 },
	body: [iff([['gt', gt(v('n'), 5)], ['m', ['or', v('m'), gt(v('n'), 3)]]], [[p('i', lit('first'))], [p('b', v('x'), v('m'))]], [p('u', v('n')), child('C', v('x'))])],
	steps: [set({ n: 1 }), set({ n: 2, y: 21 }), set({ m: 1 }), set({ m: 2 }), set({ m: 0, n: 4 }), set({ n: 5, x: 11 }), set({ n: 0 })]
});
cases.push({
	name: 'kept-if-nested', spec: [SAME, KSAME], description: 'Blocks inside a content that is kept are kept or change by themselves',
	vars: { n: 1, m: 1, k: 1, x: 10, y: 20 },
	body: [iff([['n', v('n')]], [[p('b', v('x')), iff([['m', v('m')]], [[p('u', v('m'), v('x'))]], [p('i', v('y'))]), key('k', v('k'), [p('s', v('x')), child('D', v('k'))])]])],
	steps: [set({ n: 2 }), set({ n: 3, m: 2 }), set({ n: 4, m: 0 }), set({ m: 0, y: 21 }), set({ n: 5, k: 2 }), set({ x: 11, n: 6 }), set({ m: 3, k: 3, y: 22 })]
});
cases.push({
	name: 'kept-key', spec: [KSAME], description: 'A key block whose expression gives an equal key again keeps its elements and component instances; only the texts, attributes and effects that read a changed state are updated',
	vars: { n: 1, x: 10, y: 20, z: 0 }, body: [key('k', gt(v('n'), 0), parts), p('s', v('z'))], steps: partSteps
});
cases.push({
	name: 'kept-key-zero-nan', spec: [KSAME, CHANGE], description: 'Keys are compared with SameValueZero: NaN after NaN keeps the content, other values change it',
	vars: { a: 0, b: 1, x: 10 }, ders: {}, body: [key('k', ['or', v('a'), v('b')], [p('b', v('x')), p('u', gt(v('b'), 0))])],
	steps: [set({ b: 0 }), set({ b: -0, x: 11 }), set({ a: NaN, b: NaN }), set({ a: 0 }), set({ a: false, x: 12 }), set({ a: '', b: 0 }), set({ b: '0' }), set({ a: '0' }), set({ b: null, a: null }), set({ a: undefined, b: undefined })]
});
cases.push({
	name: 'kept-key-signed-zero', spec: [KSAME], description: 'A key that changes from +0 to -0, or back, is the same: the block runs again and keeps its content',
	vars: { a: 5, b: 0, x: 10, y: 20 }, body: [key('k', ['and', v('a'), v('b')], [p('b', v('x')), child('C', v('y'))])],
	steps: [set({ a: -0 }), set({ a: 3, x: 11 }), set({ a: -0, y: 21 }), set({ a: 1 }), set({ b: 2 }), set({ a: -0 })]
});

// ---- content that is created anew ---------------------------------------------------------------

cases.push({
	name: 'change-effects', spec: [CHANGE], description: 'When the key changes, the new content is created with its $effect.pre runs, then the teardowns of the old content run, then the $effects of the new content',
	vars: { k: 1, x: 10, y: 20 }, body: [key('k', v('k'), [p('b', v('x')), child('A', v('k'), [child('B', ['init', 0])]), child('D', v('x'))]), p('s', v('y'))],
	steps: [set({ k: 2 }), set({ x: 11, k: 3 }), set({ y: 21 }), set({ k: 'a', y: 22 })]
});
cases.push({
	name: 'change-two', spec: [CHANGE], description: 'Two key blocks and an if block that change in one flush: each creates its new content before it destroys the old one, and all $effects run at the end',
	vars: { k: 1, x: 10, y: 20 },
	body: [key('k1', v('k'), [child('A', v('k'))]), iff([['x', gt(v('x'), 10)]], [[child('B', v('x'))]], [child('E', v('x'))]), key('k2', add(v('k'), v('x')), [child('D', v('k'))])],
	steps: [set({ k: 2 }), set({ x: 11 }), set({ k: 1, x: 12 }), set({ k: 3, x: 10 }), set({ y: 21 })]
});
cases.push({
	name: 'change-nested', spec: [CHANGE], description: 'A key block inside a key block: when the outer key changes the inner content is created anew once, when the inner key changes the outer content is kept',
	vars: { k: 1, m: 1, x: 10, y: 20 },
	body: [key('outer', v('k'), [p('b', v('m')), key('inner', v('m'), [child('A', v('m')), iff([['x', v('x')]], [[child('B', v('x'))]])])])],
	steps: [set({ m: 2 }), set({ k: 2 }), set({ k: 3, m: 3 }), set({ x: 0 }), set({ x: 11, m: 4 }), set({ k: 4, x: 0 })]
});
cases.push({
	name: 'change-objects', spec: [CHANGE, KSAME], description: 'In runes mode an object is a key like any other: another object with the same contents changes the content, and the same object keeps it',
	vars: { a: new Obj(1, { x: 1 }), n: 0 }, decls: ['const first = a;'], body: [key('k', ['or', gt(v('n'), 5), v('a')], [p('b', ['get', v('a'), 'x']), p('u', v('n'))])],
	steps: [set({ n: 1 }), set({ a: new Obj(2, { x: 1 }) }), set({ n: 2 }), { js: 'a = first;', set: [['a', new Obj(1, { x: 1 })]] }, set({ n: 6 }), set({ n: 7 })]
});
cases.push({
	name: 'change-outro', spec: [CHANGE], modes: ['client', 'hydrate'],
	description: 'When the old content has an outro, the new content is created at once after it; the old one stays, with its effects, and its teardowns run when the outro has finished',
	vars: { k: 1, x: 10, y: 20 }, body: [key('k', v('k'), [el('b', [text(v('k'))], true), child('A', v('k'))]), key('k2', v('k'), [p('s', v('k')), child('D', v('k'))])],
	steps: [set({ k: 2 }), 'finish', set({ x: 11 }), set({ k: 3 }), set({ k: 4 }), 'finish']
});
cases.push({
	name: 'change-outro-nested', spec: [CHANGE], modes: ['client', 'hydrate'],
	description: 'The outro of an element inside a nested block is local: the content of the outer key block is removed at once, that of the inner one after the outro',
	vars: { k: 1, m: 1, x: 10, y: 20 }, body: [key('outer', v('k'), [p('s', v('k')), key('inner', v('m'), [el('b', [text(v('m'))], true), child('A', v('m'))])])],
	steps: [set({ m: 2 }), 'finish', set({ k: 2 }), set({ m: 3 }), 'finish', set({ k: 3 })]
});

// ---- legacy mode --------------------------------------------------------------------------------

const legacyParts = [p('b', v('x')), child('A', v('x'))];
cases.push({
	name: 'legacy-object', spec: [LEGACY], legacy: true, description: 'In legacy mode a key block whose key is an object creates its content anew each time it runs, also for the same object after an assignment to a property or to itself',
	vars: { o: new Obj(1, { p: 1 }), x: 10, y: 20 }, body: [key('k', v('o'), [p('u', ['get', v('o'), 'p']), ...legacyParts])],
	steps: [{ js: 'o.p = 2;', set: [['o', new Obj(1, { p: 2 })]] }, { js: 'o = o;', set: [['o', new Obj(1, { p: 2 })]] }, set({ y: 21 }), set({ o: new Obj(2, { p: 2 }) })]
});
cases.push({
	name: 'legacy-array', spec: [LEGACY], legacy: true, description: 'In legacy mode an array as key is an object: assigning it to itself creates the content anew; null is a primitive and keeps it',
	vars: { o: new Other('arr', 1, '[]'), n: 0, x: 10, y: 20 }, body: [key('k', ['and', gt(v('n'), -1), ['or', gt(v('n'), 5), v('o')]], legacyParts)],
	steps: [{ js: 'o = o;', set: [['o', new Other('arr', 1, '[]')]] }, set({ n: 1 }), set({ o: null }), set({ n: 2 }), set({ n: 6 }), set({ n: 7 }), set({ n: 0, o: undefined })]
});
cases.push({
	name: 'legacy-other', spec: [LEGACY, KSAME], legacy: true, description: 'In legacy mode a function or a primitive that is assigned again keeps the content; only what reads a changed state is updated',
	vars: { f: new Other('fn', 1, '() => {}'), s: 'a', n: NaN, x: 10, y: 20 },
	body: [key('f', v('f'), legacyParts), key('s', ['or', v('n'), v('s')], [p('u', v('x')), child('D', v('s'))]), key('n', ['and', v('s'), v('n')], [p('i', v('y'))])],
	steps: [{ js: 'f = f;', set: [['f', new Other('fn', 1, '')]] }, { js: 's = s; n = n;', set: [['s', 'a'], ['n', NaN]] }, { js: 'f = f; x = 11;', set: [['f', new Other('fn', 1, '')], ['x', 11]] },
		set({ f: new Other('fn', 2, '() => 1') }), set({ n: 0 }), set({ s: 'b', y: 21 }), set({ n: 1 })]
});

// ---- mixed cases --------------------------------------------------------------------------------

/** A generator of pseudorandom numbers (mulberry32). @param {number} seed */
function random(seed) {
	let a = seed >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = Math.imul(a ^ (a >>> 15), a | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return { int: (/** @type {number} */ n) => Math.floor(next() * n), pick: (/** @type {any[]} */ xs) => xs[Math.floor(next() * xs.length)] };
}
for (let i = 0; i < MIXED; i++) {
	const r = random(Number(process.env.PKG_SEED ?? 7) * 1000 + i);
	const names = ['x', 'y', 'a', 'b', 'c'];
	let count = 0;
	/** @returns {E} */
	const expr = (d = 2) => {
		const k = d > 0 ? r.int(7) : 0;
		if (k === 1) return ['not', expr(d - 1)];
		if (k === 2) return ['or', expr(d - 1), expr(d - 1)];
		if (k === 3) return ['and', expr(d - 1), expr(d - 1)];
		if (k === 4) return gt(v(r.pick(names)), r.int(3));
		return v(r.pick(names));
	};
	/** @returns {N[]} */
	const frag = (/** @type {number} */ d) => {
		/** @type {N[]} */
		const out = [];
		for (let j = 1 + r.int(2); j > 0; j--) {
			const k = d > 0 ? r.int(6) : r.int(2);
			const c = count++;
			if (k === 0) out.push(p(r.pick(['b', 'i', 'u', 's']), expr(1), r.int(2) ? expr(1) : undefined));
			else if (k === 1) out.push(comp(`C${c}`, v(r.pick(names)), r.int(2) ? [[`p${c}`, expr(1)]] : [], [p('em', expr(1))], r.int(3) ? [[`e${c}`, expr(1)]] : []));
			else if (k === 2) out.push(comp(`C${c}`, v(r.pick(names)), [[`p${c}`, expr(1)]], frag(d - 1), [[`e${c}`, expr(1)], [`g${c}`, v(r.pick(names))]]));
			else if (k === 3) out.push(key(`k${c}`, expr(1), frag(d - 1)));
			else {
				const n = 1 + r.int(3);
				out.push(iff(Array.from({ length: n }, (_, m) => [`t${c}.${m}`, expr()]), Array.from({ length: n }, () => frag(d - 1)), r.int(3) ? frag(d - 1) : null));
			}
		}
		return out;
	};
	const body = [key('top', expr(1), frag(2)), iff([['u0', expr()], ['u1', expr()]], [frag(2), frag(1)], frag(2))];
	const steps = Array.from({ length: 10 }, () => {
		/** @type {Record<string, any>} */
		const o = {};
		for (let j = 1 + r.int(2); j > 0; j--) o[r.pick(names)] = r.int(4);
		return set(o);
	});
	cases.push({
		name: `mixed-${i}`, spec: [ORDER, AGAIN, SAME, KSAME, CHANGE], description: 'If and key blocks, components and effects nested in each other, with updates chosen by a pseudorandom generator',
		vars: { x: 1, y: 2, a: r.int(3), b: r.int(2), c: r.int(3) }, body, steps
	});
}

// ---- the model ----------------------------------------------------------------------------------

/** @param {Case} c */
function input(c) {
	const names = [...Object.keys(c.vars), ...Object.keys(c.ders ?? {})];
	/** @param {E} e @returns {any} */
	const X = (e) => {
		if (e[0] === 'v') {
			if (!names.includes(e[1])) throw new Error(`${c.name}: no variable ${e[1]}`);
			return ['v', names.indexOf(e[1])];
		}
		if (e[0] === 'lit') return ['lit', value(e[1])];
		if (e[0] === 'get') return ['get', X(e[1]), e[2]];
		return e.map((x) => (Array.isArray(x) ? X(x) : x));
	};
	/** @param {Named[]} xs */
	const P = (xs) => xs.map(([n, e]) => [n, X(e)]);
	/** @param {N} n @returns {any} */
	const T = (n) => {
		switch (n.t) {
			case 'text': return { ...n, e: X(n.e) };
			case 'attr': return { ...n, e: X(n.e) };
			case 'el': return { ...n, kids: n.kids.map(T) };
			case 'comp': return { ...n, init: X(n.init), pre: P(n.pre), kids: n.kids.map(T), effects: P(n.effects) };
			case 'if': return { t: 'if', tests: P(n.tests), frags: n.frags.map((f) => f.map(T)), els: n.els && n.els.map(T) };
			case 'key': return { ...n, legacy: !!c.legacy, e: X(n.e), kids: n.kids.map(T) };
		}
	};
	return {
		legacy: !!c.legacy, vars: Object.values(c.vars).map(value), ders: Object.values(c.ders ?? {}).map(X), body: c.body.map(T),
		steps: c.steps.map((s) => (s === 'finish' ? { finish: true } : { set: s.set.map(([n, x]) => [names.indexOf(n), value(x)]) }))
	};
}
/** @type {{ server: string[], steps: { html: string, log: string[], els: number[], wrote: number[] }[] }[]} */
const outs = JSON.parse(execFileSync(BIN, ['block-log'], { input: JSON.stringify(cases.map(input)), maxBuffer: 1 << 28 }).toString());

// ---- the files ----------------------------------------------------------------------------------

/** The source of an expression; `depth` is that of the components around it. @param {E} e @returns {string} */
function src(e) {
	switch (e[0]) {
		case 'v': return e[1];
		case 'lit': return valueSrc(e[1]);
		case 'init': return e[1] === 0 ? 'initial' : `initial${e[1]}`;
		case 'not': return `!${src(e[1])}`;
		case 'get': return `${src(e[1])}.${e[2]}`;
		default: return `(${src(e[1])} ${{ or: '||', and: '&&', add: '+', gt: '>' }[/** @type {'or'} */ (e[0])]} ${src(e[2])})`;
	}
}

/** The files of a case except test.js. @param {Case} c @returns {Record<string, string>} */
function sources(c) {
	/** @type {Record<string, string>} */
	const files = {};
	const names = [...Object.keys(c.vars), ...Object.keys(c.ders ?? {})];
	/** @type {string[]} */
	const getters = [];
	/** @param {string} n @param {E} e */
	const test = (n, e) => {
		if (!c.getters) return `check('${n}', ${src(e)})`;
		getters.push(`get ${n}() { return check('${n}', ${src(e)}); }`);
		return `tests.${n}`;
	};
	/** @param {N} n @returns {string} */
	const node = (n) => {
		switch (n.t) {
			case 'text': return n.e[0] === 'lit' && typeof n.e[1] === 'string' ? n.e[1] : `{${src(n.e)}}`;
			case 'attr': return '';
			case 'el': return `<${n.tag}${n.kids.map((k) => (k.t === 'attr' ? ` ${k.name}={${src(k.e)}}` : '')).join('')}${n.out ? ' out:slow' : ''}>${n.kids.map(node).join('')}</${n.tag}>`;
			case 'if': return n.tests.map(([t, e], i) => `{${i ? ':else if' : '#if'} ${test(t, e)}}${n.frags[i].map(node).join('')}`).join('') + (n.els ? `{:else}${n.els.map(node).join('')}` : '') + '{/if}';
			case 'key': return `{#key check('${n.name}', ${src(n.e)})}${n.kids.map(node).join('')}{/key}`;
			case 'comp': {
				/** @param {Named} e @param {string} rune */
				const effect = ([nm, e], rune) =>
					`\t${rune}(() => {\n\t\tconsole.log(\`run ${nm} \${initial} \${${src(e)}}\`);\n\t\treturn () => console.log(\`off ${nm} \${initial}\`);\n\t});\n`;
				const kids = n.kids.map(node).join('');
				const uses = [n.init, ...[...n.pre, ...n.effects].map((e) => e[1])].map(src).join(' ') + kids;
				const inner = Object.keys(files).filter((f) => kids.includes(`<${f.slice(0, -7)} `));
				const vars = names.filter((x) => new RegExp(`\\b${x}\\b`).test(uses));
				files[`${n.name}.svelte`] = `<script>\n${inner.map((f) => `\timport ${f.slice(0, -7)} from './${f}';\n`).join('')}\tlet { value, ${[...(/check\(/.test(kids) ? ['check'] : []), ...vars].join(', ')} } = $props();\n\tconst initial = value;\n\tconsole.log('init ${n.name} ' + initial);\n` +
					n.pre.map((e) => effect(e, '$effect.pre')).join('') + n.effects.map((e) => effect(e, '$effect')).join('') + `</script>\n\n${kids}\n`;
				return `<${n.name} value={${src(n.init)}} ${/check\(/.test(kids) ? '{check} ' : ''}${vars.map((x) => `{${x}}`).join(' ')} />`;
			}
		}
	};
	const body = c.body.map(node).join('');
	const lines = [
		...Object.keys(files).filter((f) => body.includes(`<${f.slice(0, -7)} `)).map((f) => `import ${f.slice(0, -7)} from './${f}';`),
		...Object.entries(c.vars).map(([n, x]) => (c.legacy ? `let ${n} = ${valueSrc(x)};` : `let ${n} = $state(${valueSrc(x)});`)),
		...Object.entries(c.ders ?? {}).map(([n, e]) => `let ${n} = $derived(${src(e)});`),
		...(c.decls ?? []),
		'const check = (name, value) => {', '\tconsole.log(name);', '\treturn value;', '};',
		...(c.getters ? ['const tests = {', ...getters.map((g) => `\t${g},`), '};'] : []),
		...(JSON.stringify(c.body).includes('"out":true') ? ['const slow = () => ({ duration: 100 });'] : []),
		'const steps = [', ...c.steps.flatMap((s) => (s === 'finish' ? [] : [`\t() => { ${s.js} },`])), '];',
		'let step = 0;'
	];
	files['main.svelte'] = `<script>\n${lines.map((l) => '\t' + l).join('\n')}\n</script>\n\n<output>${body}</output>\n<button ${c.legacy ? 'on:click' : 'onclick'}={() => steps[step++]()}>next</button>\n`;
	return files;
}

const HEADER =
	'// Generated by tools/lean-packages/09-control-flow-07.js from the Lean model\n' +
	'// (formal/lean/SvelteRender/Pkg09ControlFlow07.lean, Annex D). Do not edit: regenerate.\n' +
	"import { defineTest } from '#harness';\n\n";

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, i) => {
	const { server, steps } = outs[i];
	for (const [f, s] of Object.entries(sources(c))) files.set(`${c.name}/${f}`, s);
	const finish = c.steps.some((s) => s === 'finish');
	const rows = steps.map((s, j) => `\t${JSON.stringify({ ...(j && c.steps[j - 1] === 'finish' ? { finish: true } : {}), ...s })}`);
	files.set(`${c.name}/test.js`, HEADER +
		'/**\n * After the mount and after each step: the content; the log, in which an entry with `?` may be missing; the numbers of\n' +
		' * the elements, which are new for new elements; and the elements in which a text or attribute may be written.\n' +
		' * @type {{ finish?: boolean, html: string, log: string[], els: number[], wrote: number[] }[]}\n */\n' +
		`const steps = [\n${rows.join(',\n')}\n];\n\n` +
		'export default defineTest({\n' +
		`\tspec: ${JSON.stringify(c.spec)},\n\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},\n\tkind: 'runtime',\n` +
		(c.modes ? `\tmodes: ${JSON.stringify(c.modes)},\n` : '') +
		(c.legacy ? '' : '\tcompileOptions: { runes: true },\n') +
		// the legacy runtime that a test of the same process loads changes the comparison of object keys
		(c.name === 'change-objects' ? '\tisolate: true, // a legacy component of another test changes a flag of the whole process (sec-annex-f-key-legacy-flag)\n' : '') +
		`\thtml: ${JSON.stringify(`<output>${steps[0].html}</output><button>next</button>`)},\n\n` +
		`\ttest({ target, assert, flushSync, logs, window${finish ? ', raf' : ''} }) {\n` +
		"\t\tconst output = target.querySelector('output');\n\t\tconst button = target.querySelector('button');\n" +
		'\t\t/** The element of each number. @type {Map<number, Element>} */\n\t\tconst nodes = new Map();\n' +
		'\t\t/** The children of each element that contains only text. @type {Map<Element, Node[]>} */\n\t\tconst texts = new Map();\n' +
		'\t\tconst observer = new window.MutationObserver(() => {});\n' +
		'\t\tobserver.observe(output, { subtree: true, characterData: true, attributes: true });\n' +
		'\t\tsteps.forEach((step, i) => {\n' +
		(finish ? '\t\t\tif (step.finish) raf.tick(i * 1000);\n\t\t\telse if (i) button.click();\n' : '\t\t\tif (i) button.click();\n') +
		'\t\t\tflushSync();\n' +
		'\t\t\tassert.htmlEqual(output.innerHTML, step.html, `content after step ${i}`);\n' +
		'\t\t\tconst log = logs.splice(0);\n' +
		"\t\t\tconst expected = step.log.filter((entry) => entry[0] !== '?' || log.includes(entry.slice(1))).map((entry) => entry.replace('?', ''));\n" +
		'\t\t\tassert.deepEqual(log, expected, `log of step ${i}`);\n' +
		'\t\t\t// an element is the same node exactly when it has the same number\n' +
		"\t\t\tconst elements = [...output.querySelectorAll('*')];\n" +
		'\t\t\tconst before = new Set(nodes.values());\n' +
		'\t\t\telements.forEach((element, j) => {\n' +
		'\t\t\t\tconst old = nodes.get(step.els[j]);\n' +
		'\t\t\t\tif (old) assert.ok(old === element, `<${element.localName}> number ${j} is kept in step ${i}`);\n' +
		'\t\t\t\telse assert.ok(!before.has(element), `<${element.localName}> number ${j} is new in step ${i}`);\n' +
		'\t\t\t\tnodes.set(step.els[j], element);\n' +
		'\t\t\t\tconst children = [...element.childNodes];\n' +
		'\t\t\t\tif (children.some((child) => child.nodeType !== 3)) return;\n' +
		"\t\t\t\tif (old) assert.ok(children.every((child, k) => child === texts.get(element)?.[k]), `the text of <${element.localName}> number ${j} is kept in step ${i}`);\n" +
		'\t\t\t\ttexts.set(element, children);\n\t\t\t});\n' +
		'\t\t\t// nothing else is written, not even with the same text\n' +
		'\t\t\tfor (const { target: node } of observer.takeRecords()) {\n' +
		"\t\t\t\tconst element = node.nodeType === 1 ? node : node.parentElement;\n" +
		'\t\t\t\tconst number = step.els[elements.indexOf(element)];\n' +
		'\t\t\t\tif (number !== undefined) assert.ok(step.wrote.includes(number), `<${element.localName}> is written in step ${i}`);\n' +
		'\t\t\t}\n\t\t});\n\t\tobserver.disconnect();\n\t}' +
		(c.modes ? '\n' : `,\n\n\ttestServer({ assert, logs }) {\n\t\tassert.deepEqual(logs, ${JSON.stringify(server)});\n\t}\n`) +
		'});\n');
});

let bad = 0;
if (check) {
	/** @type {string[]} */
	const have = fs.existsSync(OUT) ? /** @type {string[]} */ (fs.readdirSync(OUT, { recursive: true })).filter((f) => fs.statSync(path.join(OUT, f)).isFile()) : [];
	for (const [f, s] of files) if (!have.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== s) { console.error(`out of date: ${f}`); bad++; }
	for (const f of have) if (!files.has(f)) { console.error(`extra: ${f}`); bad++; }
	console.log(`${cases.length} tests checked, ${bad} differences`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, s] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), s);
	}
	console.log(`${cases.length} tests written`);
}
process.exit(bad ? 1 : 0);
