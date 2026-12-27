#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-12) for the boundary tasks of
 * `<svelte:boundary>` from the Lean model (formal/lean/SvelteAsync/Pkg16SpecialElements12*.lean, `svelte-model
 * pkg-16-special-elements-12`): when a boundary removes its content, calls `transformError` and `onerror` and renders its
 * failed snippet, and where the exceptions of these functions go.
 *
 * A test mounts a component and performs operations; after each it compares one list: what user code logged (effects and
 * their teardowns, `transformError`, `onerror` with its arguments and the document at that time), the exception that left the
 * operation, and the document. An element is `#n`, where n is its place in the order in which the elements first
 * appear in a logged document; a reset function is `reset n`, by the order in which the program received them.
 *
 *   node tools/lean-packages/16-special-elements-12.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model. PKG_FUZZ=<first seed>,<count> and PKG_OUT=<directory> write random
 * tests to another directory instead.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-16-special-elements-12';
const OUT = process.env.PKG_OUT ?? path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const [REMOVE, ONERROR, ONLY, H_THROWS, FAILED, READ, FALSY, F_THROWS, F_EFFECT, TIMING, DESTROYED, TRANSFORM, T_THROWS, T_REJECTS, FORK] = [
	'remove-content', 'onerror', 'onerror-only', 'onerror-throws', 'failed', 'failed-read', 'failed-falsy', 'failed-throws', 'failed-effect-error',
	'timing', 'destroyed-before-handled', 'transform-error', 'transform-error-throws', 'transform-error-rejects', 'fork-deferred'
].map((x) => `svelte-boundary.${x}`);

/**
 * See the header of Pkg16SpecialElements12Exe.lean. Variables 0 to 2 are state, a to c; 3 and 4 are not reactive, x and y.
 * @typedef {[string, number, string | null]} Fn
 * @typedef {[number, string][]} Sets
 * @typedef {'null' | 'falsy' | 'junk' | { name: string, set?: Sets, unmount?: true, throw?: string } | ['?', number, string, any, any]} Handler
 * @typedef {'falsy' | 'junk' | number | ['?', number, string, any, any]} Failed
 * @typedef {['lit', string] | ['err'] | ['text' | 'pre' | 'effect', Fn] | ['el', string, Node[]] | ['if', number, string, string | null, Node[]] | ['bnd', Handler, Failed, Node[][], Node[]]} Node
 * @typedef {['write', Sets] | ['flush'] | ['micro'] | ['settle', number, 'ok' | 'error', string] | ['reset', number] | ['fork', Sets] | ['commit', number] | ['discard', number] | ['unmount']} Op
 * @typedef {{ set?: Sets, val?: string, throw?: string, wait?: true }} Result
 * @typedef {{ name: string, spec: string[], what: string, template: Node[], env?: string, transform?: Record<string, Result>, ops: Op[], async?: boolean, falsy?: string }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {Case} x */
const add = (x) => cases.push(x);

const [A, B, C, X, Y] = [0, 1, 2, 3, 4];
/** @param {string} s @returns {Node} */
const lit = (s) => ['lit', s];
/** @param {string} l @param {number} i @param {string | null} [boom] @returns {Node} */
const text = (l, i, boom = null) => ['text', [l, i, boom]];
/** @param {string} l @param {number} i @param {string | null} [boom] @returns {Node} */
const pre = (l, i, boom = null) => ['pre', [l, i, boom]];
/** @param {string} l @param {number} i @param {string | null} [boom] @returns {Node} */
const effect = (l, i, boom = null) => ['effect', [l, i, boom]];
/** @param {string} tag @param {...Node} kids @returns {Node} */
const el = (tag, ...kids) => ['el', tag, kids];
/** @param {number} i @param {string} v @param {Node[]} kids @param {string | null} [boom] @returns {Node} */
const when = (i, v, kids, boom = null) => ['if', i, v, boom, kids];
/** @param {string} name @param {{ set?: Sets, unmount?: true, throw?: string }} [does] @returns {Handler} */
const fn = (name, does = {}) => ({ name, ...does });
/** @param {Handler} onerror @param {Failed} failed @param {Node[][]} snippets @param {...Node} kids @returns {Node} */
const bnd = (onerror, failed, snippets, ...kids) => ['bnd', onerror, failed, snippets, kids];
/** A failed snippet that shows its arguments. @param {string} n @param {...Node} more @returns {Node[]} */
const shows = (n, ...more) => [el('i', lit(`${n} `), ['err'], ...more)];
/** @param {...[number, string]} s @returns {Op[]} */
const set = (...s) => [['write', s], ['flush']];
/** @type {Op} */ const FLUSH = ['flush'];
/** @type {Op} */ const MICRO = ['micro'];

// ---- the order of the steps ----------------------------------------------------------------------
// Annex E: whether an effect that is new outside a flush runs before the boundary tasks that are queued then, so such effects are
// not in a component whose creation throws
add({
	name: 'timing', spec: [TIMING, REMOVE, ONERROR, FAILED],
	what: 'when mount returns after an exception of the creation of the content, the content is removed, and neither onerror nor the failed snippet has run; both have when flushSync returns; in an update they run after the effects of the flush, in the order in which the boundaries took their exceptions',
	template: [
		el('p', lit('p')), bnd(fn('h1'), 0, [shows('one')], el('b', text('t1', A)), pre('p1', A), text('t2', A, '0')), pre('between', A), bnd(fn('h2'), 0, [shows('two')], text('t3', A, '0')),
		when(A, '1', [bnd(fn('h3'), 0, [shows('three')], effect('e', A, '1'), lit('content')), effect('new', A), bnd(fn('h4'), 0, [shows('four')], el('b', text('t4', B, '0')))]), pre('last', A)
	],
	ops: [FLUSH, FLUSH, ...set([A, '1'])]
});
add({
	name: 'timing-microtask', spec: [TIMING, REMOVE, ONERROR, FAILED],
	what: 'without flushSync, onerror and the failed snippet run in a microtask, for an exception of the creation and for one of an update',
	template: [bnd(fn('h1'), 0, [shows('one')], text('t1', A, '0')), bnd(fn('h2'), 0, [shows('two')], el('b', text('t2', A, '1')), pre('p', A)), text('rest', A)],
	ops: [MICRO, ['write', [[A, '1']]], MICRO]
});
add({
	name: 'remove-content', spec: [REMOVE, TIMING, ONERROR, FAILED],
	what: 'when onerror is called, the content is not in the document and the teardown functions of all its effects have run: those of nested blocks, elements and boundaries, of their failed snippets, and of a run before the one that throws; the effects after the boundary run before onerror is called',
	template: [
		el('p', lit('before')),
		bnd(fn('h'), 0, [shows('failed', effect('in-failed', A))],
			pre('p', A), effect('e', B), el('b', lit('b'), effect('in-element', A), when(B, '0', [pre('in-if', B), lit('if')])), bnd('null', 'falsy', [], el('u', effect('in-boundary', B))),
			bnd(fn('inner'), 0, [shows('inner', effect('in-inner-failed', B))], text('t', C, '1')), effect('throws', A, '1'), effect('not-again', A)),
		effect('after', A), el('p', lit('after'))
	],
	ops: [FLUSH, ...set([C, '1']), ...set([A, '1']), ['unmount']]
});
// the algorithms of the specification let a reset function create content next to a task in progress; the content that threw stays away
add({
	name: 'reset-during-task', spec: [REMOVE, ONERROR, FAILED],
	what: 'a reset function of an earlier exception that is called while the thenable of transformError is pending creates new content; the failed snippet that threw stays removed, and when the thenable is fulfilled, onerror and the new failed snippet get the new value and a new reset function',
	template: [el('p', lit('before')), bnd(fn('h'), 0, [shows('failed', text('v', B, '1'), effect('in-failed', C))], el('b', text('t1', A, '1')), pre('p', C)), el('p', lit('after'))],
	transform: { 'v!': { wait: true } },
	ops: [FLUSH, ...set([A, '1']), ...set([B, '1']), ['write', [[A, '0'], [B, '0']]], FLUSH, ['reset', 0], FLUSH, ['settle', 0, 'ok', 'V'], FLUSH]
});
// ---- onerror and failed --------------------------------------------------------------------------
add({
	name: 'onerror', spec: [ONERROR, FAILED, ONLY, REMOVE],
	what: 'onerror is called once for each exception, with the exception and a reset function; the failed snippet gets the same two; the reset function creates the content of this boundary anew, and an exception of the new content gives another reset function',
	template: [
		bnd(fn('h1'), 0, [shows('one')], el('b', text('t1', A, '1')), effect('e1', B)), bnd(fn('h2'), 'falsy', [], el('b', text('t2', A, '1'))), bnd('null', 0, [shows('three')], when(A, '0', [el('u')], '1')),
		el('p', text('rest', A))
	],
	ops: [FLUSH, ...set([A, '1']), ['reset', 0], FLUSH, ['write', [[A, '0']]], ['reset', 1], ['reset', 3], FLUSH, ['reset', 2], FLUSH, ...set([B, '1'])]
});
for (const [n, falsy] of /** @type {const} */ ([['', 'false'], ['-empty', "''"]]))
	add({
		name: `nothing-to-render${n}`, spec: [FALSY, ONLY, REMOVE, ONERROR], falsy,
		what: `when failed is falsy (${falsy}) or not given, onerror is called, the content is removed, nothing is in its place, and the exception goes no further`,
		template: [bnd(fn('outer'), 0, [shows('outer')], el('p', lit('p')), bnd(fn('h1'), 'falsy', [], el('b', text('t1', A, '1')), effect('e1', A)), el('q', text('q', A)), bnd(fn('h2'), ['?', X, '1', 0, 'falsy'], [shows('no')], effect('e2', A, '1'), el('u')))],
		ops: [FLUSH, ...set([A, '1']), ...set([A, '2'])]
	});
add({
	name: 'failed-read', spec: [READ, FAILED, FALSY],
	what: 'the value of failed is that of the time at which the boundary takes the exception: what transformError or onerror write to a variable that the attribute reads has no effect; a write before the exception has',
	template: [
		bnd(fn('h1', { set: [[X, '1']] }), ['?', X, '1', 0, 'falsy'], [shows('no')], text('t1', A, '1')),
		bnd(fn('h2', { set: [[X, '2']] }), ['?', X, '2', 0, 1], [shows('no')  , shows('second')], text('t2', B, '1')),
		bnd(fn('h3'), ['?', Y, '1', 'falsy', 0], [shows('third')], effect('t3', C, '1')),
		bnd(fn('h4'), ['?', Y, '1', 0, 'falsy'], [shows('fourth')], text('t4', B, '2'))
	],
	transform: { 't3!': { set: [[Y, '1']], val: 'T3' } },
	ops: [FLUSH, ...set([A, '1']), ...set([B, '1']), ...set([C, '1']), ...set([B, '2'])]
});
add({
	name: 'onerror-throws', spec: [H_THROWS, REMOVE, ONERROR],
	what: 'an exception of onerror, or the TypeError of its call when it is neither nullish nor a function, goes to the next boundary around it that is able to handle errors; the failed snippet of the first boundary is not rendered, also when what onerror wrote would',
	template: [
		bnd(fn('a1'), 0, [shows('A')], el('p', lit('p')), effect('e', B), bnd('null', 'falsy', [], el('q', bnd(fn('h1', { throw: 'x1', set: [[B, '1']] }), 0, [shows('no', pre('no', A))], text('t1', A, '1'))))),
		bnd('null', 0, [shows('B')], bnd('junk', 0, [shows('no')], text('t2', A, '1'))), bnd(fn('a3'), 'falsy', [], bnd('falsy', 0, [shows('no')], effect('t3', A, '1'))),
		bnd(fn('a4'), 0, [shows('D')], bnd(fn('h4', { throw: 'x4' }), 0, [shows('no')], bnd(fn('h5', { throw: 'x5' }), 'falsy', [], text('t4', A, '1')))), el('p', text('rest', B))
	],
	ops: [FLUSH, ...set([A, '1'])]
});
for (const [n, h, what] of /** @type {[string, Handler, string][]} */ ([['', fn('h', { throw: 'again' }), 'an exception of onerror'], ['-type', 'junk', 'the TypeError of the call of an onerror that is no function']]))
	add({
		name: `onerror-throws-uncaught${n}`, spec: [H_THROWS],
		what: `${what}, with no boundary around it that is able to handle errors, leaves flushSync; the content is removed and the failed snippet is not rendered`,
		template: [bnd('null', 'falsy', [], el('p', lit('p')), bnd(h, 0, [shows('no')], text('t', A, '1')))], ops: [FLUSH, ...set([A, '1'])]
	});
add({
	name: 'failed-throws', spec: [F_THROWS, FAILED],
	what: 'an exception thrown while the failed snippet is rendered, by an expression, a block, the first run of an $effect.pre, or the call of a failed that is no function, goes to the next boundary around it, and not to the boundary itself; effects of the snippet that ran are torn down; a boundary in the snippet takes its own',
	template: [
		.../** @type {[Failed, Node[]][]} */ ([[0, [el('i', lit('no'), pre('p', B)), when(B, '0', [pre('q', B), text('t', B, '0')])]], [0, [pre('p', B, '0')]], [0, [when(B, '1', [], '0')]], ['junk', []]]).map(([f, snippet], i) =>
			bnd(fn(`around${i}`), 0, [shows(`${i}`)], bnd('null', 'falsy', [], el('p', lit('p')), bnd(fn(`h${i}`), f, [snippet], text(`t${i}`, A, '1'))))
		),
		bnd(fn('around'), 0, [shows('no')], bnd(fn('h'), 0, [[el('i', ['err']), bnd(fn('in-snippet'), 0, [shows('inner')], text('u', B, '0'))]], effect('t', A, '1')))
	],
	ops: [FLUSH, ...set([A, '1'])]
});
add({
	name: 'failed-throws-uncaught', spec: [F_THROWS], what: 'with no other boundary, an exception of the rendering of the failed snippet leaves flushSync',
	template: [el('p', lit('p')), bnd(fn('h'), 0, [[el('i'), text('u', B, '0')]], text('t', A, '1'))], ops: [FLUSH, ...set([A, '1'])]
});
add({
	name: 'failed-effect-error', spec: [F_EFFECT, ONERROR, FAILED, REMOVE],
	what: 'an exception in the failed snippet after it was rendered, by the first run of an effect, a later run of an $effect.pre, an expression or a block, goes to the same boundary: the snippet is destroyed, onerror is called again, with a new reset function, and the snippet consists of new elements',
	template: [
		bnd(fn('around'), 0, [shows('no')], el('p', lit('p')),
			bnd(fn('h', { set: [[B, '0'], [C, '1']] }), 0, [shows('failed', pre('pre', B, '2'), effect('effect', C, '0'), el('b', text('text', B, '1')), when(B, '0', [lit('if')], '3'))], text('t', A, '1')))
	],
	ops: [FLUSH, ...set([A, '1']), ...set([B, '1']), ...set([B, '2']), ...set([B, '3'])]
});
// ---- transformError ------------------------------------------------------------------------------
add({
	name: 'transform-error', spec: [TRANSFORM, ONERROR, FAILED, TIMING],
	what: 'onerror and the failed snippet get the result of transformError, or the fulfillment value of a thenable once it is fulfilled, and nothing runs before; transformError is called for each boundary, also a nested one, after the content was removed',
	template: [
		bnd(fn('h1'), 0, [shows('one')], text('t1', A, '1'), effect('e1', A)), bnd(fn('h2'), 0, [shows('two')], effect('e2', B), el('b', text('t2', A, '1'))),
		bnd('null', 'falsy', [], bnd('null', 0, [shows('three')], text('t3', A, '1'))), text('rest', B)
	],
	transform: { 't1!': { val: 'T1' }, 't2!': { wait: true }, 't3!': { wait: true } },
	ops: [FLUSH, ...set([A, '1']), MICRO, ...set([B, '1']), ['settle', 1, 'ok', 'T3'], ['settle', 0, 'ok', 'T2'], FLUSH]
});
add({
	name: 'transform-error-throws', spec: [T_THROWS, TRANSFORM],
	what: 'an exception of transformError goes to the next boundary around it that is able to handle errors, which applies transformError to it in turn; onerror is not called and the failed snippet is not rendered',
	template: [bnd(fn('a1'), 0, [shows('A')], bnd(fn('a2'), 0, [shows('no')], bnd('falsy', 'falsy', [], bnd(fn('h'), 0, [shows('no')], text('t', A, '1'))))), bnd(fn('b1'), 0, [shows('no')], text('u', B, '1'))],
	transform: { 't!': { throw: 'x' }, x: { throw: 'y', set: [[C, '1']] }, y: { val: 'Y' }, 'u!': { throw: 'z' } },
	ops: [FLUSH, ...set([A, '1']), ...set([B, '1'])]
});
add({
	name: 'transform-error-rejects', spec: [T_REJECTS, TRANSFORM],
	what: 'the rejection reason of the thenable that transformError returned goes to the next boundary around it, as an exception of transformError does, or to no boundary; onerror is not called and the failed snippet is not rendered',
	template: [bnd(fn('a1'), 0, [shows('A')], bnd('null', 'falsy', [], bnd(fn('h'), 0, [shows('no')], text('t', A, '1')))), bnd(fn('b1'), 0, [shows('no')], text('u', B, '1'))],
	transform: { 't!': { wait: true }, x: { val: 'X' }, 'u!': { wait: true } },
	ops: [FLUSH, ...set([A, '1']), ['settle', 0, 'error', 'x'], FLUSH, ...set([B, '1']), ['settle', 0, 'error', 'y'], FLUSH]
});
// ---- destroyed boundaries ------------------------------------------------------------------------
add({
	name: 'destroyed-before-handled', spec: [DESTROYED, REMOVE],
	what: 'a boundary that was destroyed after it took an exception does nothing more for it: because a boundary around it took a later exception, or because a block removed it while the thenable of transformError was pending, whether that is then fulfilled or rejected',
	template: [
		bnd(fn('outer'), 0, [shows('outer')], bnd(fn('inner'), 0, [shows('no')], text('t1', A, '1')), text('t2', A, '1')),
		bnd(fn('around'), 0, [shows('no')], when(B, '0', [bnd(fn('h1'), 0, [shows('no')], text('u1', A, '1')), bnd(fn('h2'), 0, [shows('no')], effect('u2', A, '1')), effect('e', A)]), el('p', text('rest', B)))
	],
	transform: { 'u1!': { wait: true }, 'u2!': { wait: true } },
	ops: [FLUSH, ...set([A, '1']), ...set([B, '1']), ['settle', 0, 'ok', 'U1'], FLUSH, ['settle', 0, 'error', 'U2'], FLUSH, MICRO]
});
add({
	name: 'destroyed-unmount', spec: [DESTROYED],
	what: 'after an unmount, the boundary task that is queued does nothing: transformError and onerror are not called',
	template: [bnd(fn('h'), 0, [shows('no')], text('t', A, '0')), pre('p', A), effect('e', A)], transform: {}, ops: [['unmount'], FLUSH, MICRO]
});
for (const [n, does, what] of /** @type {[string, { unmount: true, throw?: string }, string][]} */ ([['', { unmount: true }, ''], ['-throws', { unmount: true, throw: 'x' }, ' and throws']]))
	add({
		name: `onerror-unmounts${n}`, spec: [DESTROYED, FAILED, ...(n ? [H_THROWS] : [])],
		what: `an onerror that unmounts the component${what}: the failed snippet is not rendered, and nothing goes to the boundary around it`,
		template: [bnd(fn('around'), 0, [shows('no')], effect('e', B), bnd(fn('h', does), 0, [shows('no')], text('t', A, '1')))], ops: [FLUSH, ...set([A, '1'])]
	});
// ---- forks ---------------------------------------------------------------------------------------
/** @type {Node[]} */
const branches = [
	bnd(fn('h1'), 0, [shows('one')], el('b', lit('b')), bnd('null', 'falsy', [], when(A, '1', [text('t1', A, '1')])), effect('e1', B)),
	bnd(fn('h2'), 0, [shows('two')], el('u', when(B, '0', [lit('u')], '1'))), when(A, '1', [el('q', lit('q')), bnd(fn('h3'), 0, [shows('three')], text('t3', A, '1'))]), effect('e', C), el('p', text('rest', C))
];
add({
	name: 'fork', spec: [FORK, TIMING], async: true,
	what: 'exceptions of new content in a fork are not handled while the fork is pending, also when other state changes, and never if it is discarded; when it is committed, each boundary that exists then handles its exception once',
	template: branches,
	ops: [FLUSH, ['fork', [[A, '1']]], MICRO, FLUSH, ...set([C, '1']), ['discard', 0], MICRO, ...set([C, '2']), ['fork', [[A, '1'], [B, '1']]], MICRO, ['commit', 1]]
});
add({
	name: 'fork-destroyed', spec: [FORK, DESTROYED], async: true,
	what: 'a boundary that has been destroyed when the fork is committed does not handle the exception of the fork',
	template: [when(C, '0', [el('p', lit('p')), bnd(fn('h1'), 0, [shows('one')], when(A, '1', [text('t1', A, '1')]))]), bnd(fn('h2'), 'falsy', [], el('b', lit('b')), when(A, '1', [lit('no')], '1'))],
	ops: [FLUSH, ['fork', [[A, '1']]], MICRO, ...set([C, '1']), ['commit', 0]]
});

// ---- random components ---------------------------------------------------------------------------
/** @param {number} seed */
function rng(seed) {
	let s = seed >>> 0;
	return () => {
		s = (s + 0x6d2b79f5) >>> 0;
		let t = s;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
/** A random component; the operations are chosen while the model runs. @param {number} seed @returns {Case} */
function random(seed) {
	const r = rng(seed * 7919);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[Math.floor(r() * xs.length)];
	let n = 0;
	/** @type {Record<string, Result>} */
	const transform = {};
	/** @param {string} x */
	const thrown = (x) => {
		const k = r();
		if (k < 0.1) transform[x] = { throw: `T${x}` };
		else if (k < 0.3) transform[x] = { wait: true };
		else if (k < 0.5) transform[x] = { val: `T${x}`, ...(r() < 0.3 ? { set: [[pick([X, Y]), pick(['0', '1'])]] } : {}) };
		return x;
	};
	/** @param {string} kind @param {number} p @returns {Fn} */
	const func = (kind, p) => {
		const label = `${kind}${n++}`;
		if (r() >= p) return [label, pick([A, B, C]), null];
		thrown(`${label}!`);
		return [label, pick([A, B, C]), pick(['1', '2', '3'])];
	};
	// the properties read only variables that are not reactive: Annex E
	/** @returns {Handler} */
	const handler = () => {
		const k = r();
		if (k < 0.2) return 'null';
		if (k < 0.25) return pick(/** @type {Handler[]} */ (['falsy', 'junk']));
		if (k < 0.32) return ['?', pick([X, Y]), '0', handler(), handler()];
		const name = `h${n++}`;
		/** @type {Handler} */
		const h = { name };
		if (r() < 0.3) h.set = [[pick([A, B, C, X, Y]), pick(['0', '0', '1', '2'])]];
		if (r() < 0.12) h.throw = thrown(`x${name}`);
		if (r() < 0.03) h.unmount = true;
		return h;
	};
	/** @param {number} depth @param {boolean} ev @returns {Node[]} */
	const nodes = (depth, ev) => Array.from({ length: depth === 0 ? 3 : 1 + Math.floor(r() * 3) }, () => {
		const k = r();
		if (depth > 4 || k < 0.2) return ['text', func('t', 0.4)];
		if (k < 0.3) return ev ? ['err'] : lit(`l${n++}`);
		if (k < 0.4) return ['pre', func('p', 0.3)];
		if (k < 0.55) return ['effect', func('e', 0.3)];
		if (k < 0.65) return ['el', pick(['b', 'u', 's']), nodes(depth + 1, ev)];
		if (k < 0.78) return when(pick([A, B, C]), pick(['0', '1']), nodes(depth + 1, ev), r() < 0.2 ? '2' : null);
		/** @type {() => Failed} */
		const failed = () => (r() < 0.25 ? 'falsy' : r() < 0.05 ? 'junk' : r() < 0.15 ? ['?', pick([X, Y]), '0', failed(), failed()] : pick([0, 1]));
		return ['bnd', handler(), failed(), [[['err'], ...nodes(depth + 2, true)], [['err'], ...nodes(depth + 2, true)]], nodes(depth + 1, ev)];
	});
	const template = nodes(0, false);
	/** @type {Case} */
	const x = { name: `random-${seed}`, spec: [REMOVE, ONERROR, FAILED, TIMING, F_THROWS, F_EFFECT, H_THROWS, TRANSFORM, DESTROYED], what: `a random component with boundaries (seed ${seed})`, template, transform, ops: [], falsy: pick(['false', '0', "''"]) };
	/** @type {Set<number>} */
	const used = new Set();
	for (let i = 0; i < 9; i++) {
		const all = steps(x);
		const last = all.at(-1);
		// see the note on Annex E above
		if (x.ops.at(-2)?.[0] === 'reset' && all.at(-2).queued) {
			x.ops.pop();
			break;
		}
		if (last.log.some((/** @type {any[]} */ e) => e[0] === 'threw')) break;
		const k = r();
		/** @type {Op[]} */
		let ops = i === 0 ? [pick([FLUSH, MICRO])] : [['write', [[pick([A, B, C, A, B, C, X, Y]), pick(['0', '1', '2', '3'])]]], pick([FLUSH, FLUSH, MICRO])];
		if (i && last.pending && k < 0.5) ops = [['settle', Math.floor(r() * last.pending), r() < 0.7 ? 'ok' : 'error', `s${i}`], FLUSH];
		// a reset function that is called while its boundary has a task in progress: not compared
		else if (i && !last.pending && !last.queued && last.resets && k < 0.4) {
			const n = Math.floor(r() * last.resets);
			if (used.has(n)) continue;
			used.add(n);
			ops = [['reset', n], pick([FLUSH, MICRO])];
		}
		else if (i && k > 0.97) ops = [['unmount'], FLUSH];
		x.ops.push(...ops);
	}
	// an exception that leaves a microtask cannot be compared
	if (x.ops.at(-1)?.[0] === 'micro' && steps(x).at(-1).log.some((/** @type {any[]} */ e) => e[0] === 'threw')) x.ops.splice(-1, 1, FLUSH);
	return x;
}

// ---- the model ----------------------------------------------------------------------------------
/** @param {Case} x @returns {any[]} */
function steps(x) {
	const ops = x.ops.flatMap((op) => (op[0] === 'commit' ? [op, MICRO] : [op]));
	const input = { template: x.template, env: values(x), ops, ...(x.transform ? { transform: x.transform } : {}) };
	const out = JSON.parse(execFileSync(BIN, [KEY.replace('90-formal-', '')], { input: JSON.stringify(input), encoding: 'utf8', stdio: ['pipe', 'pipe', 'ignore'], maxBuffer: 1 << 28 })).steps;
	const result = [out.shift()];
	let resets = 0;
	for (const op of x.ops) {
		const one = out.shift();
		if (op[0] === 'commit') {
			const two = out.shift();
			result.push({ ...two, log: [...one.log, ...two.log] });
		} else result.push(one);
	}
	for (const s of result) {
		if (!x.transform) s.log = s.log.filter((/** @type {any[]} */ e) => e[0] !== 'transform');
		for (const e of s.log) if (e[0] === 'onerror') resets = Math.max(resets, e[3] + 1);
		s.resets = resets;
	}
	return result;
}
/** The values of the variables at the start. @param {Case} x */
function values(x) {
	return [...(x.env ?? '00000')];
}

if (process.env.PKG_FUZZ) {
	cases.length = 0;
	const [first, count] = process.env.PKG_FUZZ.split(',').map(Number);
	for (let i = 0; i < count; i++) {
		try {
			add(random(first + i));
		} catch {
			// a flush that does not end
		}
	}
} else for (const seed of [401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428]) add(random(seed));

/** The lists after the mount and after each operation. @param {Case} x @returns {string[][]} */
function lists(x) {
	/** @type {number[]} */
	const seen = [];
	/** @param {any[]} nodes @returns {string} */
	const dump = (nodes) => nodes.map((n) => {
		if (typeof n === 'string') return n;
		if ('err' in n) return `${n.err}, reset ${n.reset}`;
		if (!seen.includes(n.id)) seen.push(n.id);
		return `<${n.tag}#${seen.indexOf(n.id) + 1}>${dump(n.kids)}</${n.tag}>`;
	}).join('');
	return steps(x).map((s) => [
		...s.log.map((/** @type {any[]} */ e) => (e[0] === 'onerror' ? `${e[1]}(${e[2]}, reset ${e[3]}) in ${dump(e[4])}` : `${e[0]} ${e[1]}`)),
		dump(s.dom)
	]);
}

// ---- the Svelte program -------------------------------------------------------------------------
/** A string literal. @param {string} s */
const str = (s) => `'${s.replaceAll('\\', '\\\\').replaceAll("'", "\\'")}'`;
const NAMES = 'abcxy';
/** @param {number} i */
const variable = (i) => (i < X ? `source.${NAMES[i]}` : `plain.${NAMES[i]}`);
/** @param {Sets} s */
const object = (s) => `{ ${s.map(([i, v]) => `${NAMES[i]}: ${str(v)}`).join(', ')} }`;

/** @param {Case} x */
function app(x) {
	/** @param {Handler} h @returns {string} */
	const handler = (h) => {
		if (Array.isArray(h)) return `${variable(h[1])} === ${str(h[2])} ? ${handler(h[3])} : ${handler(h[4])}`;
		if (typeof h === 'string') return h === 'null' ? 'null' : h === 'falsy' ? x.falsy ?? 'false' : "'junk'";
		const does = [...(h.set ? [`set: ${object(h.set)}`] : []), ...(h.unmount ? ['unmount: true'] : []), ...(h.throw ? [`error: ${str(h.throw)}`] : [])];
		return `handler(${str(h.name)}${does.length ? `, { ${does.join(', ')} }` : ''})`;
	};
	/** @param {Failed} f @param {(k: number) => string} name @returns {string} */
	const failed = (f, name) => {
		if (Array.isArray(f)) return `${variable(f[1])} === ${str(f[2])} ? ${failed(f[3], name)} : ${failed(f[4], name)}`;
		return f === 'falsy' ? x.falsy ?? 'false' : f === 'junk' ? "'junk'" : name(f);
	};
	let count = 0;
	/** @param {Fn} f */
	const call = ([label, i, boom]) => `f(${str(label)}, ${variable(i)}${boom === null ? '' : `, ${str(boom)}`})`;
	/** @param {Node[]} ns @returns {string} */
	const markup = (ns) => ns.map((n) => {
		switch (n[0]) {
			case 'lit': return n[1];
			case 'err': return '{str(error)}, reset {number(reset)}';
			// a block around each expression, so that each is an effect of its own
			case 'text': return `{#if true}{${call(n[1])}}{/if}`;
			case 'pre': return `<Pre f={() => ${call(n[1])}} />`;
			case 'effect': return `<Effect f={() => ${call(n[1])}} />`;
			case 'el': return `<${n[1]}>${markup(n[2])}</${n[1]}>`;
			case 'if': return `{#if is(${variable(n[1])}, ${str(n[2])}${n[3] === null ? '' : `, ${str(n[3])}`})}${markup(n[4])}{/if}`;
			case 'bnd': {
				const id = ++count;
				const snippets = n[3].map((k, i) => `{#snippet s${id}_${i}(error, reset)}${markup(k)}{/snippet}`).join('');
				return `${snippets}<svelte:boundary onerror={${handler(n[1])}} failed={${failed(n[2], (k) => `s${id}_${k}`)}}>${markup(n[4])}</svelte:boundary>`;
			}
		}
	}).join('');
	const body = markup(x.template);
	const lib = ['f', 'handler', 'is', 'number', 'plain', 'source', 'str'].filter((w) => new RegExp(`(?<![\\w.'<])${w}(?=[(.])`).test(body));
	const imports = [`import { ${lib.join(', ')} } from './lib.svelte.js';`, ...['Pre', 'Effect'].filter((c) => body.includes(`<${c} `)).map((c) => `import ${c} from './${c}.svelte';`)];
	return `<script>\n${imports.map((l) => `\t${l}\n`).join('')}</script>\n\n${body}\n`;
}

/** @param {string} rune */
const EFFECT = (rune) => `<script>
	import { run } from './lib.svelte.js';
	let { f } = $props();
	${rune}(() => run(f));
</script>
`;

/** @param {Case} x */
const lib = (x) => `// Generated by tools/lean-packages/16-special-elements-12.js. Do not edit: regenerate.
import { flushSync${x.async ? ', fork' : ''}, mount, unmount } from 'svelte';

/** The variables: state, and an object that is not reactive. */
export const source = $state(${object(values(x).slice(0, X).map((v, i) => [i, v]))});
export const plain = ${object(values(x).slice(X).map((v, i) => [X + i, v]))};
function write(values) {
	for (const [name, value] of Object.entries(values)) (name in plain ? plain : source)[name] = value;
}

const exception = (name) => Object.assign(new Error(name), { name });
/** The function of an expression or an effect. */
export function f(label, value, boom) {
	if (value === boom) throw exception(\`\${label}!\`);
	return \`\${label}:\${value}\`;
}
/** A condition. */
export function is(value, wanted, boom) {
	if (value === boom) throw exception('if!');
	return value === wanted;
}
export const str = (error) => (error instanceof Error ? error.name : error);

let calls = [];
/** Runs the function of an effect. A second call of the same teardown function, a defect of the reference, is not logged (Annex F). */
export function run(f) {
	let value = f();
	calls.push(\`ran \${value}\`);
	return () => {
		if (value) calls.push(\`cleanup \${value}\`);
		value = '';
	};
}

/** The reset functions, in the order in which this module gets them. */
const resets = [];
export function number(reset) {
	if (!resets.includes(reset)) resets.push(reset);
	return resets.indexOf(reset);
}

let app, target;
export const handler = (name, does = {}) => (...args) => {
	calls.push(\`\${name}(\${str(args[0])}, reset \${number(args[1])}\${args.length === 2 ? '' : \` and \${args.length} arguments\`}) in \${dump(target)}\`);
	write(does.set ?? {});
	if (does.unmount) unmount(app);
	if (does.error) throw exception(does.error);
};
${x.transform ? `
/** What \`transformError\` does with an exception, by its name. */
const results = {${Object.entries(x.transform).map(([k, r]) => ` ${str(k)}: { ${[...(r.set ? [`set: ${object(r.set)}`] : []), ...(r.val !== undefined ? [`value: ${str(r.val)}`] : []), ...(r.throw !== undefined ? [`error: ${str(r.throw)}`] : []), ...(r.wait ? ['wait: true'] : [])].join(', ')} }`).join(',')} };
/** The callbacks given to the thenables that have not settled. */
const pending = [];
function transformError(error) {
	calls.push(\`transform \${str(error)}\`);
	const result = results[str(error)] ?? { value: error };
	write(result.set ?? {});
	if (result.error) throw exception(result.error);
	return result.wait ? { then: (...callbacks) => void pending.push(callbacks) } : result.value;
}
` : ''}
/** The number of an element: its place in the order in which this function gets the elements. */
const ids = new Map();
function id(element) {
	if (!ids.has(element)) ids.set(element, ids.size + 1);
	return ids.get(element);
}
const dump = (parent) =>
	[...parent.childNodes].map((n) => (n instanceof Text ? n.data : n instanceof Element ? \`<\${n.localName}#\${id(n)}>\${dump(n)}</\${n.localName}>\` : '')).join('');

/** Performs an operation; the result is what happened since the last one, and the document. */
function perform(fn) {
	try {
		fn();
	} catch (error) {
		calls.push(\`threw \${str(error)}\`);
	}
	return calls.splice(0).concat(dump(target));
}
async function microtasks() {
	for (let i = 0; i < 20; i++) await null;
}
${x.async ? 'const forks = [];\n' : ''}
export const start = (App) => perform(() => {
	target = document.createElement('div');
	app = mount(App, { target${x.transform ? ', transformError' : ''} });
});
/** The operations. */
export const ops = {
	write: (values) => perform(() => write(values)),
	flush: () => perform(flushSync),
	micro: async () => (await microtasks(), perform(() => {})),
	reset: (k) => perform(() => resets[k]()),
	unmount: () => perform(() => unmount(app))${x.transform ? `,
	settle: (k, how, value) => perform(() => pending.splice(k, 1)[0][how === 'ok' ? 0 : 1](value))` : ''}${x.async ? `,
	fork: (values) => perform(() => forks.push(fork(() => write(values)))),
	discard: (i) => perform(() => forks[i].discard()),
	commit: async (i) => (await forks[i].commit(), await microtasks(), perform(() => {}))` : ''}
};
`;

const MAIN = `<script>
	import App from './App.svelte';
	import { ops, start } from './lib.svelte.js';
	export { ops };
	export const mounted = () => start(App);
</script>
`;

/** @param {string} head @param {string[]} items @param {string} label */
function equal(head, items, label) {
	const one = `assert.deepEqual(${head}, [${items.map(str).join(', ')}], ${str(label)});`;
	return one.length < 150 ? [one] : [`assert.deepEqual(${head}, [`, ...items.map((s, j) => `\t${str(s)}${j < items.length - 1 ? ',' : ''}`), `], ${str(label)});`];
}

// ---- output -------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
for (const x of cases) {
	const all = lists(x);
	const body = equal('instance.mounted()', all[0], 'mount');
	x.ops.forEach((op, i) => {
		const args = op.slice(1).map((v) => (Array.isArray(v) ? object(/** @type {Sets} */ (v)) : typeof v === 'string' ? str(v) : v));
		const wait = op[0] === 'micro' || op[0] === 'commit' ? 'await ' : '';
		body.push(...equal(`${wait}instance.ops.${op[0]}(${args.join(', ')})`, all[i + 1], `${i + 1}: ${op[0]}${args.length ? ` ${args.join(' ').replaceAll("'", '')}` : ''}`));
	});
	files.set(`${x.name}/main.svelte`, MAIN);
	files.set(`${x.name}/lib.svelte.js`, lib(x));
	const source = app(x);
	files.set(`${x.name}/App.svelte`, source);
	for (const [c, rune] of [['Pre', '$effect.pre'], ['Effect', '$effect']]) if (source.includes(`<${c} `)) files.set(`${x.name}/${c}.svelte`, EFFECT(rune));
	files.set(`${x.name}/test.js`, `// Generated by tools/lean-packages/16-special-elements-12.js from the Lean model. Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: [${x.spec.map(str).join(', ')}],
	description: ${str(x.what)},
	kind: 'runtime',
	modes: ['client'],
${x.async ? '\tcompileOptions: { experimental: { async: true } },\n' : ''}	async test({ instance, assert }) {
${body.map((l) => `\t\t${l}\n`).join('')}	}
});
`);
}

/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = walk(OUT).map((p) => path.relative(OUT, p));
const extra = present.filter((p) => !files.has(p));
if (check) {
	const wrong = [...files].filter(([p, s]) => !present.includes(p) || fs.readFileSync(path.join(OUT, p), 'utf8') !== s).map(([p]) => p);
	if (wrong.length || extra.length) {
		console.error(`${KEY}: out of date: ${[...wrong, ...extra].join(', ')}`);
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests, up to date`);
} else {
	for (const p of extra) fs.rmSync(path.join(OUT, p));
	for (const d of new Set(extra.map((p) => path.join(OUT, path.dirname(p))))) if (!fs.readdirSync(d).length) fs.rmdirSync(d);
	for (const [p, s] of files) {
		fs.mkdirSync(path.join(OUT, path.dirname(p)), { recursive: true });
		fs.writeFileSync(path.join(OUT, p), s);
	}
	console.log(`${KEY}: ${cases.length} tests, ${files.size} files`);
}
