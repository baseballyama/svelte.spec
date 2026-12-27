#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-13) for the reset function of a boundary
 * from the Lean model (formal/lean/SvelteAsync/Pkg16SpecialElements13*.lean, `svelte-model pkg-16-special-elements-13`): what a call
 * does when it is the first one, a later one, one in `onerror`, one after an `onerror` that threw, one in a teardown function, and
 * one for a boundary that was hydrated with its failed snippet.
 *
 * A test mounts or hydrates a component and performs operations; after each it compares one list: what user code logged (effects and
 * their teardowns, `onerror` with its arguments and the document at that time, and each call of a reset function, with how it
 * ended), the exception that left the operation, and the document. An element is `#n`, where n is its place in the order in which
 * the elements first appear in a logged document; a reset function is `reset n`, by the order in which the program received them.
 *
 *   node tools/lean-packages/16-special-elements-13.js [--check]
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
const KEY = '90-formal-pkg-16-special-elements-13';
const OUT = process.env.PKG_OUT ?? path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const [RESET, AGAIN, NOOP, IN_ONERROR, AFTER_THROW, DESTROYED, HYDRATE] = [
	'reset', 'reset-again', 'reset-noop', 'reset-onerror', 'reset-after-onerror-throws', 'reset-destroyed', 'hydrate.failed-reset'
].map((x) => `svelte-boundary.${x}`);

/**
 * See the header of Pkg16SpecialElements13Exe.lean. Variables 0 to 2 are state, a to c; 3 and 4 are not reactive, x and y;
 * 5 to 8 are the places in which functions keep reset functions.
 * @typedef {['save', number] | ['set', Sets] | ['reset', number, 'catch' | 'pass'] | ['unmount'] | ['throw', string]} Ins
 * @typedef {[string, number, string | null]} Fn
 * @typedef {[number, string][]} Sets
 * @typedef {'null' | 'falsy' | 'junk' | { name: string } | ['?', number, string, any, any]} Handler
 * @typedef {'falsy' | 'junk' | number | ['?', number, string, any, any]} Failed
 * @typedef {['lit', string] | ['err'] | ['text' | 'pre' | 'effect', Fn] | ['el', string, Node[]] | ['if', number, string, string | null, Node[]] | ['bnd', Handler, Failed, Node[][], Node[]]} Node
 * @typedef {['write', Sets] | ['flush'] | ['micro'] | ['settle', number, 'ok' | 'error', string] | ['reset', number] | ['unmount']} Op
 * @typedef {{ set?: Sets, val?: string, throw?: string, wait?: true }} Result
 * @typedef {{ name: string, spec: string[], what: string, template: Node[], env?: string, transform?: Record<string, Result>, ops: Op[], falsy?: string, dev?: boolean, server?: { env: string, values: [number, string][] },
 *   bodies?: Record<string, Ins[]>, tears?: Record<string, Ins[]> }} Case
 */
/** @type {Case[]} */
const cases = [];
/** The bodies of the functions that `onerror` can be, by their names. @type {Record<string, Ins[]>} */
let bodies = {};
/** The bodies of the teardown functions, by the label of the effect. @type {Record<string, Ins[]>} */
let tears = {};
/** @param {Case} x */
const add = (x) => {
	cases.push({ bodies, tears, ...x });
	bodies = {};
	tears = {};
};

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
/** @param {string} name @param {...Ins} does @returns {Handler} */
const fn = (name, ...does) => {
	bodies[name] = does;
	return { name };
};
/** An `$effect` whose teardown function does something. @param {string} l @param {number} i @param {...Ins} does @returns {Node} */
const cleanup = (l, i, ...does) => {
	tears[l] = does;
	return effect(l, i);
};
const [K, L, M, N] = [5, 6, 7, 8];
/** @param {number} i @returns {Ins} */
const save = (i) => ['save', i];
/** @param {number} i @param {'catch' | 'pass'} [how] @returns {Ins} */
const reset = (i, how = 'catch') => ['reset', i, how];
/** @param {Handler} onerror @param {Failed} failed @param {Node[][]} snippets @param {...Node} kids @returns {Node} */
const bnd = (onerror, failed, snippets, ...kids) => ['bnd', onerror, failed, snippets, kids];
/** A failed snippet that shows its arguments. @param {string} n @param {...Node} more @returns {Node[]} */
const shows = (n, ...more) => [el('i', lit(`${n} `), ['err'], ...more)];
/** @param {...[number, string]} s @returns {Op[]} */
const set = (...s) => [['write', s], ['flush']];
/** @type {Op} */ const FLUSH = ['flush'];
/** @type {Op} */ const MICRO = ['micro'];

// ---- the first call --------------------------------------------------------------------------------
add({
	name: 'reset', spec: [RESET],
	what: 'the reset function destroys the failed snippet, with the teardown functions of its effects, and creates the content anew, in its place and with new elements, blocks, effects and nested boundaries, as when the component was mounted; the other content of the page stays',
	template: [
		el('p', lit('before')), effect('outside', B),
		bnd(fn('h', save(K)), 0, [shows('failed', pre('pre-failed', B), effect('in-failed', B), when(A, '1', [el('u', text('t', B))]))],
			el('b', text('t1', A, '1'), pre('pre', A)), effect('e', B), when(B, '0', [el('q', text('zero', B)), effect('in-if', B)]), bnd(fn('inner'), 0, [shows('inner')], el('s', text('t2', B, '1')))),
		el('p', text('after', A))
	],
	ops: [FLUSH, ...set([A, '1']), ['write', [[A, '2']]], ['reset', 0], FLUSH, ...set([A, '3'], [B, '1']), ...set([A, '1']), ['unmount']]
});
add({
	name: 'reset-microtask', spec: [RESET],
	what: 'without flushSync, the reset function creates the content at once and its effects run in a microtask; a boundary without a failed snippet, and one that failed when it was created, are reset in the same way',
	template: [bnd(fn('h1'), 'falsy', [], el('b', text('t1', A, '0')), effect('e1', A), pre('p1', A)), el('p', lit('p')), bnd(fn('h2'), 0, [shows('two', effect('e', B))], el('u', text('t2', B)), pre('p2', A, '0'))],
	ops: [MICRO, ['write', [[A, '1']]], ['reset', 1], ['reset', 0], MICRO]
});
add({
	name: 'reset-content-shown', spec: [RESET, AGAIN],
	what: 'a second reset function of a boundary that was not called, from an exception of the failed snippet, is called while the content is there: no failed snippet is rendered, so nothing is removed, and the content is created once more, after the other; when this creation throws, the boundary removes the content and handles the exception',
	template: [el('p', lit('before')), bnd(fn('h'), 0, [shows('failed', text('s', B, '1'))], el('b', text('t', A, '1')), effect('e', C)), el('p', text('after', C))],
	ops: [FLUSH, ...set([A, '1']), ...set([B, '1']), ['write', [[A, '2'], [B, '0']]], ['reset', 1], FLUSH, ['reset', 0], FLUSH, ...set([A, '3'], [C, '1'])]
});
add({
	name: 'reset-content-shown-throws', spec: [RESET, AGAIN],
	what: 'as reset-content-shown, but the content throws when it is created once more: the boundary removes the content that is there and handles the exception, with a new reset function',
	template: [bnd(fn('h'), 0, [shows('failed', text('s', B, '1'))], el('b', text('t', C)), pre('p', X, '1'), effect('e', C, '1')), el('p', text('after', C))],
	ops: [FLUSH, ...set([C, '1']), ...set([B, '1']), ['write', [[C, '2'], [B, '0']]], ['reset', 1], FLUSH, ['write', [[X, '1']]], ['reset', 0], FLUSH, ['write', [[X, '2']]], ['reset', 2], FLUSH]
});
add({
	name: 'reset-after-task', spec: [RESET],
	what: 'a reset function is called while a boundary task is in progress, so that the failed snippet is rendered after the new content; the reset function that this snippet got removes only the snippet, and creates the content after the one that is there',
	transform: { 's!': { wait: true } },
	template: [el('p', lit('before')), bnd(fn('h'), 0, [shows('failed', text('s', B, '1'), cleanup('in-failed', C))], el('b', text('t', A, '1')), effect('e', C)), el('p', text('after', C))],
	ops: [FLUSH, ...set([A, '1']), ...set([B, '1']), ['write', [[A, '2'], [B, '0']]], ['reset', 0], FLUSH, ['settle', 0, 'ok', 'v'], FLUSH, ['reset', 1], FLUSH, ...set([A, '3'], [C, '1'])]
});
// ---- content that throws again ---------------------------------------------------------------------
add({
	name: 'reset-again', spec: [AGAIN, RESET],
	what: 'when the content that a reset function creates throws, at once or in an effect, the boundary handles the exception as the first one: onerror and the failed snippet get the new exception and a new reset function, after the call has returned; the earlier reset function only warns and the new one creates the content',
	template: [
		el('p', lit('p')),
		bnd(fn('h'), 0, [shows('failed', effect('in-failed', B))], pre('p', B), el('b', text('t1', A, '1')), when(A, '3', [el('u', text('t2', B)), effect('e', A, '3')]), text('t3', A, '2')),
		el('p', text('rest', B))
	],
	ops: [FLUSH, ...set([A, '1']), ['reset', 0], FLUSH, ['write', [[A, '2']]], ['reset', 1], FLUSH, ['write', [[A, '3']]], ['reset', 2], FLUSH, ['reset', 0], ['reset', 2], ['write', [[A, '0']]], ['reset', 3], FLUSH]
});
add({
	name: 'reset-again-snippet-only', spec: [AGAIN, NOOP, RESET],
	what: 'without onerror, the failed snippet gets a new reset function for each exception; the earlier one only warns',
	template: [bnd('null', 0, [shows('failed')], el('b', text('t', A, '1')), effect('e', B, '1'))],
	ops: [FLUSH, ...set([A, '1']), ['reset', 0], FLUSH, ['reset', 0], ['write', [[A, '2']]], ['reset', 1], FLUSH, ...set([B, '1']), ['reset', 1], ['write', [[B, '0']]], ['reset', 2], FLUSH]
});
// ---- the second call -------------------------------------------------------------------------------
for (const dev of [false, true])
	add({
		name: `reset-noop${dev ? '-dev' : ''}`, spec: [NOOP, RESET], dev,
		what: `a later call of a reset function that has been called only warns, in ${dev ? 'development' : 'production'} mode: from outside, from an onerror call for a later exception, from the teardown function of an effect of the failed snippet that the first call destroys, and while the content shows a later exception`,
		template: [bnd(fn('h', reset(K), save(K), save(L)), 0, [shows('failed', cleanup('in-failed', C, reset(K)))], el('b', text('t', A, '1')), effect('e', B)), el('p', text('rest', B))],
		ops: [FLUSH, ...set([A, '1']), ['write', [[A, '0']]], ['reset', 0], FLUSH, ['reset', 0], ['reset', 0], FLUSH, ...set([A, '1']), ['reset', 0], FLUSH, ['write', [[A, '2']]], ['reset', 1], FLUSH, ['reset', 0], ['reset', 1], FLUSH]
	});
// ---- a call in onerror -----------------------------------------------------------------------------
for (const dev of [false, true])
	add({
		name: `reset-onerror${dev ? '-dev' : ''}`, spec: [IN_ONERROR, NOOP], dev,
		what: `a call of the reset function in the onerror call that received it throws svelte_boundary_reset_onerror, in ${dev ? 'development' : 'production'} mode, and creates no content; the exception goes to the next boundary around it that is able to handle errors, and the failed snippet is not rendered; an onerror that catches it goes on, further calls only warn, and the failed snippet is rendered`,
		template: [
			bnd(fn('around'), 0, [shows('around')], el('p', lit('p')), bnd('null', 'falsy', [], bnd(fn('h1', reset(K), save(K), ['set', [[A, '2']]], reset(K, 'pass'), ['set', [[C, '1']]]), 0, [shows('no')], el('b', text('t1', A, '1'))))),
			bnd(fn('h2', save(L), reset(L), reset(L), ['set', [[C, '2']]]), 0, [shows('two')], el('u', text('t2', B, '1'))), el('p', text('rest', C))
		],
		ops: [FLUSH, ...set([A, '1']), ...set([B, '1']), ['reset', 2], FLUSH]
	});
add({
	name: 'reset-onerror-uncaught', spec: [IN_ONERROR],
	what: 'with no other boundary, svelte_boundary_reset_onerror leaves flushSync; the content stays removed',
	template: [el('p', lit('p')), bnd(fn('h', save(K), reset(K, 'pass')), 0, [shows('no')], el('b', text('t', A, '1')))], ops: [FLUSH, ...set([A, '1'])]
});
add({
	name: 'reset-onerror-other', spec: [IN_ONERROR, RESET],
	what: 'the reset function of another boundary can be called in an onerror call: it creates the content of that boundary',
	template: [bnd(fn('h1', save(K)), 0, [shows('one')], el('b', text('t1', A, '1'))), el('p', lit('p')), bnd(fn('h2', ['set', [[A, '2']]], reset(K)), 0, [shows('two')], el('u', text('t2', B, '1')))],
	ops: [FLUSH, ...set([A, '1']), ...set([B, '1'])]
});
add({
	name: 'reset-onerror-async', spec: [IN_ONERROR, AGAIN, RESET],
	what: 'after a thenable of transformError is fulfilled, a call of the reset function in the onerror call that received it throws svelte_boundary_reset_onerror and creates no content; onerror gets a new reset function for each exception, and the one that was not called creates the content later',
	transform: { 't!': { wait: true } },
	template: [bnd(fn('h', reset(K), save(K), save(L), reset(M), save(M), ['set', [[C, '1']]]), 0, [shows('failed')], el('b', text('t', A, '1'))), bnd(fn('h2', save(N), reset(N)), 0, [shows('two')], el('u', text('t', B, '1'))), el('p', text('rest', C))],
	ops: [FLUSH, ...set([A, '1']), ['settle', 0, 'ok', 'v'], FLUSH, ['reset', 0], FLUSH, ['settle', 0, 'ok', 'w'], FLUSH, ['write', [[A, '2']]], ['reset', 1], FLUSH, ...set([B, '1']), ['settle', 0, 'ok', 'u'], FLUSH, ['reset', 2], FLUSH]
});
// ---- a call after an onerror that threw ------------------------------------------------------------
add({
	name: 'reset-after-onerror-throws', spec: [AFTER_THROW, RESET],
	what: 'after an onerror call that threw, the reset function that it received creates the content, and a second call warns',
	template: [el('p', lit('p')), bnd(fn('h', save(K), ['throw', 'x']), 0, [shows('no')], el('b', text('t', A, '1')), effect('e', A))],
	ops: [FLUSH, ...set([A, '1']), ['write', [[A, '2']]], ['reset', 0], FLUSH, ['reset', 0]]
});
// ---- destroyed boundaries --------------------------------------------------------------------------
add({
	name: 'reset-destroyed', spec: [DESTROYED],
	what: 'a reset function does nothing, and does not warn, when its boundary has been destroyed, by a block, by a boundary around it that handles an exception, or by the reset function of a boundary around it, whether it was called before or not',
	template: [
		when(B, '0', [bnd(fn('h1'), 0, [shows('one')], text('t1', A, '1'))]),
		bnd(fn('around'), 0, [shows('around')], bnd(fn('h2'), 0, [shows('two')], text('t2', A, '1')), el('b', text('u', C, '1'))), el('p', text('rest', B))
	],
	ops: [FLUSH, ...set([A, '1']), ['write', [[A, '2']]], ['reset', 0], FLUSH, ...set([B, '1']), ['reset', 0], ...set([C, '1']), ['reset', 1], ['reset', 1], ['write', [[C, '2'], [A, '1']]], ['reset', 2], FLUSH, ['unmount'], ['reset', 0], ['reset', 1], ['reset', 2], ['reset', 3], FLUSH]
});
add({
	name: 'reset-while-destroyed', spec: [DESTROYED],
	what: 'a reset function does nothing, and does not warn, when the teardown function of an effect of the failed snippet calls it while the boundary is destroyed, by a block, by a boundary around it that handles an exception, by its reset function, or by unmount',
	template: [
		...[K, L, M].map((k, i) => bnd(fn(`around${i}`), 0, [shows(`around${i}`)], when(B, '1', [], '3'), when(B, i === 0 ? '0' : '2', []), when(C, i === 0 ? '1' : '0', []), ...(i === 0 ? [] : []),
			...(i === 1 ? [effect('boom', C, '1')] : []), when(i === 0 ? B : X, '0', [bnd(fn(`h${i}`, save(k)), 0, [shows(`${i}`, cleanup(`in-failed${i}`, Y, reset(k)))], el('b', text(`t${i}`, A, '1')))])))
	],
	ops: [FLUSH, ...set([A, '1']), ['write', [[A, '2']]], ...set([B, '1']), ...set([C, '1']), ['unmount'], FLUSH]
});
add({
	name: 'reset-unmounted-in-onerror', spec: [DESTROYED, IN_ONERROR],
	what: 'when onerror unmounts the component, a call of its reset function after that does nothing: it neither throws nor creates content',
	template: [el('p', lit('p')), bnd(fn('h', save(K), ['unmount'], reset(K, 'pass'), reset(K, 'pass')), 0, [shows('no')], el('b', text('t', A, '1')), effect('e', B))], ops: [FLUSH, ...set([A, '1']), ['reset', 0]]
});
// ---- hydration -------------------------------------------------------------------------------------
add({
	name: 'hydrate-reset', spec: [HYDRATE, RESET, NOOP],
	what: 'the reset function of a boundary that was hydrated with its failed snippet destroys the snippet, whose elements were those of the server, and creates the content; a second call warns; when the new content throws, the boundary handles the exception, with a new reset function',
	server: { env: '10000', values: [[0, 'Tt1!'], [1, 'Tt2!']] },
	template: [
		el('p', lit('before')), bnd(fn('h1'), 0, [shows('one', pre('pre-failed', B), when(C, '1', [effect('in-failed', B)]))], pre('pre', A), el('b', text('t1', A, '1')), effect('e1', B, '1')),
		el('div', bnd(fn('h2'), 0, [shows('two')], el('u', text('t2', A, '1')))), bnd(fn('h3'), 0, [shows('three')], el('s', text('t3', B, '1')))
	],
	ops: [MICRO, ...set([C, '1']), ['reset', 0], FLUSH, ['reset', 0], ...set([B, '1']), ['reset', 1], ['write', [[B, '2']]], ['reset', 2], FLUSH]
});
add({
	name: 'hydrate-reset-onerror', spec: [HYDRATE, IN_ONERROR, DESTROYED],
	what: 'a call of the reset function of a hydrated failed boundary in its onerror call throws and leaves the snippet; one after a block destroyed the boundary does nothing',
	server: { env: '10000', values: [[0, 'Tt1!'], [1, 'Tt2!']] },
	template: [bnd(fn('h1', save(K), reset(K)), 0, [shows('one')], el('b', text('t1', A, '1'))), when(B, '0', [bnd(fn('h2', save(L)), 0, [shows('two', when(C, '1', [cleanup('in-failed', C, reset(L))]))], el('u', text('t2', A, '1')))]), el('p', text('rest', B))],
	ops: [FLUSH, ['reset', 0], ...set([C, '1']), ...set([B, '1']), ['reset', 1], FLUSH]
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
/** A random component; the operations are chosen while the model runs. From seed 1000 on, `transformError` returns a thenable for some exceptions. @param {number} seed @returns {Case} */
function random(seed) {
	const r = rng(seed * 104729);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[Math.floor(r() * xs.length)];
	let n = 0;
	/** @param {string} kind @param {number} p @returns {Fn} */
	const func = (kind, p) => [`${kind}${n++}`, pick([A, B, C]), r() < p ? pick(['1', '2', '3']) : null];
	/** @returns {Handler} */
	const handler = () => {
		if (r() < 0.12) return 'null';
		/** @type {Ins[]} */
		const does = [save(pick([K, L, M, N]))];
		while (r() < 0.45) does.splice(Math.floor(r() * (does.length + 1)), 0, reset(pick([K, L, M, N]), r() < 0.2 ? 'pass' : 'catch'));
		if (r() < 0.3) does.push(['set', [[pick([A, B, C]), pick(['0', '0', '1', '2'])]]]);
		if (r() < 0.05) does.splice(Math.floor(r() * (does.length + 1)), 0, ['unmount']);
		return fn(`h${n++}`, ...does);
	};
	/** @param {number} depth @param {boolean} ev @returns {Node[]} */
	const nodes = (depth, ev) => Array.from({ length: depth === 0 ? 3 : 1 + Math.floor(r() * 3) }, () => {
		const k = r();
		if (depth > 4 || k < 0.2) return ['text', func('t', 0.45)];
		if (k < 0.27) return ev ? ['err'] : lit(`l${n++}`);
		if (k < 0.37) return ['pre', func('p', 0.25)];
		if (k < 0.5) {
			/** @type {Node} */
			const e = ['effect', func('e', 0.25)];
			if (r() < 0.6) tears[e[1][0]] = [reset(pick([K, L, M, N]))];
			return e;
		}
		if (k < 0.58) return ['el', pick(['b', 'u', 's']), nodes(depth + 1, ev)];
		if (k < 0.7) return when(pick([A, B, C]), pick(['0', '1']), nodes(depth + 1, ev), r() < 0.2 ? '2' : null);
		return ['bnd', handler(), r() < 0.2 ? 'falsy' : 0, [[['err'], ...nodes(depth + 2, true)]], nodes(depth + 1, ev)];
	});
	const template = nodes(0, false);
	/** @type {Record<string, Result>} */
	const transform = {};
	if (seed >= 1000) for (const [, l] of JSON.stringify(template).matchAll(/"([tpe]\d+)"/g)) if (r() < 0.5) transform[`${l}!`] = { wait: true };
	/** @type {Case} */
	const x = { name: `random-${seed}`, spec: [RESET, AGAIN, NOOP, IN_ONERROR, DESTROYED], what: `a random component whose functions call reset functions (seed ${seed})`, template, ops: [], bodies, tears, dev: r() < 0.3, ...(seed >= 1000 ? { transform } : {}) };
	for (let i = 0; i < 10; i++) {
		const all = steps(x);
		const last = all.at(-1);
		// a reset function and a settled thenable create effects outside a flush; if boundary tasks are queued then, the order of what follows is implementation-defined (Annex E)
		if (['reset', 'settle'].includes(x.ops.at(-2)?.[0] ?? '') && all.at(-2).queued) {
			x.ops.splice(-2);
			break;
		}
		// the content that a teardown function creates cannot have effects (effect_in_teardown): not modelled
		if (all.some((s) => s.log.some((/** @type {any[]} */ e) => e[0] === 'call' && e[4]))) {
			x.ops.splice(-2);
			break;
		}
		if (last.log.some((/** @type {any[]} */ e) => e[0] === 'threw')) break;
		/** @type {Op[]} */
		let ops = i === 0 ? [pick([FLUSH, MICRO])] : [['write', [[pick([A, B, C]), pick(['0', '1', '2', '3'])]]], pick([FLUSH, FLUSH, MICRO])];
		if (i && !last.queued && last.resets && r() < 0.55) ops = [['reset', Math.floor(r() * last.resets)], pick([FLUSH, MICRO])];
		else if (i && !last.queued && last.pending && r() < 0.5) ops = [['settle', Math.floor(r() * last.pending), 'ok', `v${i}`], FLUSH];
		else if (i && r() > 0.93) ops = [['unmount'], FLUSH];
		x.ops.push(...ops);
	}
	// an exception that leaves a microtask cannot be compared
	if (x.ops.at(-1)?.[0] === 'micro' && steps(x).at(-1).log.some((/** @type {any[]} */ e) => e[0] === 'threw')) x.ops.splice(-1, 1, FLUSH);
	return x;
}

// ---- the model ----------------------------------------------------------------------------------
/** @param {Case} x @returns {any[]} */
function steps(x) {
	const input = {
		template: x.template, env: [...values(x), '', '', '', ''], ops: x.ops, bodies: x.bodies, tears: x.tears,
		...(x.transform ? { transform: x.transform } : {}), ...(x.server ? { server: x.server.values } : {})
	};
	const out = JSON.parse(execFileSync(BIN, [KEY.replace('90-formal-', '')], { input: JSON.stringify(input), encoding: 'utf8', stdio: ['pipe', 'pipe', 'ignore'], maxBuffer: 1 << 28 })).steps;
	for (const s of out) if (!x.transform) s.log = s.log.filter((/** @type {any[]} */ e) => e[0] !== 'transform');
	return out;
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
			const x = random(first + i);
			steps(x);
			add(x);
		} catch {
			// a flush that does not end
		}
	}
} else for (const seed of [29, 34, 43, 90, 172, 203, 214, 218, 285, 358, 368, 403, 441, 451, 505, 567, 612, 640, 643, 654, 665, 676, 1074, 1127, 1170, 1171, 1184]) add(random(seed));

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
		...s.log.map((/** @type {any[]} */ e) => {
			if (e[0] === 'onerror') return `${e[1]}(${e[2]}, reset ${e[3]}) in ${dump(e[4])}`;
			return e[0] === 'call' ? `reset ${e[1]} ${e[2]}${e[3] && ` ${e[3]}`}` : `${e[0]} ${e[1]}`;
		}),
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
		return `handler(${str(h.name)})`;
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

/** The bodies of functions. @param {Record<string, Ins[]> | undefined} l */
const programs = (l) => `{${Object.entries(l ?? {}).map(([name, does]) => `\n\t${str(name)}: [${does.map(([what, ...args]) => `[${[str(what), ...args.map((a) => (Array.isArray(a) ? object(/** @type {Sets} */ (a)) : typeof a === 'string' ? str(a) : str('klmn'[a - K])))].join(', ')}]`).join(', ')}]`).join(',')}\n}`;

/** @param {Case} x */
const lib = (x) => `// Generated by tools/lean-packages/16-special-elements-13.js. Do not edit: regenerate.
import { flushSync, ${x.server ? 'hydrate' : 'mount'}, unmount } from 'svelte';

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
export function str(error) {
	if (!(error instanceof Error)) return error;
	return /\\bsvelte_\\w+/.exec(error.message)?.[0] ?? error.name;
}

let calls = [];
/** Runs the function of an effect. A second call of the same teardown function, a defect of the reference, is not logged (Annex F). */
export function run(f) {
	let value = f();
	calls.push(\`ran \${value}\`);
	return () => {
		if (!value) return;
		calls.push(\`cleanup \${value}\`);
${Object.keys(x.tears ?? {}).length ? `		const label = value.split(':')[0];
		value = '';
		perform_all(tears[label] ?? []);` : "		value = '';"}
	};
}

/** The reset functions, in the order in which this module gets them. */
const resets = [];
export function number(reset) {
	if (!resets.includes(reset)) resets.push(reset);
	return resets.indexOf(reset);
}

let app, target, warnings;
/** Unmounts the component, once. */
function destroy() {
	if (app) unmount(app);
	app = undefined;
}
/** The number of warnings of the calls that have ended. */
let counted = 0;
/** Calls a reset function; the result says how the call ended. */
function call(reset, pass) {
	try {
		reset();
	} catch (error) {
		calls.push(\`reset \${number(reset)} threw \${str(error)}\`);
		if (pass) throw error;
		return;
	}
	calls.push(\`reset \${number(reset)} \${warnings.length > counted ? 'warned' : 'returned'}\`);
	counted = warnings.length;
}

/** What the functions of the program do. */
const bodies = ${programs(x.bodies)};
${Object.keys(x.tears ?? {}).length ? `const tears = ${programs(x.tears)};\n` : ''}/** The reset functions that they keep. */
const kept = {};
function perform_all(instructions, reset) {
	for (const [what, value, how] of instructions) {
		if (what === 'save') kept[value] = reset;
		else if (what === 'set') write(value);
		else if (what === 'unmount') destroy();
		else if (what === 'throw') throw exception(value);
		else if (kept[value]) call(kept[value], how === 'pass');
	}
}
export const handler = (name) => (...args) => {
	calls.push(\`\${name}(\${str(args[0])}, reset \${number(args[1])}\${args.length === 2 ? '' : \` and \${args.length} arguments\`}) in \${dump(target)}\`);
	perform_all(bodies[name], args[1]);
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
${x.server ? `/** The output of the server, with other values. */
export const server = (render, App) => {
	write(${object([...x.server.env].map((v, i) => [i, v]))});
	return render(App, { transformError: (error) => \`T\${str(error)}\` }).body;
};
` : ''}
export const start = (App, list, html) => perform(() => {
	warnings = list;
	target = document.createElement('div');
	${x.server ? 'target.innerHTML = html;\n\tapp = hydrate(App, { target });' : `app = mount(App, { target${x.transform ? ', transformError' : ''} });`}
});
/** The operations. */
export const ops = {
	write: (values) => perform(() => write(values)),
	flush: () => perform(flushSync),
	micro: async () => (await microtasks(), perform(() => {})),
	reset: (k) => perform(() => call(resets[k])),
	unmount: () => perform(destroy)${x.transform ? `,
	settle: (k, how, value) => perform(() => pending.splice(k, 1)[0][how === 'ok' ? 0 : 1](value))` : ''}
};
`;

/** @param {Case} x */
const main = (x) => `<script>
${x.server ? "\timport { render } from 'svelte/server';\n" : ''}	import App from './App.svelte';
	import { ops, ${x.server ? 'server, ' : ''}start } from './lib.svelte.js';
	export { ops };
${x.server ? `	// The harness renders this component on the server first; that instance records the output of App, and the one of the client uses it.
	globalThis.__reset_html ??= server(render, App);
	export const mounted = (warnings) => {
		const html = globalThis.__reset_html;
		delete globalThis.__reset_html;
		return start(App, warnings, html);
	};
` : `	export const mounted = (warnings) => start(App, warnings);
`}</script>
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
	const body = equal('instance.mounted(warnings)', all[0], x.server ? 'hydrate' : 'mount');
	x.ops.forEach((op, i) => {
		const args = op.slice(1).map((v) => (Array.isArray(v) ? object(/** @type {Sets} */ (v)) : typeof v === 'string' ? str(v) : v));
		const wait = op[0] === 'micro' ? 'await ' : '';
		body.push(...equal(`${wait}instance.ops.${op[0]}(${args.join(', ')})`, all[i + 1], `${i + 1}: ${op[0]}${args.length ? ` ${args.join(' ').replaceAll("'", '')}` : ''}`));
	});
	files.set(`${x.name}/main.svelte`, main(x));
	files.set(`${x.name}/lib.svelte.js`, lib(x));
	const source = app(x);
	files.set(`${x.name}/App.svelte`, source);
	for (const [c, rune] of [['Pre', '$effect.pre'], ['Effect', '$effect']]) if (source.includes(`<${c} `)) files.set(`${x.name}/${c}.svelte`, EFFECT(rune));
	const noops = all.flat().filter((l) => / warned$/.test(l)).length;
	// a test that reads warnings or error codes: tests/harness/README.md, conformance levels
	const level = noops || all.flat().some((l) => l.includes('svelte_boundary_reset_onerror'));
	files.set(`${x.name}/test.js`, `// Generated by tools/lean-packages/16-special-elements-13.js from the Lean model. Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: [${x.spec.map(str).join(', ')}],
	description: ${str(x.what)},
	kind: 'runtime',
	modes: [${x.server ? "'hydrate'" : "'client'"}],
${level ? "\tlevel: 'diagnostic',\n" : ''}${x.dev ? '\tcompileOptions: { dev: true },\n' : ''}${noops ? `\truntimeWarnings: [${Array(noops).fill("'svelte_boundary_reset_noop'").join(', ')}],\n` : ''}	async test({ instance, assert, warnings }) {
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
