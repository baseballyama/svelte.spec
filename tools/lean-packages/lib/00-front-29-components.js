/**
 * Components of the joined language with the effects of package 00-front-29: the constructs of lib/00-front-27-components.js, `$effect` and `$effect.pre`
 * whose functions have any statements (assignments, exceptions, conditions, nested effects, `$effect.tracking()`, a teardown function with statements), and an
 * element with a spread attribute next to a handler that is an expression.
 */
import * as T from './00-front-27-components.js';
export * from './00-front-27-components.js';

/** @typedef {import('./00-front-27-components.js').Node} Node @typedef {any} A */

/** `console.log(l, $effect.tracking())`. @param {number} l */
export const tracking = (l) => ({ tracking: l });
/** A nested effect. @param {boolean} pre @param {A[]} fn @param {A[]} [td] what its teardown function does */
export const nested = (pre, fn, td = []) => ({ nested: pre, fn, td });

/** @param {any} sc @returns {(a: A) => any} */
const mFx = (sc) => (a) =>
	a.tracking !== undefined ? { tracking: { l: a.tracking } }
	: a.nested !== undefined ? mProg(sc, a.nested, a.fn, a.td).eff
	: a.when !== undefined ? { ite: { c: T.mExp(sc, a.when), a: a.a.map(mFx(sc)), b: a.b.map(mFx(sc)) } }
	: T.mAct(sc)(a);
const mProg = (/** @type {any} */ sc, /** @type {boolean} */ pre, /** @type {A[]} */ fn, /** @type {A[]} */ td) => {
	const parts = { pre, fn: fn.map(mFx(sc)), td: td.map(mFx(sc)) };
	return { eff: { eff: parts }, prog: { prog: parts } };
};
/** @param {A} a @returns {string} */
const jsFx = (a) =>
	a.tracking !== undefined ? `console.log(${a.tracking}, $effect.tracking());`
	: a.nested !== undefined ? jsProg(a.nested, a.fn, a.td)
	: a.when !== undefined ? `if (${T.js(a.when)}) { ${a.a.map(jsFx).join(' ')} }${a.b.length ? ` else { ${a.b.map(jsFx).join(' ')} }` : ''}`
	: T.jsAct('effect')(a);
const jsProg = (/** @type {boolean} */ pre, /** @type {A[]} */ fn, /** @type {A[]} */ td) =>
	`$effect${pre ? '.pre' : ''}(() => { ${[...fn.map(jsFx), ...(td.length ? [`return () => { ${td.map(jsFx).join(' ')} };`] : [])].join(' ')} });`;

/** A `$effect` (or `$effect.pre`) in a script. @param {boolean} pre @returns {(fn: A[], td?: A[]) => Node} */
const program = (pre) => (fn, td = []) => ({ m: (sc) => mProg(sc, pre, fn, td).prog, s: jsProg(pre, fn, td) });
export const does = program(false), doesPre = program(true);

/** A handler that is an expression, next to a spread attribute: the element is in a `latch`. @param {string} type @param {any} c @param {A[]} a @param {A[]} [b] */
export const onIf = (type, c, a, b) => ({ ...T.onIf(type, c, a, b), latch: { c, m: T.onIf(type, '#latch', a, b).m } });
/** @param {string} name @param {any[]} parts @param {Node[]} kids @returns {Node} */
export const el = (name, parts = [], ...kids) => {
	const at = parts.findIndex((p) => p.latch);
	const plain = T.el(name, parts, ...kids);
	if (at < 0 || !parts.some((p) => p.s.startsWith('{...'))) return plain;
	const inner = T.el(name, parts.map((p, i) => (i === at ? { ...p, m: p.latch.m } : p)), ...kids);
	return { ...plain, m: (sc) => ({ latch: { c: T.mExp(sc, parts[at].latch.c), rest: [inner.m(T.more(sc, '#latch'))] } }) };
};
/** A boundary whose `onerror` also has the reset function. @param {{ onerror: [string, string, A[]], failed?: [string, string, Node[]] }} o @param {Node[]} kids @returns {Node} */
export const boundaryR = ({ onerror: [e, r, fn], failed }, ...kids) => {
	const plain = T.boundary({ onerror: [e, []], failed }, ...kids);
	return {
		...plain,
		m: (sc) => { const x = plain.m(sc); return { boundary: { ...x.boundary, onerror: fn.map(T.mAct(T.more(sc, e, r))) } }; },
		s: plain.s.replace(`onerror={(${e}) => {  }}`, `onerror={(${e}, ${r}) => { ${fn.map(T.jsAct('setter')).join(' ')} }}`)
	};
};
/** An attachment without a teardown function. @param {number} l @param {A[]} fn @returns {Node} */
export const attachOnce = (l, ...fn) => {
	const plain = T.attach(T.f(l, ...fn));
	return { ...plain, m: (sc) => { const x = plain.m(sc); return { hook: { h: { ...x.hook.h, td: false } } }; }, s: `{@attach ${T.jsFn(l, fn, false, true)}}` };
};
/** The label of the statement `flushSync()` of a handler (`syncL` in formal/lean/SvelteSSR/Pkg00Front27.lean). */
export const SYNC = 536870912;
/** `flushSync()` in a handler. */
export const flushNow = T.log(SYNC, null);
/** Write the files of a component, with the calls of `flushSync`. @type {typeof T.emit} */
export const emit = (files, mark, dir, root, top) => {
	T.emit(files, mark, dir, root, top);
	const call = `console.log(${SYNC}, undefined);`;
	for (const [file, text] of files) {
		if (file.startsWith(`${dir}/`) && file.endsWith('.svelte') && text.includes(call)) files.set(file, text.replaceAll(call, 'flushSync();').replace('<script>', "<script>\n\timport { flushSync } from 'svelte';"));
	}
};
