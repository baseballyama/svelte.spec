/**
 * Components for hydration on any target (package 00-front-37): the constructs of lib/00-front-29-components.js, a $state whose first value differs between the
 * server and the runs of `hydrate`, and random components.
 */
import * as T from './00-front-29-components.js';
export * from './00-front-29-components.js';

const {
	str, add, cat, eq, cond, prom, boom, not, list, ref, F, log, set, inc, fail, reset, iff, state, derived, user, pre, mount, destroy, says, attr, fixed, conv, prop, clsVar, spreadVar,
	classDir, bind, accessors, self, on, capture, onIf, spreadOn, f, attach, action, updated, attachIf, attachKey, src, text, html, el, special, title, dyn, when, each, eachOf, constant,
	waits, boundary, key, snippet, two, render, pick, use, mApp, count, does, doesPre, nested, tracking, boundaryR, attachOnce, flushNow
} = T;
/** @typedef {import('./00-front-27-components.js').Node} Node @typedef {any} E @typedef {any} A @typedef {import('./00-front-27-components.js').C} C */

/** The number of the run whose values the model gets now: 0 is also what the server renders. */
export const turn = { now: 0 };
/** `let x = $state(...)` with one first value for each run. @param {string} x @param {E[]} vs @returns {Node} */
export const starts = (x, ...vs) => ({
	...state(x, vs[0]), m: (sc) => state(x, vs[turn.now]).m(sc),
	s: `let ${x} = ${vs[0]?.list ? '$state.raw' : '$state'}([${vs.map((v) => T.js(v)).join(', ')}][globalThis.turn ?? 0]);`
});
/** The component as the model gets it in a run. @param {C} root @param {number} n */
export const appAt = (root, n) => {
	turn.now = n;
	const app = mApp(root);
	turn.now = 0;
	return app;
};

export const c = (/** @type {Node[]} */ script, /** @type {Node[]} */ ...body) => () => /** @type {C} */ ({ props: [], script, body });
export const button = (/** @type {A[]} */ ...fn) => el('b', [on('click', ...fn)]);
export const option = (/** @type {string} */ v) => el('option', [fixed('value', v)], text({ t: v }));
export const check1 = fixed('type', 'checkbox'), radio1 = fixed('type', 'radio');

/** @param {number} seed */
export function random(seed) {
	let s = (seed * 2654435761) >>> 0 || 1;
	const next = () => {
		s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0;
		return s;
	};
	const below = (/** @type {number} */ n) => next() % n;
	const one = (/** @type {any[]} */ xs) => xs[below(xs.length)];
	let label = 0, vars = 0, size = 0;
	const fresh = (/** @type {string} */ p) => `${p}${++vars}`;
	const WORDS = ['a', 'b', 'c'];
	/**
	 * The variables of a scope: numbers, Booleans, Strings of WORDS (or what the user typed), and arrays for groups. `ro` are numbers that
	 * cannot be assigned, `risks` deriveds that can throw (only handlers read them, and none in a component in a boundary, which gets the exception: see Annex D). `in`: expressions can throw; `late`: a task can create the content, so it has no await block
	 * (its pending clause could lose the effects next to it, see Annex D); `resets`: the reset functions; `snips`: the snippets with one parameter;
	 * `pending`: the content of a pending snippet, whose exceptions the reference gives to another boundary (sec-annex-f-boundary-hydrated-pending-throws).
	 * @typedef {{ nums: string[], flags: string[], strs: string[], lists: string[], ro: string[], risks: string[], snips: string[], resets: string[], in: boolean, owned: boolean, late: boolean, pending: boolean }} Sc
	 */
	/** @returns {E} */
	const num = (/** @type {Sc} */ sc, d = 1) => {
		const all = [...sc.nums, ...sc.ro];
		if (sc.owned && sc.risks.length && below(6) === 0) return one(sc.risks);
		return below(4) === 0 || d === 0 ? (below(3) ? one(all) : below(4)) : below(2) ? one(all) : below(2) ? add(num(sc, 0), num(sc, 0)) : cond(flag(sc), num(sc, 0), num(sc, 0));
	};
	/** @returns {E} */
	const flag = (/** @type {Sc} */ sc) => (below(2) ? one(sc.flags) : below(2) ? eq(one(sc.strs), str(one(WORDS))) : eq(num(sc, 0), below(4)));
	/** @returns {E} */
	const word = (/** @type {Sc} */ sc) => (below(2) ? one(sc.strs) : below(2) ? str(one(WORDS)) : cond(flag(sc), one(sc.strs), str(one(WORDS))));
	const some = () => list(...[1, 2, 3].filter(() => below(2)));
	/** An expression that throws under a condition, one time in four. @returns {E} */
	const risky = (/** @type {Sc} */ sc, /** @type {E} */ e) => (below(4) || !sc.in ? e : cond(flag(sc), boom(below(5)), e));
	/** @returns {A} */
	const write = (/** @type {Sc} */ sc) => {
		const r = below(4);
		if (r === 0) { const x = one(sc.flags); return set(x, not(x)); }
		if (r === 1) return set(one(sc.strs), word(sc));
		if (r === 2) return set(one(sc.lists), some());
		return below(2) ? inc(one(sc.nums)) : set(one(sc.nums), num(sc));
	};
	/** The function of an effect. It writes only `z`, which it does not read (sec-annex-f-self-invalidation-dropped); values do not depend on what effects write, so that the flush ends.
	 * @param {Sc} sc @param {string} z @param {boolean} throws @returns {A[]} */
	const steps = (sc, z, throws, d = 2) => Array.from({ length: 1 + below(3) }, () => {
		const r = below(12);
		if (r < 4) return log(++label, num(sc));
		if (r === 4) return log(++label, word(sc));
		if (r === 5) return tracking(++label);
		if (r === 6) return set(z, cond(eq(one([...sc.nums, ...sc.ro]), below(4)), str(one(WORDS)), str(one(WORDS))));
		if (r === 7 && throws) return iff(eq(num(sc, 0), below(4)), [below(2) ? fail(below(5)) : log(++label, boom(below(5)))]);
		if (r < 9) return iff(flag(sc), steps(sc, z, throws, d - 1), below(2) ? steps(sc, z, throws, d - 1) : []);
		return d > 0 ? nested(below(3) === 0, steps(sc, z, throws, d - 1), throws ? [] : ends(sc, z)) : log(++label, num(sc));
	});
	/** What a teardown function does. @param {Sc} sc @param {string} z @returns {A[]} */
	const ends = (sc, z) => Array.from({ length: below(3) }, () => (below(4) ? log(++label, below(2) ? num(sc) : z) : set(z, str(one(WORDS)))));
	/** The function of a handler. @returns {A[]} */
	const body = (/** @type {Sc} */ sc, d = 1) => Array.from({ length: 1 + below(3) }, () => {
		const r = below(16);
		if (r < 6) return write(sc);
		if (r === 6) return 'stop';
		if (r === 7) return below(2) ? 'stopNow' : 'prevent';
		if (r === 8 && d) return iff(flag(sc), body(sc, 0), below(2) ? body(sc, 0) : []);
		if (r === 9) return below(2) ? fail(below(5)) : log(++label, cond(flag(sc), boom(below(5)), num(sc)));
		if (r === 10 && sc.risks.length) return log(++label, one(sc.risks));
		if (r < 13 && sc.resets.length) return reset(one(sc.resets));
		if (r === 13 && below(2)) return flushNow;
		return log(++label, one([F.type, F.prevented, F.target, F.current, num(sc), word(sc)]));
	});
	const hook = (/** @type {Sc} */ sc) => f(++label, ...(below(2) ? [log(++label, num(sc))] : []));
	const handler = (/** @type {Sc} */ sc) => {
		const type = one(['click', 'click', 'ping']), r = below(6);
		return r === 0 ? spreadOn(type, !!below(2), flag(sc), ...body(sc)) : r === 1 ? onIf(type, flag(sc), body(sc), below(2) ? body(sc) : undefined) : r === 2 ? capture(type, ...body(sc)) : on(type, ...body(sc));
	};
	/** Parts of any element. @param {Sc} sc @returns {Node[]} */
	const parts = (sc) => {
		/** @type {Node[]} */
		const out = [];
		if (below(2)) out.push(handler(sc));
		if (below(4) === 0) {
			const name = one(['hidden', 'translate', 'draggable', 'spellcheck']);
			out.push(conv(name, one([flag(sc), null, cond(flag(sc), str(name === 'hidden' ? 'until-found' : 'true'), null)])));
		}
		const id = below(4) === 0 ? attr('id', risky(sc, num(sc))) : null;
		if (id) out.push(id);
		// an array literal evaluates all of its items, so they do not throw
		if (below(5) === 0) out.push(clsVar(cond(flag(sc), 0, 1), [{ v: word(sc) }, { key: 'k', e: flag(sc) }], [{ key: 'm', e: num({ ...sc, risks: [] }) }]));
		if (below(5) === 0) out.push(spreadVar(cond(flag(sc), 0, 1), { title: num({ ...sc, risks: [] }), lang: str('x') }, { title: word(sc), lang: null }));
		const r = below(8), own = { ...sc, ro: [], risks: [] };
		if (r === 0) out.push(attachIf(flag(sc), hook(own), hook(own)));
		else if (r === 1) out.push(updated(++label, num(own)));
		else if (r === 2) out.push(attachKey(one([...sc.nums, ...sc.ro]), hook(own)));
		else if (r === 3) out.push(attach(hook(sc)));
		else if (r === 4 && sc.resets.length) out.push(attachOnce(++label, log(++label, num(own)), ...(below(4) ? [] : [reset(one(sc.resets))])));
		// a spread runs in an effect of its own, before those of the elements before it: the order of two exceptions is a known difference (Annex D)
		return out.some((x) => x.s.includes('{...')) ? out.map((x) => (x === id ? attr('id', num({ ...sc, risks: [] })) : x)) : out;
	};
	/** A control without a binding gets no inputs of the user (sec-annex-f-hydrated-value-reapplied). */
	const free = fixed('data-free', '');
	/** A form control or a details element. @param {Sc} sc @returns {Node} */
	const control = (sc) => {
		const h = below(2) ? [on(one(['input', 'change']), log(++label, one([F.value, word(sc)])))] : [];
		const x = one(sc.strs), b = one(sc.flags);
		switch (below(9)) {
			case 0: return el('input', [bind('value', x), ...h]);
			case 1: return el('input', [accessors('value', x, [iff(eq(F.own, str(one(WORDS))), [], [set(x, cat(F.own, str('+')))])]), ...h]);
			case 2: return el('textarea', [...(below(2) ? [bind('value', x)] : [prop('value', word(sc)), free]), ...h]);
			case 3: return el('input', [prop('value', word(sc)), free, ...(below(4) ? [] : [attr('autofocus', true)]), ...h]);
			case 4: return el('input', [check1, ...(below(2) ? [bind('checked', b)] : [prop('checked', flag(sc)), free])]);
			case 5: { const g = one(sc.lists); return el('span', [], ...[1, 2, 3].slice(below(2)).map((i) => el('input', [check1, attr('value', i), bind('box', g)]))); }
			case 6: { const n = one(sc.nums); return el('span', [], ...[1, 2].map((i) => el('input', [radio1, attr('value', i), bind('radio', n, i)]))); }
			case 7: return el('details', [bind('open', b), ...(below(2) ? [on('toggle', log(++label, F.current))] : [])], el('summary', [], text(num(sc))));
			default: return el('select', below(2) ? [bind('value', x)] : [prop('value', word(sc)), free], option('a'), when(flag(sc), [option('b')]), option('c'));
		}
	};
	/** @param {Sc} sc @param {number} depth @param {boolean} [block] whether const tags are allowed @returns {Node[]} */
	const nodes = (sc, depth, block = false) => {
		if (++size > 60) return [text(0)];
		/** @type {Node[]} */
		const out = [];
		let texts = false;
		if (block && below(4) === 0) {
			const x = fresh('c');
			out.push(constant(x, num(sc)));
			sc = { ...sc, ro: [...sc.ro, x] };
		}
		for (let i = 1 + below(3); i > 0; i--) {
			const r = depth > 0 ? below(18) : below(7);
			if (r < 2) { if (!texts) out.push(text(risky(sc, one([num(sc), word(sc), flag(sc)])), { t: '/' })); texts = true; continue; }
			texts = false;
			if (r < 5) out.push(control(sc));
			else if (r < 8) {
				const name = one(['div', 'i', 'section', 'fieldset']);
				out.push(el(name, [...parts(sc), ...(name === 'fieldset' && below(2) ? [attr('disabled', flag(sc))] : [])], ...(depth ? nodes(sc, depth - 1) : [])));
			}
			else if (r === 8) out.push(when(sc.in && sc.risks.length && below(5) === 0 ? eq(one(sc.risks), below(4)) : risky(sc, flag(sc)), nodes(sc, depth - 1, true), below(2) ? nodes(sc, depth - 1, true) : []));
			else if (r === 9) { const x = fresh('x'); out.push((below(2) ? each : eachOf)(one(sc.lists), x, ...nodes({ ...sc, ro: [...sc.ro, x] }, depth - 1, true))); }
			else if (r === 10) out.push(key(below(4) === 0 ? cond(flag(sc), some(), num(sc)) : risky(sc, one([...sc.nums, ...sc.flags])), ...nodes(sc, depth - 1, true)));
			else if (r === 11) out.push(use(comp(sc, depth - 1), { n: one([...sc.nums, ...sc.ro]), b: { bind: one(sc.nums) } }));
			else if (r === 12) { if (sc.snips.length) out.push(
				// 5.59.2 does not remove hydrated content that starts with a render tag whose snippet has changed (sec-annex-f-render-tag-hydrate-start)
				...(out.some((n) => !n.first) ? [] : [el('i')]), // (another snippet than on the server is a difference that the reference does not repair, which is implementation-defined: its condition has the same value in all runs)
				pick(sc.flags[1], sc.snips[0], sc.snips[1], one([...sc.nums, ...sc.ro]))); }
			else if (r < 16) {
				/** @type {any} */
				const o = {};
				if (below(2)) { const e = `err${++vars}`; o.onerror = [e, [log(++label, e), ...(below(3) ? [] : [write(sc)]), ...(below(6) || !sc.in ? [] : [log(++label, boom(below(5)))])]]; }
				if (below(3)) {
					const e = `err${++vars}`, r = fresh('r');
					o.failed = [e, r, [el('u', [on('click', ...body({ ...sc, resets: [r] }), reset(r))], text(e)), ...nodes({ ...sc, ro: [...sc.ro, e], resets: [...sc.resets, r], late: true }, depth - 1, true)]];
				}
				if (below(5) === 0) o.pending = nodes({ ...sc, in: false, owned: false, late: true }, depth - 1, true);
				out.push(boundary(o, ...nodes({ ...sc, in: !sc.pending, late: sc.late || !!o.pending }, depth - 1, true)));
			} else if (sc.late) out.push(text(num(sc)));
			else {
				const inner = { ...sc, late: true }, p = () => (below(6) ? prom(1 + below(4)) : num(sc)), x = fresh('w'), e = `err${++vars}`;
				/** @type {[string, Node[]] | null} */
				const then = below(5) ? [x, nodes({ ...inner, ro: [...sc.ro, x] }, depth - 1, true)] : null;
				out.push(waits(risky(sc, below(2) ? cond(flag(sc), p(), p()) : p()), below(3) || !then ? nodes(inner, depth - 1, true) : null, then, below(3) ? [e, nodes({ ...inner, ro: [...sc.ro, e] }, depth - 1, true)] : null));
			}
		}
		return out;
	};
	/** The special elements of a component. @param {Sc} sc @returns {Node[]} */
	const specials = (sc) => [
		...(below(3) === 0 ? [special(one(['window', 'document', 'body']), [(below(3) ? on : capture)(one(['click', 'ping']), ...body(sc))])] : []),
		...(below(2) ? [special('head', [], ...(below(3) ? [title(cat(str('t'), num(sc)))] : []), el('meta', [fixed('name', fresh('m')), attr('content', num(sc))]))] : [])
	];
	/** The script: its variables, one derived that can throw, and effects. @param {boolean} inside @param {string[]} nums @param {string[]} ro */
	const script = (inside, nums, ro) => {
		const a = fresh('n'), b = fresh('f'), g = fresh('g'), x = fresh('s'), y = fresh('s'), l = fresh('l'), d = fresh('d');
		/** @type {Sc} */
		const sc = { nums: [a, ...nums], flags: [b, g], strs: [x, y], lists: [l], ro, risks: [d], snips: [], resets: [], in: inside, owned: inside, late: false, pending: false };
		/** a first value for each of the runs @param {() => E} e */
		const three = (e) => /** @type {[E, E, E]} */ ([e(), e(), e()]);
		const out = [state(g, !!below(2)), starts(a, ...three(() => below(3))), starts(b, ...three(() => !!below(2))), starts(x, ...three(() => str(one(WORDS)))), starts(y, ...three(() => str(one(WORDS)))), starts(l, ...three(some)), derived(d, cond(eq(a, below(4)), boom(below(5)), a))];
		for (let i = below(3); i > 0; i--) {
			const quiet = { ...sc, risks: [] };
			if (below(3)) {
				const throws = inside && below(3) === 0, own = { ...sc, strs: [y], risks: throws ? sc.risks : [] };
				out.push((below(3) ? does : doesPre)(steps(own, x, throws), throws ? [] : ends(own, x)));
				continue;
			}
			const l1 = ++label, k = one([user, user, pre, mount]), acts = [log(++label, risky(sc, num(quiet)))];
			// values that do not depend on themselves, so that the flush ends
			if (k === user && below(3) === 0) { const z = one([x, l, b]); acts.push(set(z, z === x ? str(one(WORDS)) : z === l ? some() : !!below(2))); }
			out.push(k(l1, ...acts));
		}
		if (below(4) === 0) out.push(destroy(++label));
		return { nodes: out, sc };
	};
	/** @returns {C} */
	const comp = (/** @type {Sc} */ sc, /** @type {number} */ depth) => {
		const v = script(sc.in, ['b'], ['n']);
		const own = { ...v.sc, late: sc.late, pending: sc.pending };
		return { props: ['n', 'b'], bindable: ['b'], script: v.nodes, body: [...nodes(own, depth), ...specials(own)] };
	};
	const v = script(false, [], []);
	const sc = v.sc;
	const p = fresh('p'), q = fresh('p');
	const s1 = snippet('s1', [p], ...nodes({ ...sc, ro: [p], late: true }, 1, true)), s2 = snippet('s2', [q], ...nodes({ ...sc, ro: [q], late: true }, 1, true));
	/** @type {C} */
	const root = { props: [], script: v.nodes, body: [button(write(sc), write(sc)), s1, s2, ...nodes({ ...sc, snips: ['s1', 's2'] }, 3), el('hr'), ...nodes({ ...sc, snips: ['s1', 's2'] }, 2), ...specials(sc)] };
	return { root, below, one };
}
