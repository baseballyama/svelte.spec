#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-09-control-flow-10) for content of if, key and each
 * blocks that is removed, kept while its outros run, and selected again, from the Lean model:
 * `svelte-model block-units` (formal/lean/SvelteRender/Pkg09ControlFlow10*.lean).
 *
 * A scenario is a template of elements with transition directives and one text, in if blocks with
 * `{:else if}` and `{:else}`, key blocks and keyed and unkeyed each blocks with and without `{:else}`; and
 * operations: flushes that write state, and the end of the outros of the short elements or of all. The
 * component and the input of the model are written from the same description.
 *
 * The model numbers the DOM nodes. After the mount and each operation the test checks that the elements of the
 * document are the ones of the model: a number that was there before is the same DOM node, a new number is a
 * node that has not been seen; in document order, except for items of each blocks (and their `{:else}`) that are being
 * removed, whose place is implementation-defined; with their parents and texts. It also compares the elements
 * whose intros and outros have started, sorted.
 *
 * Left out, because the reference has a known defect: each blocks without a sibling (each.remove-transition,
 * NOTE), a change from one non-empty list to another while the `{:else}` is being removed
 * (sec-annex-f-each-else-outro-again; the random scenarios have no outros in the `{:else}` of each blocks), and
 * blocks with expressions that never change (sec-annex-f-resume-static-block).
 *
 * An outro of a bidirectional transition takes as long as the intro has progressed, and the model does not
 * have the progress, so in a scenario such an outro does not start before the intro has ended (`unclear`).
 *
 * Families: hand-written scenarios (SCENARIOS) and random-*.
 *
 *   node tools/lean-packages/09-control-flow-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-09-control-flow-10';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/**
 * `short` elements have shorter transitions, so that their outros end first.
 * @typedef {{ v: number } | { item: number } | { index: number } | { of: any, at: number } | { of: any, is: any }} Expr
 * @typedef {{ in?: boolean, out?: boolean, global?: boolean }} Dir
 * @typedef {{ el: number, dirs: Dir[], text?: Expr, kids: Node_[], short?: boolean }} El
 * @typedef {{ blk: 'if' | 'key' | 'each', tests?: Expr[], x?: Expr, key?: Expr, else?: boolean, bodies: Node_[][] }} Block
 * @typedef {El | Block} Node_
 * @typedef {{ flush: [number, any][] } | { ends: 'all' | 'short' }} Op
 * @typedef {{ name: string, spec: string[], description: string, prog: Node_[], vars: any[], ops: Op[] }} Scenario
 */

// ---- the component -------------------------------------------------------------------------------
/** A value as JavaScript source. @param {any} v @returns {string} */
const lit = (v) => (Array.isArray(v) ? `[${v.map(lit).join(', ')}]` : Object.is(v, -0) ? '-0' : typeof v === 'string' ? `'${v}'` : String(v));
/** An expression as JavaScript source. @param {any} e @returns {string} */
const source = (e) =>
	'v' in e ? `g.v${e.v}` : 'item' in e ? `k${e.item}` : 'index' in e ? `i${e.index}` : 'at' in e ? `${source(e.of)}[${e.at}]` : `${source(e.of)} === ${lit(e.is)}`;
/** @param {Node_[]} ns @param {number} depth the number of items around @returns {string} */
const nodes = (ns, depth) => ns.map((n) => node(n, depth)).join('\n');
/** @param {string} s */
const inner = (s) => (s ? '\n' + s.split('\n').map((l) => '\t' + l).join('\n') + '\n' : '');
/** @param {Node_} n @param {number} depth @returns {string} */
function node(n, depth) {
	if ('el' in n) {
		const at = [
			`data-l="${n.el}"`,
			...n.dirs.map((d) => `${d.in && d.out ? 'transition' : d.in ? 'in' : 'out'}:t${d.global ? '|global' : ''}${n.short ? '={{ duration: 50 }}' : ''}`),
			...(n.dirs.length ? ['onintrostart={g.log}', 'onoutrostart={g.log}'] : [])
		];
		const text = n.text ? `{${source(n.text)}}` : '';
		return `<div ${at.join(' ')}>${text}${inner(nodes(n.kids, depth))}</div>`;
	}
	const body = (/** @type {number} */ i, /** @type {number} */ d) => inner(nodes(n.bodies[i], d));
	const els = n.else ? `{:else}${body(0, depth)}` : '';
	if (n.blk === 'if') return `${(n.tests ?? []).map((t, i) => `{${i ? ':else if' : '#if'} ${source(t)}}${body(i + 1, depth)}`).join('')}${els}{/if}`;
	if (n.blk === 'key') return `{#key ${source(n.x)}}${body(1, depth)}{/key}`;
	// a sibling: the each block is not the only child of its parent
	return `{#each ${source(n.x)} as k${depth}, i${depth}${n.key ? ` (${source(n.key)})` : ''}}${body(1, depth + 1)}${els}{/each}\n<i></i>`;
}
/** @param {Scenario} s */
const component = (s) => `<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

${nodes(s.prog, 0)}
`;
/** @param {Scenario} s */
const state = (s) => `/** A transition. @param {Element} _ @param {{ duration?: number }} [options] */
export const t = (_, { duration = 100000 } = {}) => ({ duration });

export class State {
${s.vars.map((v, i) => `\tv${i} = $state.raw(/** @type {any} */ (${lit(v)}));`).join('\n')}

	/** The starts of transitions. @type {[string, Element][]} */
	starts = [];

	/** Logs a transition event. @param {any} e */
	log = (e) => {
		this.starts.push([e.type.replace('start', ''), e.target]);
	};
}
`;

// ---- the model -----------------------------------------------------------------------------------
/** A value for the model. @param {any} v @returns {any} */
const value = (v) => (Array.isArray(v) ? v.map(value) : v === undefined ? null : Object.is(v, -0) ? { num: '-0' } : Number.isNaN(v) ? { num: 'NaN' } : v);
/** @param {any} e @returns {any} */
const expr = (e) => ('of' in e ? { ...e, of: expr(e.of), ...('is' in e ? { is: value(e.is) } : {}) } : e);
/** @param {Node_[]} ns @returns {any[]} */
const model = (ns) =>
	ns.map((n) =>
		'el' in n
			? { el: n.el, dirs: n.dirs, kids: [...(n.text ? [{ text: expr(n.text) }] : []), ...model(n.kids)] }
			: { ...n, ...(n.tests ? { tests: n.tests.map(expr) } : {}), ...(n.x ? { x: expr(n.x) } : {}), ...(n.key ? { key: expr(n.key) } : {}), bodies: n.bodies.map(model) }
	);
/** The ids of the short elements. @param {Node_[]} ns @returns {number[]} */
const shorts = (ns) => ns.flatMap((n) => ('el' in n ? [...(n.short ? [n.el] : []), ...shorts(n.kids)] : n.bodies.flatMap(shorts)));

// ---- scenarios -----------------------------------------------------------------------------------
let ids = 0;
/**
 * An element. `dirs` is a list of `in`, `out`, `both`, with `!` for a global one, and `short`.
 * @param {string} dirs @param {Expr} [text] @param {Node_[]} [kids] @returns {El}
 */
const el = (dirs, text, kids = []) => {
	const words = dirs.split(' ').filter(Boolean);
	return {
		el: ++ids,
		dirs: words.filter((d) => d !== 'short').map((d) => ({ ...(d.startsWith('out') ? {} : { in: true }), ...(d.startsWith('in') ? {} : { out: true }), ...(d.endsWith('!') ? { global: true } : {}) })),
		...(text ? { text } : {}),
		kids,
		...(words.includes('short') ? { short: true } : {})
	};
};
const V = (/** @type {number} */ v) => ({ v });
const it = (/** @type {number} */ item) => ({ item });
const ix = (/** @type {number} */ index) => ({ index });
const at = (/** @type {Expr} */ of, /** @type {number} */ at) => ({ of, at });
const is = (/** @type {Expr} */ of, /** @type {any} */ is) => ({ of, is });
/** An if block. @param {Expr[]} tests @param {Node_[][]} bodies of the tests @param {Node_[]} [els] @returns {Block} */
const iff = (tests, bodies, els) => ({ blk: 'if', tests, ...(els ? { else: true } : {}), bodies: [els ?? [], ...bodies] });
/** A key block. @param {Expr} x @param {Node_[]} body @returns {Block} */
const key = (x, body) => ({ blk: 'key', x, bodies: [[], body] });
/** An each block. @param {Expr} x @param {Expr | null} key @param {Node_[]} body @param {Node_[]} [els] @returns {Block} */
const each = (x, key, body, els) => ({ blk: 'each', x, ...(key ? { key } : {}), ...(els ? { else: true } : {}), bodies: [els ?? [], body] });
/** @param {[number, any][]} values @returns {Op} */
const write = (...values) => ({ flush: values });
/** @type {Op} */
const end = { ends: 'all' };
/** @type {Op} */
const short = { ends: 'short' };

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'if-switch',
		spec: ['if.update.switch'],
		description: 'The content of the clause that is no longer selected stays until its last outro has ended, and is removed at once without outros; the content of the selected clause, {:else} or nothing is created at once, with new nodes each time',
		vars: [1, 'a'],
		prog: [
			iff([is(V(0), 1), is(V(0), 2)], [[el('both', V(1)), el('')], [el('out short', V(1)), el('in out', V(1))]], [el('out', V(1), [el('both short')])]),
			iff([is(V(0), 1), is(V(0), 3)], [[el('', V(1))], [el('', V(1)), el('in')]])
		],
		ops: [end, write([0, 2]), end, write([0, 3], [1, 'b']), short, end, write([0, 1]), end, write([0, 4]), end, write([0, 3]), end, write([0, 2]), short, end, write([0, 1]), end]
	},
	{
		name: 'if-resume',
		spec: ['if.update.resume-outro'],
		description: 'A clause that is selected again while its outros run keeps its nodes, shows the current state, and its outros never remove it; what was selected in between is removed after its own outros; when all outros have ended before, the nodes are new',
		vars: [1, 'a', true],
		prog: [
			iff(
				[is(V(0), 1), is(V(0), 2)],
				[[el('both', V(1), [iff([V(2)], [[el('in! out!', V(1))]], [el('', V(1))])]), el('out short')], [el('out', V(1)), el('both short')]],
				[el('in out', V(1), [el('out')])]
			)
		],
		ops: [end, write([0, 2]), end, write([0, 1]), end, write([0, 2]), short, write([1, 'b']), write([0, 1]), short, end, write([0, 3]), write([0, 2], [2, false], [1, 'c']), short, write([0, 1]), write([0, 3]), end, write([0, 1]), end]
	},
	{
		name: 'if-local',
		spec: ['if.elseif.local-transitions', 'if.update.switch'],
		description: 'Whichever test changes the clause, the local transitions of the elements in the clauses play, those of {:else if} included; the local ones of an if block in an {:else} or in a clause do not, and play when that if block itself changes',
		vars: [false, true, false, true],
		prog: [
			iff(
				[V(0), V(1), V(2)],
				[[el('in out'), iff([V(3)], [[el('both'), el('both!')]])], [el('both', undefined, [el('in out')])], [el('both')]],
				[el('both'), iff([V(3)], [[el('in out'), el('in! out!')]], [el('both'), el('both!')])]
			)
		],
		ops: [end, write([0, true]), end, write([0, false], [1, false], [2, true]), end, write([2, false]), end, write([3, false]), end, write([3, true]), end, write([1, true]), end, write([1, false], [0, true]), end, write([0, false]), end, write([3, false]), end, write([2, true]), end]
	},
	{
		name: 'key-transition',
		spec: ['key.transition'],
		description: 'When the key changes, the new content is created at once after the old content, with its intros, and the old content stays until its last outro has ended',
		vars: [1, 'a'],
		prog: [
			key(V(0), [el('in out', V(1)), el('out short', undefined, [el('in!')])]),
			el('', undefined, [key(V(0), [el('out', V(0))])]),
			key(V(0), [el('in', V(0), [iff([V(1)], [[el('in'), el('in!')]])])])
		],
		ops: [end, write([0, 2], [1, 'b']), short, write([0, 3]), end, write([0, 4]), write([0, 5]), short, end]
	},
	{
		name: 'key-resume',
		spec: ['key.resume-outro', 'key.transition'],
		description: 'A key that is SameValueZero to the key of content whose outros run keeps that content, and the content of the current key is removed after its outros: NaN, +0 and -0, strings',
		vars: [NaN, 'a'],
		prog: [key(V(0), [el('in out', V(1)), el('out short')]), el('', undefined, [key(V(0), [el('in out', V(0))])])],
		ops: [end, write([0, 0]), end, write([0, NaN], [1, 'b']), end, write([0, 0]), end, write([0, 'x']), short, write([0, -0], [1, 'c']), short, end, write([0, '0']), write([0, NaN]), write([0, '0']), write([0, -0]), end, write([0, 0]), end]
	},
	{
		name: 'each-fallback',
		spec: ['each.fallback', 'each.remove-transition'],
		description: 'The {:else} is shown while the list is empty; when the list becomes non-empty, it stays until its last outro has ended, and without outros it is removed at once; the next empty list creates it again',
		vars: [[], 'a'],
		prog: [
			each(V(0), it(0), [el('in out', it(0))], [el('both', V(1)), el('out short', undefined, [el('')])]),
			each(V(0), null, [el('', it(0))], [el('out short', V(1))]),
			each(V(0), it(0), [el('out', it(0))], [el('', V(1)), el('in')])
		],
		ops: [end, write([0, [1, 2]]), short, write([1, 'b']), end, write([0, []]), end, write([0, [3]], [1, 'c']), end, write([0, [4]]), end, write([0, []]), short, end]
	},
	{
		name: 'each-fallback-resume',
		spec: ['each.fallback.resume-outro', 'each.fallback', 'each.remove-transition'],
		description: 'When the list becomes empty again while the outros of the {:else} run, its nodes are kept, in the place of the block, also in the item of another block, and show the current state; the items that were added are removed after their outros',
		vars: [[], 'a', [[1, []], [2, [5]]]],
		prog: [
			el('', undefined, [each(V(0), it(0), [el('out short', it(0))], [el('both', V(1)), el('out short', V(1), [el('')])])]),
			each(V(0), null, [el('', it(0))], [el('in out', V(1))]),
			each(V(2), at(it(0), 0), [el('', at(it(0), 0)), each(at(it(0), 1), it(1), [el('', it(1))], [el('in out', at(it(0), 0))])])
		],
		ops: [
			end,
			write([0, [1, 2]]), short, write([0, []], [1, 'b']), end,
			write([0, [3]]), write([0, []]), write([0, [3]]), short, end, write([0, []]), end,
			write([2, [[2, []], [1, [6]]]]), write([2, [[1, []], [2, [5]]]]), end
		]
	},
	{
		name: 'each-keyed',
		spec: ['each.keyed.remove', 'each.remove-transition'],
		description: 'Items whose keys are not in the new list stay until the outros of all items that the same update removed have ended, and are removed at once if none has an outro; the others stay, in the order of the list',
		vars: [[[1, 'a'], [2, 'b'], [3, 'c'], [4, 'd']], true],
		prog: [
			each(V(0), at(it(0), 0), [iff([is(at(it(0), 0), 2)], [[el('out! short', at(it(0), 1))]], [el('both!', at(it(0), 1))])]),
			each(V(0), at(it(0), 0), [el('in', at(it(0), 1)), el('')]),
			each(V(0), at(it(0), 0), [el('out short', at(it(0), 1)), el('in out')])
		],
		ops: [end, write([0, [[4, 'D'], [1, 'A']]]), short, write([0, [[1, 'x'], [5, 'e']]]), end, write([0, []]), short, end, write([0, [[2, 'b'], [6, 'f']]]), end, write([0, [[6, 'g']]]), short, end]
	},
	{
		name: 'each-keyed-resume',
		spec: ['each.keyed.resume-outro', 'each.keyed.remove'],
		description: 'A key that comes back while the outros of its item run keeps the nodes of the item, at its new position and with the new element; items of the same removal that do not come back go on; a key that comes back later has new nodes',
		vars: [[[1, 'a'], [2, 'b'], [3, 'c']], 'x'],
		prog: [each(V(0), at(it(0), 0), [el('both', at(it(0), 1)), el('out short', ix(0), [key(V(1), [el('', V(1))])])])],
		ops: [
			end,
			write([0, [[3, 'C']]]), short, write([1, 'y']), write([0, [[2, 'B'], [3, 'c']]]), end,
			write([0, [[1, 'a'], [3, 'c'], [2, 'b']]]), end,
			write([0, []]), write([0, [[2, 'z'], [4, 'd'], [1, 'q']]]), end,
			write([0, [[NaN, 'n'], [0, 'o']]]), end, write([0, []]), short, write([0, [[-0, 'O'], [NaN, 'N']]]), end
		]
	},
	{
		name: 'each-group',
		spec: ['each.keyed.remove', 'each.keyed.resume-outro', 'each.unkeyed.shrink', 'each.unkeyed.resume-outro', 'each.remove-transition'],
		description: 'An item whose outro has ended waits for the items that the same update removed, whichever ends last; when the last one that still runs is selected again, the others are removed in that update; the end of its aborted outro does not remove it',
		vars: [[1, 2, 3], [2, 1, 2]],
		prog: [
			each(V(0), it(0), [iff([is(it(0), 2)], [[el('out! short', it(0))]], [el('both!', it(0))])]),
			each(V(1), null, [iff([is(it(0), 2)], [[el('out! short', it(0))]], [el('both!', it(0))])])
		],
		ops: [
			end,
			write([0, [3]]), short, write([0, [3, 1]]), end,
			write([0, [2, 1, 3]]), end, write([0, []]), short, end,
			write([1, []]), short, write([1, [2]]), write([1, [2, 1]]), end,
			write([1, [2, 1, 1]]), end, write([1, [2]]), short, end
		]
	},
	{
		name: 'each-unkeyed-shrink',
		spec: ['each.unkeyed.shrink', 'each.remove-transition'],
		description: 'A shorter list removes the items at the positions that no longer exist after their outros, at once without one, whatever elements are removed; the others keep their nodes and show the new elements',
		vars: [['a', 'b', 'c', 'd']],
		prog: [each(V(0), null, [el('in out', it(0)), el('out short', ix(0))]), each(V(0), null, [el('', it(0))])],
		ops: [end, write([0, ['c', 'd']]), short, write([0, ['d']]), short, end, write([0, ['d', 'c', 'b']]), end, write([0, []]), end]
	},
	{
		name: 'each-unkeyed-resume',
		spec: ['each.unkeyed.resume-outro', 'each.unkeyed.shrink'],
		description: 'A longer list keeps the items at the positions that exist again while their outros run, with the new elements; the items at the other positions finish their outros',
		vars: [['a', 'b', 'c', 'd']],
		prog: [each(V(0), null, [el('both', it(0)), el('out short', it(0), [iff([is(it(0), 'x')], [[el('in! out!')]], [el('', ix(0))])])])],
		ops: [end, write([0, ['a']]), end, write([0, ['p', 'q', 'r']]), end, write([0, ['p']]), short, write([0, ['p', 'x']]), short, end, write([0, []]), write([0, ['u']]), write([0, ['u', 'v', 'w']]), end]
	},
	{
		name: 'nested',
		spec: ['if.update.resume-outro', 'key.resume-outro', 'each.keyed.resume-outro', 'each.remove-transition'],
		description: 'Blocks in content that is being removed do not change until it is selected again; the content that they are removing goes on, or is selected again with them, and is removed with the content around it',
		vars: [true, 1, [1, 2]],
		prog: [iff([V(0)], [[el('both', V(1)), key(V(1), [el('in! out!', V(1), [each(V(2), it(0), [el('out', it(0)), el('both! short', V(1))])])])]])],
		ops: [end, write([0, false]), write([1, 2], [2, [3, 1]]), write([0, true]), end, write([2, [1]]), write([0, false]), write([2, [1, 3]]), short, write([0, true]), end, write([1, 3]), short, write([0, false]), end, write([0, true]), end]
	}
];

// ---- random scenarios ----------------------------------------------------------------------------
/** @param {number} seed */
function rng(seed) {
	let a = seed;
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
/** @param {number} seed @returns {Scenario} */
function random(seed) {
	const r = rng(seed);
	const n = (/** @type {number} */ k) => Math.floor(r() * k);
	// no `both`: how long an outro that reverses an intro takes depends on the intro
	const DIRS = ['in out', 'out', 'out short', 'in! out!', 'out! short', 'in', ''];
	const text = (/** @type {number} */ depth) => (depth && n(2) ? [it, ix][n(2)](n(depth)) : V(4));
	// v0, v1: if blocks; v2: key blocks; v3: each blocks; v4: texts
	/** @param {number} level @param {number} depth @param {boolean} quiet without outros @returns {Node_[]} */
	const some = (level, depth, quiet) =>
		Array.from({ length: 1 + n(2) }, () => {
			const dirs = quiet ? ['in', ''][n(2)] : DIRS[n(7)];
			const kids = () => some(level - 1, depth, quiet);
			switch (level === 0 ? 0 : 1 + n(4)) {
				case 0: return el(dirs, text(depth));
				case 1: return el(dirs, text(depth), kids());
				case 2: return iff([is(V(n(2)), 1), is(V(n(2)), 2)], [kids(), kids()], n(2) ? kids() : undefined);
				case 3: return key(V(2), kids());
				default: return each(V(3), n(2) ? it(depth) : null, some(level - 1, depth + 1, quiet), n(2) ? some(level - 1, depth, true) : undefined);
			}
		});
	const prog = [iff([is(V(0), 1), is(V(1), 2)], [some(2, 0, false), some(2, 0, false)], some(1, 0, false)), each(V(3), it(0), some(2, 1, false)), key(V(2), some(1, 0, false))];
	const value = (/** @type {number} */ v) => (v === 4 ? 'abcd'[n(4)] : v === 3 ? [[], [1], [1, 2], [2, 3], [3, 1]][n(5)] : 1 + n(3));
	/** @type {Op[]} */
	const ops = [end];
	for (let i = 0; i < 12; i++) ops.push(write(.../** @type {[number, any][]} */ ([...new Set([n(4), n(5)])].map((v) => [v, value(v)]))), ...[[end], [short], [], []][n(4)]);
	return {
		name: `random-${seed}`,
		spec: ['if.update.switch', 'if.update.resume-outro', 'if.elseif.local-transitions', 'key.resume-outro', 'key.transition', 'each.fallback', 'each.remove-transition', 'each.keyed.remove', 'each.keyed.resume-outro', 'each.unkeyed.shrink', 'each.unkeyed.resume-outro'],
		description: 'A random template and random updates',
		vars: [0, 1, 2, 3, 4].map(value),
		prog,
		ops: [...ops, end]
	};
}
const RANDOM = 8;

// ---- the tests -----------------------------------------------------------------------------------
const scenarios = [...SCENARIOS, ...Array.from({ length: RANDOM }, (_, i) => random(i + 1))];
const inputs = scenarios.map((s) => ({
	prog: model(s.prog),
	env: s.vars.map((v, i) => [i, value(v)]),
	ops: s.ops.map((o) => ('flush' in o ? { flush: o.flush.map(([i, v]) => [i, value(v)]) } : { ends: o.ends === 'all' ? true : shorts(s.prog) }))
}));
const outs = JSON.parse(execFileSync(BIN, ['block-units'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));
/** Whether an outro of a bidirectional transition starts before the intro of the new element has ended. @param {Scenario} s @param {any[]} ops */
function unclear(s, ops) {
	/** @param {Node_[]} ns @returns {number[]} */
	const both = (ns) => ns.flatMap((n) => ('el' in n ? [...(n.dirs.some((d) => d.in && d.out) ? [n.el] : []), ...both(n.kids)] : n.bodies.flatMap(both)));
	const of = new Set(both(s.prog));
	const label = new Map(ops.flatMap((x) => x.doc.map((/** @type {any} */ d) => [d.n, d.id])));
	const running = new Set();
	return ops.some((x, i) => {
		const op = s.ops[i - 1];
		if (op && 'ends' in op) for (const n of running) if (op.ends === 'all' || shorts(s.prog).includes(label.get(n))) running.delete(n);
		return x.starts.some((/** @type {string} */ t) => {
			const [type, n] = t.split(' ');
			if (type === 'intro' && !ops[i - 1]?.doc.some((/** @type {any} */ d) => d.n === +n)) running.add(+n);
			return type === 'outro' && running.has(+n) && of.has(label.get(+n));
		});
	});
}
for (const [i, s] of scenarios.entries()) {
	if (!outs[i].ops || unclear(s, outs[i].ops)) throw new Error(`${s.name}: ${outs[i].error ?? 'an outro starts before the intro has ended'}`);
	const steps = outs[i].ops.map((/** @type {any} */ x, /** @type {number} */ j) => {
		const op = j === 0 ? 'mount: true' : 'flush' in s.ops[j - 1] ? `flush: ${lit(/** @type {any} */ (s.ops[j - 1]).flush)}` : `ends: '${/** @type {any} */ (s.ops[j - 1]).ends}'`;
		const doc = x.doc.map((/** @type {any} */ d) => `[${d.n}, ${d.in}, ${d.id}, ${lit(d.text)}${d.free ? ', 1' : ''}]`);
		return `\t{ ${op}, starts: ${lit(x.starts.sort())}, doc: [${doc.join(', ')}] }`;
	});
	files.set(`${s.name}/main.svelte`, component(s));
	files.set(`${s.name}/state.svelte.js`, state(s));
	files.set(
		`${s.name}/test.js`,
		`// Generated by tools/lean-packages/09-control-flow-10.js from the Lean model
// (formal/lean/SvelteRender/Pkg09ControlFlow10.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The operations, and after each the transitions that start and the elements in document order: the number of the DOM
 *  node, the number of its parent, its label, its text, and 1 for one in an item that is being removed, whose
 *  place among the other items is implementation-defined. A number always means the same DOM node.
 *  @type {any[]} */
const steps = [
${steps.join(',\n')}
];

export default defineTest({
	spec: ${lit(s.spec)},
	description: ${JSON.stringify(`${s.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],

	async test({ target, instance, assert, flushSync, raf }) {
		const { g } = instance;
		/** The node of each number. @type {Map<number | null, Element>} */
		const nodes = new Map([[null, target]]);
		let now = 0;
		for (const [i, step] of steps.entries()) {
			if (step.flush) for (const [n, v] of step.flush) g['v' + n] = v;
			else if (step.ends) raf.tick((now += step.ends === 'short' ? 100 : 1000000));
			flushSync();
			const found = [...target.querySelectorAll('[data-l]')];
			const at = \`step \${i}: \`;
			for (const [n, , , , free] of step.doc) if (free) assert.ok(found.includes(nodes.get(n)), at + \`node \${n} is still there\`);
			const free = step.doc.filter((/** @type {any} */ d) => d[4]).map((/** @type {any} */ d) => nodes.get(d[0]));
			const placed = step.doc.filter((/** @type {any} */ d) => !d[4]);
			for (const [j, e] of found.filter((e) => !free.includes(e)).entries()) {
				const n = placed[j]?.[0];
				if (nodes.has(n)) assert.ok(nodes.get(n) === e, at + \`node \${n} is kept, in its place\`);
				else {
					assert.ok(![...nodes.values()].includes(e), at + \`node \${n} is new\`);
					nodes.set(n, e);
				}
			}
			const describe = (/** @type {any} */ e) => [e.dataset.l, [...e.childNodes].map((c) => (c.nodeType === 3 ? c.data : '')).join('').trim()];
			assert.deepEqual(found.length, step.doc.length, at + 'number of elements');
			for (const [n, parent, label, text] of step.doc) {
				const e = /** @type {Element} */ (nodes.get(n));
				assert.deepEqual(describe(e), [String(label), text], at + \`node \${n}\`);
				assert.ok(e.parentElement === nodes.get(parent), at + \`parent of node \${n}\`);
			}
			const starts = g.starts.splice(0).map((/** @type {any} */ [type, e]) => \`\${type} \${[...nodes].find((x) => x[1] === e)?.[0]}\`);
			assert.deepEqual(starts.sort(), step.starts, at + 'transitions that start');
		}
	}
});
`
	);
}

// ---- write or check ------------------------------------------------------------------------------
/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = walk(OUT).map((f) => path.relative(OUT, f).split(path.sep).join('/')).filter((f) => !f.split('/').includes('_output'));
const stale = present.filter((f) => !files.has(f));
if (check) {
	const wrong = [...files].filter(([f, text]) => !present.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f);
	for (const f of [...wrong, ...stale]) console.error(`out of date: ${KEY}/${f}`);
	if (wrong.length || stale.length) process.exit(1);
} else {
	for (const f of stale) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
}
console.log(`${KEY}: ${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests${check ? ' are up to date' : ''}`);
