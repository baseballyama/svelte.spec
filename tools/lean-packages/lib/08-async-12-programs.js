/**
 * The programs of tools/lean-packages/08-async-12.js: for every position of async.suspending.positions, a template
 * with an async expression there, and a list of inputs. The expression of the position reads the source 0; most
 * programs also show the source 1, which changes in the same update.
 *
 * Expressions: `{src: i}`, `{loc: n}` (the n-th enclosing local, the innermost one being 0), `{lit: n}`,
 * `{add: [a, b]}`, `{q: id, req: e}` (`await q(id, e)`) and `{await: e}`.
 * `server`: the component is rendered on the server too; the settlements of the calls of the mount give the values.
 * `skipped`: the calls that the server does not make, because it does not evaluate the expression of a `{#key}` block.
 * Inputs: `{update: [[source, value], ...]}`, and `{settle: [id, request, n, value]}`, the settlement of the promise of
 * the n-th call `q(id, request)`; a negative value is a rejection.
 */

/** @param {number} i */
const src = (i) => ({ src: i });
/** @param {number} n */
const loc = (n) => ({ loc: n });
/** @param {number} n */
const lit = (n) => ({ lit: n });
/** @param {any} a @param {any} b */
const add = (a, b) => ({ add: [a, b] });
/** @param {number} id @param {any} [req] */
const q = (id, req = src(0)) => ({ q: id, req });
/** @param {any} e */
const text = (e) => ({ text: e });
/** @param {string} k @param {any[]} children @param {any[]} [attrs] */
const el = (k, children, attrs = []) => ({ el: k, attrs, children });
/** @param {any} e */
const b = (e) => el('b', [text(e)]);
/** @param {string} name @param {any} value @param {number} [part] */
const attr = (name, value, part = 0) => ({ pos: 'attr', name, part, value });
/** @param {[number, number][]} ws */
const update = (...ws) => ({ update: ws });
/** @param {number} id @param {number} req @param {number} n @param {number} value */
const settle = (id, req, n, value) => ({ settle: [id, req, n, value] });

const S1 = b(src(1));
const POSITIONS = 'async.suspending.positions';

/** The inputs of most programs: the mount settles, then the expression changes together with the source 1. */
const change = (first = 11, second = 22) => [settle(0, 1, 0, first), update([0, 2], [1, 6]), settle(0, 2, 0, second)];

/** For every position, a `div` with a boundary with a `failed` snippet, and an expression at the position in it. */
const REJECTED = [
	text(q(0)),
	{ html: q(1) },
	el('p', [b(lit(1))], [attr('title', q(2))]),
	el('p', [b(lit(1))], [{ pos: 'spread', value: q(3) }]),
	el('p', [b(lit(1))], [{ pos: 'class', name: 'on', value: q(4) }]),
	el('p', [b(lit(1))], [{ pos: 'style', name: '--w', part: 0, value: q(5) }]),
	{ dyn: q(6), attrs: [], children: [b(lit(1))] },
	{ if: q(7), then: [b(lit(1))], else: [b(lit(2))] },
	{ if: lit(0), then: [b(lit(1))], else: [{ if: q(8), then: [b(lit(2))], else: [b(lit(3))] }] },
	{ each: q(9), keyed: false, body: [b(loc(0))], else: [b(lit(1))] },
	{ key: q(10), body: [b(lit(1))] },
	{ gate: 'component', items: [q(11)], body: [b(loc(0))] }
].map((n) => el('div', [{ boundary: true, failed: true, attrs: [], children: [n] }]));

/**
 * @type {Array<{ name: string, server?: boolean, skipped?: number[], what: string, spec?: string[], sources?: number[], template: any[], inputs: any[] }>}
 */
export const PROGRAMS = [
	{
		name: 'text',
		server: true,
		what: 'expression tags with several awaits, and state read after an await',
		spec: ['async.expr.value', 'async.expr.update', 'async.expr.context-restored'],
		template: [el('p', [text(add(q(0), src(1)))]), el('p', [text(add(q(1, lit(3)), q(2, src(1))))]), S1],
		inputs: [
			settle(0, 1, 0, 100), settle(1, 3, 0, 7), settle(2, 5, 0, 70),
			update([1, 6]), settle(0, 1, 1, 200), settle(1, 3, 1, 8), settle(2, 6, 0, 80)
		]
	},
	{
		name: 'title',
		server: true,
		what: 'expression tags of `title` and an attribute of `meta` in `svelte:head`',
		template: [el('svelte:head', [el('title', [text(q(0)), text(src(1))]), el('meta', [], [attr('content', q(1))])]), S1],
		inputs: [settle(1, 1, 0, 33), settle(0, 1, 0, 11), update([0, 2], [1, 6]), settle(0, 2, 0, 22), settle(1, 2, 0, 44)]
	},
	{
		name: 'attribute',
		server: true,
		what: 'an attribute, an attribute with several expressions, and the content of the element, evaluated concurrently',
		spec: ['async.expr.concurrent'],
		template: [el('p', [text(q(3))], [attr('title', q(0)), attr('lang', q(1), 0), attr('lang', q(2), 1)]), S1],
		inputs: [
			settle(1, 1, 0, 1), settle(0, 1, 0, 11), settle(3, 1, 0, 3), settle(2, 1, 0, 2),
			update([0, 2], [1, 6]), settle(3, 2, 0, 33), settle(2, 2, 0, 22), settle(1, 2, 0, 111), settle(0, 2, 0, 5)
		]
	},
	{
		name: 'spread',
		server: true,
		what: 'a spread attribute',
		template: [el('p', [S1], [{ pos: 'spread', value: q(0) }])],
		inputs: change()
	},
	{
		name: 'class-style',
		server: true,
		what: 'a `class:` and a `style:` directive',
		template: [el('p', [S1], [{ pos: 'class', name: 'on', value: q(0) }, { pos: 'style', name: '--w', part: 0, value: q(1) }])],
		inputs: [settle(0, 1, 0, 1), settle(1, 1, 0, 3), update([0, 2], [1, 6]), settle(1, 2, 0, 4), settle(0, 2, 0, 0)]
	},
	{
		name: 'event-attributes',
		what: 'event attributes of `svelte:window`, `svelte:document`, `svelte:body` and an element',
		template: [...['svelte:window', 'svelte:document', 'svelte:body', 'button'].map((k) => el(k, [], [attr('onping', q(0))])), S1],
		inputs: [
			settle(0, 1, 0, 11), settle(0, 1, 1, 12), settle(0, 1, 2, 13), settle(0, 1, 3, 14), update([0, 2], [1, 6]),
			settle(0, 2, 0, 21), settle(0, 2, 1, 22), settle(0, 2, 2, 23), settle(0, 2, 3, 24)
		]
	},
	{
		name: 'boundary-attribute',
		what: 'an attribute of `svelte:boundary`',
		template: [{ boundary: true, attrs: [attr('onerror', q(0))], children: [S1] }],
		inputs: change()
	},
	{
		name: 'svelte-element',
		server: true,
		what: 'the tag, the attributes and the content of `svelte:element`; no element for no tag',
		spec: ['async.expr.untaken-branch'],
		template: [{ dyn: q(0), attrs: [attr('title', q(1, src(1)))], children: [text(q(2, src(1)))] }, S1],
		inputs: [
			settle(0, 1, 0, 1), settle(1, 5, 0, 10), settle(2, 5, 0, 20),
			update([0, 2]), settle(0, 2, 0, 2), settle(2, 5, 1, 21), settle(1, 5, 1, 11),
			update([0, 3]), settle(0, 3, 0, 0), update([1, 6])
		]
	},
	{
		name: 'if',
		server: true,
		what: 'the condition of `{#if}`: the content of the branches is not evaluated before it is known',
		spec: ['async.expr.untaken-branch', 'async.batch.new-content'],
		template: [{ if: q(0), then: [b(q(1, src(1)))], else: [b(q(2, src(1)))] }, S1],
		inputs: [
			settle(0, 1, 0, 1), settle(1, 5, 0, 10),
			update([0, 2]), settle(0, 2, 0, 0), settle(2, 5, 0, 20)
		]
	},
	{
		name: 'else-if',
		what: 'the expression of `{:else if}`, evaluated only when the first condition fails',
		spec: ['async.expr.untaken-branch'],
		template: [{ if: src(0), then: [b(lit(1))], else: [{ if: q(0, src(1)), then: [b(lit(2))], else: [b(lit(3))] }] }],
		inputs: [
			update([0, 0]), settle(0, 5, 0, 1), update([1, 6]), settle(0, 6, 0, 0), update([0, 1]), update([1, 7])
		]
	},
	{
		name: 'else-if-mount',
		server: true,
		what: 'the expressions of `{#if}` and `{:else if}` at the mount, the second one evaluated only when the first is false',
		spec: ['async.expr.untaken-branch'],
		template: [
			{ if: q(0), then: [b(lit(1))], else: [{ if: q(1, src(1)), then: [b(q(2, src(1)))], else: [b(q(3))] }] },
			S1
		],
		inputs: [settle(0, 1, 0, 0), settle(1, 5, 0, 1), settle(2, 5, 0, 20)]
	},
	{
		name: 'each',
		server: true,
		what: 'the collection of a keyed `{#each}`: only the new item is evaluated after an update',
		spec: ['async.batch.new-content'],
		template: [{ each: q(0), keyed: true, body: [b(add(q(1, loc(0)), loc(0)))], else: [b(q(2, src(1)))] }],
		inputs: [
			settle(0, 1, 0, 12), settle(1, 2, 0, 200), settle(1, 1, 0, 100),
			update([0, 2]), settle(0, 2, 0, 31), settle(1, 3, 0, 300),
			update([0, 3], [1, 6]), settle(0, 3, 0, 0), settle(2, 6, 0, 9)
		]
	},
	{
		name: 'key',
		server: true,
		skipped: [0],
		what: 'the expression of `{#key}`: the content is created again for another value only',
		template: [{ key: q(0), body: [b(q(1, src(1)))] }],
		inputs: [
			settle(0, 1, 0, 1), settle(1, 5, 0, 10),
			update([0, 2]), settle(0, 2, 0, 2), settle(1, 5, 1, 20),
			update([0, 3]), settle(0, 3, 0, 2)
		]
	},
	{
		name: 'await',
		what: 'the expression of `{#await}`: nothing waits for it',
		spec: ['async.expr.await-block'],
		template: [{ awb: q(0), pending: [el('i', [text(src(1))])], then: [b(loc(0))], catch: [el('u', [text(loc(0))])] }, S1],
		inputs: [settle(0, 1, 0, 11), update([0, 2], [1, 6]), settle(0, 2, 0, -22), update([0, 3]), settle(0, 3, 0, 33)]
	},
	{
		name: 'await-content',
		what: 'the expression of `{#await}` with two awaits, and an async expression in the then branch',
		spec: ['async.expr.await-block', 'async.batch.new-content'],
		template: [{ awb: q(1, q(0)), pending: [el('i', [text(lit(0))])], then: [b(q(2, loc(0)))], catch: [] }, S1],
		inputs: [settle(0, 1, 0, 11), settle(1, 11, 0, 12), update([1, 6]), settle(2, 12, 0, 13)]
	},
	{
		name: 'html',
		server: true,
		what: 'an `{@html}` tag',
		template: [el('p', [{ html: q(0) }]), S1],
		inputs: change()
	},
	{
		name: 'render',
		server: true,
		what: 'the arguments of a `{@render}` tag',
		template: [{ gate: 'snippet', items: [q(0), q(1), src(1)], body: [b(add(loc(0), loc(2))), b(q(2, loc(0))), b(loc(1))] }, S1],
		inputs: [
			settle(0, 1, 0, 11), settle(1, 1, 0, 100), settle(2, 11, 0, 3),
			update([0, 2], [1, 6]), settle(1, 2, 0, 200), settle(0, 2, 0, 22), settle(2, 22, 0, 4)
		]
	},
	{
		name: 'prop',
		server: true,
		what: 'a prop and spread props of a component, read by its content',
		template: [{ gate: 'component', items: [q(0), q(1, lit(3)), src(1)], spread: [1], body: [b(add(loc(0), loc(1))), b(q(2, loc(0))), b(loc(2))] }, S1],
		inputs: [
			settle(0, 1, 0, 11), settle(1, 3, 0, 100), settle(2, 11, 0, 3),
			update([0, 2], [1, 6]), settle(0, 2, 0, 22), settle(2, 22, 0, 4)
		]
	},
	{
		name: 'const',
		server: true,
		what: 'the initializer of `{@const}`: what uses it waits, the other expressions do not',
		spec: ['async.expr.concurrent'],
		template: [{ if: lit(1), then: [{ const: q(0) }, b(loc(0)), b(q(1, loc(0))), { if: lit(1), then: [b(q(2))], else: [] }], else: [] }, S1],
		inputs: [
			settle(2, 1, 0, 3), settle(0, 1, 0, 11), settle(1, 11, 0, 12),
			update([0, 2], [1, 6]), settle(0, 2, 0, 11), settle(2, 2, 0, 4),
			update([0, 3]), settle(2, 3, 0, 5), settle(0, 3, 0, 13), settle(1, 13, 0, 14)
		]
	},
	{
		name: 'rejection',
		what: 'a rejection at each position is handled by the boundary around it',
		spec: ['async.error.boundary'],
		template: [...REJECTED, S1],
		inputs: REJECTED.map((_, i) => settle(i, 1, 0, -1 - i))
	},
	{
		name: 'pending-snippet',
		what: 'positions in a boundary with a `pending` snippet: the rest of the component does not wait for them',
		spec: ['async.pending.initial', 'async.pending.not-for-updates'],
		sources: [1, 5, 9],
		template: [
			{ boundary: true, pending: true, attrs: [], children: [el('p', [{ if: q(1), then: [b(q(2, src(2)))], else: [] }], [attr('title', q(0))])] },
			S1
		],
		inputs: [
			settle(1, 1, 0, 1), update([1, 6]), settle(0, 1, 0, 11), settle(2, 9, 0, 12),
			update([0, 2], [1, 7]), settle(1, 2, 0, 1), settle(0, 2, 0, 21)
		]
	},
	{
		name: 'overlapping',
		what: 'two updates of a condition and of an attribute that settle out of order, and an independent update',
		spec: ['async.batch.supersede', 'async.batch.independent'],
		sources: [1, 5, 9],
		template: [{ if: q(0), then: [el('b', [text(src(0))], [attr('title', q(1, src(2)))])], else: [el('i', [text(src(0))])] }, S1],
		inputs: [
			settle(0, 1, 0, 1), settle(1, 9, 0, 11),
			update([0, 2]), update([1, 6]), update([0, 3]), settle(0, 3, 0, 0)
		]
	},
	{
		name: 'destroyed',
		what: 'a branch with pending expressions of several positions is removed, and their outcomes are ignored',
		spec: ['async.expr.destroyed'],
		sources: [0, 5],
		template: [
			{ if: src(0), then: [{ if: q(0, src(1)), then: [b(lit(1))], else: [] }, { key: q(1, src(1)), body: [b(lit(2))] }, el('p', [], [attr('title', q(2, src(1)))])], else: [] },
			S1
		],
		inputs: [update([0, 1]), update([0, 0]), settle(0, 5, 0, 1), settle(1, 5, 0, -1), settle(2, 5, 0, 3), update([1, 6])]
	}
].map((p) => ({ sources: [1, 5], ...p, spec: [POSITIONS, ...(p.spec ?? [])] }));
