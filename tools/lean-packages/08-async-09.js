#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-09) for the results of `render()` with async content
 * from the Lean model (formal/lean/SvelteSSR/Pkg08Async09*.lean, `svelte-model pkg-08-async-09`):
 *
 * - read-*: reading `body` synchronously (async.ssr.sync-invalid, async.ssr.sync-independent-step, async.ssr.sync-pending);
 * - effect-pending: `$effect.pending()` in all kinds of places (async.ssr.effect-pending);
 * - failed-*, rejects: rejections during awaited renders (async.ssr.error-failed, async.ssr.error-rejects);
 * - signal-*: `getAbortSignal()` in renders that run side by side, and outside (async.ssr.abort-signal,
 *   async.ssr.abort-signal-outside-render);
 * - fork, fork-not-async: the functions that the server does not have (async.fork.server).
 *
 *   node tools/lean-packages/08-async-09.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-08-async-09';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- programs, in the JSON form of Pkg08Async09Command.lean ---------------------------------------

/** @typedef {any} Expr @typedef {any} Node */

const v = (/** @type {number} */ x) => ({ var: x });
const add = (/** @type {Expr} */ a, /** @type {Expr} */ b) => ({ op: [0, a, b] });
const then = (/** @type {Expr} */ a, /** @type {Expr} */ b) => ({ op: [1, a, b] });
const boom = (/** @type {Expr} */ a) => ({ op: [2, a, 0] });
const pair = (/** @type {Expr} */ a, /** @type {Expr} */ b) => ({ op: [3, a, b] });
const cond = (/** @type {Expr} */ c, /** @type {Expr} */ a, /** @type {Expr} */ b) => ({ cond: [c, a, b] });
const say = (/** @type {Expr} */ e) => ({ say: e });
const wait = (/** @type {number} */ p) => ({ await: { load: p } });
const promise = (/** @type {number} */ p) => ({ load: p });
const call = (/** @type {string} */ f) => ({ call: f });
const pending = { rune: '$effect.pending' };
/** A call of getAbortSignal, with the value `n`. */
const signal = (/** @type {Expr} */ n = 0) => then(call('getAbortSignal'), n);

const t = (/** @type {string} */ text) => ({ text });
const e = (/** @type {Expr} */ expr) => ({ expr });
const p = (/** @type {Node[]} */ ...kids) => ({ el: 'p', kids });
const el = (/** @type {string} */ tag, /** @type {Expr} */ attr, /** @type {Node[]} */ ...kids) => ({ el: tag, attr: ['title', attr], kids });
const iff = (/** @type {Expr} */ c, /** @type {Node[]} */ a, /** @type {Node[]} */ b = []) => ({ if: c, then: a, else: b });
const each = (/** @type {Expr} */ c, /** @type {number} */ x, /** @type {Node[]} */ ...kids) => ({ each: c, as: x, kids });
const block = (/** @type {Expr} */ c, /** @type {Node[]} */ a, /** @type {number} */ x, /** @type {Node[]} */ b) => ({ await: c, pending: a, as: x, then: b });
/** A component with the prop `x0`. */
const comp = (/** @type {Expr} */ prop, /** @type {any[]} */ script, /** @type {Node[]} */ ...kids) => ({ comp: 0, prop, script, kids });
const failed = (/** @type {Node[]} */ kids, /** @type {Node[]} */ f, x = 9) => ({ boundary: kids, failed: [x, f] });
const F = [t('F:'), e(v(9))];
const pend = (/** @type {Node[]} */ kids, /** @type {Node[]} */ f) => ({ boundary: kids, pending: f });
const plain = (/** @type {Node[]} */ ...kids) => ({ boundary: kids });

const settle = (/** @type {number} */ q, /** @type {any} */ x) => ({ settle: [q, x] });
const reject = (/** @type {number} */ q, /** @type {any} */ x) => ({ reject: [q, x] });
const read = (/** @type {number} */ n, /** @type {string | undefined} */ transform = undefined) => ({ read: n, ...(transform && { transform }) });
const render = (/** @type {number} */ n, /** @type {string | undefined} */ transform = undefined) => ({ await: n, ...(transform && { transform }) });
const outside = { outside: true };
const all = (/** @type {any[]} */ l, /** @type {(n: number) => any} */ f) => l.map((_, n) => f(n));

const INVALID = [
	// async expressions in every kind of place, after content that is rendered before
	[p(e(say(1))), e(wait(0)), e(say(2))],
	[el('p', wait(0), e(say(1)))],
	[iff(wait(0), [e(say(1))])],
	[each(pair(1, 2), 1, e(cond({ op: [4, v(1), 2] }, wait(0), 1)))],
	[block(wait(0), [], 1, [])],
	[comp(wait(0), [], t('a'))],
	// in a child component, in boundaries that have no pending snippet, and in a pending snippet
	[p(plain(failed([comp(1, [[null, say(v(0))]], p(e(wait(0))))], F)))],
	[pend([t('c')], [e(wait(0))])],
	// content that depends on a script step: on a binding of the statement with the await, on one of a later statement,
	// and on an assignment; in an attribute, a block and a prop
	[comp(1, [[null, say(1)], [1, wait(0)], [null, say(2)]], t('a'), e(v(1)))],
	[comp(1, [[null, wait(0)], [1, 5]], el('p', v(1)))],
	[comp(1, [[1, 5], [null, wait(0)], [1, 6]], e(v(0)), iff(v(1), [t('a')]))],
	[comp(1, [[1, wait(0)]], comp(add(v(1), 1), [], t('a')))]
];

// boundaries with a failed snippet around an async expression, around content that depends on a script step, and around a
// boundary whose failed snippet reaches an async expression itself
const HANDLED = [
	[t('a'), failed([p(e(say(1))), e(wait(0)), e(say(2))], [...F, e(say(3))]), t('b')],
	[comp(1, [[1, wait(0)]], failed([t('gone'), e(v(1))], F), t('c'), e(v(0)))],
	[failed([failed([e(wait(0))], [t('inner'), e(wait(1))])], F)],
	[failed([p(plain(e(wait(0))))], F), failed([pend([e(wait(1))], [t('P')])], F)]
];

const REACHED = [
	// async expressions that the rendering does not reach
	[iff(0, [e(wait(0))], [t('else')]), each(0, 1, e(wait(0)))],
	[comp(0, [[null, wait(0)], [1, 5]], iff(v(0), [e(v(1))], [t('else')]))],
	// an exception before it, and one that a boundary handles
	[e(boom('early')), e(wait(0))],
	[failed([t('gone'), e(boom('early')), e(wait(0))], F)],
	[failed([e(boom('early'))], [e(wait(0))])],
	// a promise is a value, also for an await block
	[e({ op: [4, promise(0), 1] }), block(promise(0), [t('pending')], 1, [e(v(1))]), block(7, [], 1, [e(v(1))])]
];

/** The scripts wait for the promises `q` and `q + 1`. */
const independent = (/** @type {number} */ q) => [
	[comp(4, [[null, say(1)], [1, wait(q)], [null, say(2)]], p(t('static'), e(v(0))))],
	[comp(4, [[1, 5], [2, wait(q)], [3, 6]], p(e(v(1))), iff(v(1), [comp(v(1), [[1, add(v(0), 1)], [null, wait(q + 1)]], el('b', v(1), e(v(0))))]), pend([e(v(2))], [e(v(1))]))]
];
// the promises 0 and 1 never settle; the last script throws before its first suspension
const INDEPENDENT = [...independent(0), ...independent(2), [comp(4, [[null, { await: boom('start') }]], t('static'))]];

const PENDING = [
	[p(t('a')), pend([p(e(wait(0)))], [t('P1')]), t('b')],
	[
		comp(3, [[1, 2]],
			pend([comp(wait(0), [[1, wait(1)]], e(v(1))), e(say(1)), e(boom('never'))], [p(e(add(v(0), v(1))))]),
			each(pair(1, 2), 2, pend([iff(wait(2), [])], [e(v(2))])),
			{ boundary: [e(wait(0))], pending: [t('P3')], failed: [9, F] })
	]
];

const EFFECT_PENDING = [
	[
		e(pending), el('p', pending, e(add(pending, 1))), iff(pending, [t('some')], [t('none')]),
		comp(pending, [[1, add(pending, 0)], [2, wait(0)], [3, add(pending, v(2))]], e(v(0)), t(' '), e(v(1)), t(' '), e(v(3)), t(' '), e(pending)),
		plain(e(wait(1)), t(' '), e(pending), e(then(wait(1), pending))),
		pend([e(wait(2)), e(pending)], [e(pending)]),
		failed([e(boom(pending))], [e(v(9)), e(pending)])
	],
	[e(pending), el('p', pending, e(add(pending, 1))), pend([e(wait(2))], [e(pending)])]
];

/** Calls of `fork` in components without async content. */
const FORK = [
	[comp(1, [[null, say(1)], [1, call('fork')], [null, say(2)]], t('a'))],
	[p(e(say(3)), e(then(call('fork'), 1)))],
	[el('p', call('fork'), e(say(4)))],
	[iff(call('fork'), [], [t('else')])],
	[failed([t('gone'), comp(then(call('fork'), 1), [], t('a'))], F)]
];

/** Contents of a boundary that fail when promise 0 rejects. */
const REJECTING = [
	[t('gone'), p(e(wait(0)), e(add(wait(1), 1)))],
	[el('p', add('a', wait(0)), t('gone'))],
	[iff(wait(1), [p(e(wait(0)))])],
	[each(pair(1, 2), 1, e(cond({ op: [4, v(1), 2] }, wait(0), v(1))))],
	[comp(1, [[1, wait(1)], [null, wait(0)], [null, say('not reached')]], t('gone'))],
	[comp(wait(1), [[1, wait(0)]], e(v(0)), e(v(1)))],
	[plain(t('gone'), e(wait(0)))],
	// two pieces of content fail
	[p(e(wait(0))), t('gone'), e(add(wait(0), 1))]
];

/** `async: false`: the components are compiled without `experimental.async`. */
/** @type {{ name: string, spec: string[], description: string, async?: boolean, programs: Node[][], inputs: any[] }[]} */
const CASES = [
	{
		name: 'read-invalid',
		spec: ['async.ssr.sync-invalid'],
		description: 'reading the result throws await_invalid when the rendering reaches an async expression in a tag, attribute, block or prop, or content that depends on a script step; what comes before is evaluated, and nothing after it',
		programs: INVALID,
		inputs: [...all(INVALID, (n) => read(n)), read(0)]
	},
	{
		name: 'read-invalid-handled',
		spec: ['async.ssr.sync-invalid', 'svelte-boundary.server.failed'],
		description: 'await_invalid is an exception of the content that reaches the async expression: with transformError, the nearest boundary with a failed snippet is that snippet; without it, or when transformError throws, the read fails',
		programs: HANDLED,
		inputs: [...all(HANDLED, (n) => read(n, 'value')), ...all(HANDLED, (n) => read(n)), ...all(HANDLED, (n) => read(n, 'throw'))]
	},
	{
		name: 'read-reached',
		spec: ['async.ssr.sync-invalid', 'svelte-boundary.server.failed', 'await.server.pending'],
		description: 'only async expressions that the rendering reaches count: not those of other branches, nor those after an exception',
		programs: REACHED,
		inputs: [...all(REACHED, (n) => read(n)), read(3, 'value'), read(4, 'value')]
	},
	{
		name: 'read-independent',
		spec: ['async.ssr.sync-independent-step', 'async.script.suspend'],
		description: 'script steps on which no content depends: reading the result gives the rendered template at once, without the rest of the script; awaiting it gives the same when the script has run',
		programs: INDEPENDENT,
		inputs: [read(0), read(1), read(4), render(2), render(3), settle(3, 1), settle(2, 1), render(4)]
	},
	{
		name: 'read-pending',
		spec: ['async.ssr.sync-pending', 'async.ssr.pending'],
		description: 'all async work is in the content of boundaries with a pending snippet: reading and awaiting the result give the snippets at once, and the content is not evaluated',
		programs: PENDING,
		inputs: [read(0), read(1, 'value'), render(0), render(1, 'value')]
	},
	{
		name: 'effect-pending',
		spec: ['async.ssr.effect-pending'],
		description: '$effect.pending() is 0 in tags, attributes, blocks, props, scripts before and after an await, and pending and failed snippets, also while other content waits',
		programs: EFFECT_PENDING,
		inputs: [render(0, 'value'), read(1), settle(1, 5), settle(0, 7)]
	},
	{
		name: 'await-block',
		spec: ['async.expr.await-block', 'await.server.pending', 'async.ssr.error-rejects'],
		description: 'an await block whose expression contains an await is rendered as its pending branch at once, also when the run rejects or throws; but the expression waits for script steps, and a rejection of these counts',
		programs: [
			[block(wait(0), [t('P1')], 1, [e(v(1))]), block(then(wait(0), 1), [], 1, [t('gone')]), block(then(call('fork'), wait(0)), [t('P2')], 1, [])],
			[failed([comp(1, [[1, wait(1)]], block({ await: v(1) }, [t('P3')], 2, []))], F)]
		],
		inputs: [render(0), render(1), render(1, 'value'), reject(0, 'no'), reject(1, 'step')]
	},
	{
		name: 'failed-snippet',
		spec: ['async.ssr.error-failed'],
		description: 'a rejection in the content of a boundary, in a tag, attribute, block, component or script step: the boundary is its failed snippet with the value of transformError, and the other content is not affected',
		programs: REJECTING.map((c) => [t('before '), el('div', 'x', failed(c, F)), e(wait(1))]),
		inputs: [...all(REJECTING, (n) => render(n, 'value')), settle(1, 1), reject(0, 'no')]
	},
	{
		name: 'failed-nested',
		spec: ['async.ssr.error-failed', 'async.ssr.error-rejects', 'svelte-boundary.server.transform-throws', 'svelte-boundary.server.failed-throws'],
		description: 'nested boundaries: the innermost one with a failed snippet handles a rejection; when its snippet or transformError fails, the next one does; a failed snippet can await',
		programs: [
			[failed([t('outer '), failed([e(wait(0))], [t('inner '), e(v(8)), e(wait(1))], 8), e(wait(1))], F)],
			[failed([t('gone'), failed([e(wait(0))], [e(wait(2))])], F)],
			[t('a'), failed([plain(failed([e(wait(1))], F), t(' ok ')), plain(e(wait(0)))], F)]
		],
		inputs: [render(0, 'value'), render(1, 'value'), render(2, 'value'), render(1, 'throw'), reject(0, 'no'), settle(1, 1), reject(2, 'two')]
	},
	{
		name: 'rejects',
		spec: ['async.ssr.error-rejects'],
		description: 'the promise of render() is rejected with the reason of a rejection when transformError is not given, or when no boundary around the content has a failed snippet, also for a script on which nothing depends',
		programs: [
			...REJECTING.map((c) => [t('before '), failed(c, F), e(wait(1))]),
			...REJECTING.map((c) => [t('before '), plain(...c), failed([e(wait(1))], F)]),
			[comp(1, [[1, wait(0)]], t('static'))]
		],
		inputs: [
			...all(REJECTING, (n) => render(n)), ...all(REJECTING, (n) => render(n + REJECTING.length, 'value')), render(2 * REJECTING.length), read(2 * REJECTING.length),
			settle(1, 1), reject(0, 'no')
		]
	},
	{
		name: 'signal-renders',
		spec: ['async.ssr.abort-signal', 'async.ssr.abort-signal-outside-render'],
		description: 'getAbortSignal() in renders that run side by side: every call of a render, in scripts, tags, blocks and children, before and after awaits, returns the signal of the render, which is aborted when the render has ended; a call outside any render returns a new signal that is never aborted',
		programs: [
			[
				comp(1, [[null, signal()], [1, wait(0)], [2, signal(5)], [3, wait(1)]],
					e(signal(1)), el('p', signal(2), e(signal(3))), iff(v(1), [e(signal(4))]), comp(v(3), [[null, signal()]], e(add(v(0), signal(6)))), e(v(2)))
			],
			[comp(1, [[null, signal()]], e(wait(2)), e(signal(7)))]
		],
		inputs: [outside, render(0), render(0), render(1), outside, settle(0, 'x'), read(1), settle(2, 'y'), outside, settle(1, 'z'), outside]
	},
	{
		name: 'signal-failed',
		spec: ['async.ssr.abort-signal'],
		description: 'the signal of a render that fails is aborted; a failed snippet is part of the render, and the signal is not aborted while it is rendered',
		programs: [
			[comp(1, [[null, signal()]], e(wait(0)), e(wait(1)))],
			[failed([e(signal(1)), e(wait(0))], [e(signal(2)), e(wait(2)), e(signal(3)), e(v(9))])],
			[e(signal(1)), e(boom('sync'))]
		],
		inputs: [render(0), render(1, 'value'), render(2), read(2), read(0), settle(1, 1), reject(0, 'no'), settle(2, 1)]
	},
	{
		name: 'fork',
		spec: ['async.fork.server', 'async.ssr.error-failed', 'async.ssr.error-rejects'],
		description: 'fork, mount, hydrate and unmount throw lifecycle_function_unavailable during server rendering, in a script before and after an await, in a tag and in a component in a boundary; a call that is not reached does nothing',
		programs: [
			[comp(1, [[null, call('fork')], [null, say(1)]], t('a'))],
			[comp(1, [[1, wait(0)], [null, call('fork')], [null, say(1)]], t('a'))],
			[failed([t('gone'), comp(1, [], p(e(then(say(2), then(call('fork'), 1)))))], F)],
			[failed([e(then(wait(0), then(call('fork'), 1)))], F)],
			[e(cond(0, call('fork'), 1)), pend([e(call('fork'))], [t('P')])],
			...['mount', 'hydrate', 'unmount'].map((f) => [e(call(f))])
		],
		inputs: [
			read(0), render(0), render(1), read(1), read(2), read(2, 'value'), render(2, 'value'), render(3), render(3, 'value'), read(4), render(4), read(5), read(6), read(7),
			settle(0, 1)
		]
	},
	{
		name: 'fork-not-async',
		spec: ['async.fork.server'],
		description: 'fork throws lifecycle_function_unavailable during server rendering also outside async mode, in a script, a tag, an attribute, a block and a prop',
		async: false,
		programs: FORK,
		inputs: [...all(FORK, (n) => read(n)), ...all(FORK, (n) => read(n, 'value'))]
	}
];

// ---- components ---------------------------------------------------------------------------------

/**
 * `r` names the prop with the number of the render. Scripts have it under another name than the template: svelte 5.59.2 lets
 * content wait for a script step that only passes a variable of the content to a function, or calls a function that the content
 * calls. For the same reason the functions have other names in scripts.
 * @param {Expr} x @param {Set<string>} fns @param {'r' | 's'} r @returns {string}
 */
function js(x, fns, r) {
	const go = (/** @type {Expr} */ y) => js(y, fns, r);
	const api = r === 's' ? 'io' : 'api';
	if (typeof x === 'number') return String(x);
	if (typeof x === 'string') return `'${x}'`;
	if ('var' in x) return `x${x.var}`;
	if (x === pending) return '$effect.pending()';
	if ('say' in x) return `${api}.say(${r}, ${go(x.say)})`;
	if ('load' in x) return `${api}.load(${r}, ${x.load})`;
	if ('await' in x) return `(await ${go(x.await)})`;
	if ('cond' in x) return `(${x.cond.map(go).join(' ? ').replace(/ \? ([^?]*)$/, ' : $1')})`;
	if ('call' in x) {
		const f = x.call;
		const args = /** @type {Record<string, string>} */ ({ fork: '() => {}', mount: 'null, {}', hydrate: 'null, {}', unmount: '{}' })[f] ?? '';
		const name = r === 's' ? `${f}InScript` : f;
		fns.add(r === 's' ? `${f} as ${name}` : f);
		return f === 'getAbortSignal' ? `${api}.signal(${r}, ${name}())` : `${name}(${args})`;
	}
	const [f, a, b] = x.op;
	return [`(${go(a)} + ${go(b)})`, `${api}.last(${go(a)}, ${go(b)})`, `${api}.boom(${go(a)})`, `[${go(a)}, ${go(b)}]`, `(${go(a)} === ${go(b)})`][f];
}

/**
 * The file of a component, and those of its children.
 * @param {string} name @param {any[]} script @param {Node[]} kids @param {Record<string, string>} files @param {boolean} [prop]
 */
function component(name, script, kids, files, prop = true) {
	/** @type {Set<string>} */
	const fns = new Set();
	/** @type {string[]} */
	const children = [];
	const nodes = (/** @type {Node[]} */ l) => l.map(node).join('');
	/** @param {Node} n @returns {string} */
	function node(n) {
		if ('text' in n) return n.text;
		if ('expr' in n) return `{${js(n.expr, fns, 'r')}}`;
		if ('el' in n) return `<${n.el}${n.attr ? ` ${n.attr[0]}={${js(n.attr[1], fns, 'r')}}` : ''}>${nodes(n.kids)}</${n.el}>`;
		if ('if' in n) return `{#if ${js(n.if, fns, 'r')}}${nodes(n.then)}${n.else.length ? `{:else}${nodes(n.else)}` : ''}{/if}`;
		if ('each' in n) return `{#each ${n.each === 0 ? '[]' : js(n.each, fns, 'r')} as x${n.as}}${nodes(n.kids)}{/each}`;
		if ('await' in n) return `{#await ${js(n.await, fns, 'r')}}${nodes(n.pending)}{:then x${n.as}}${nodes(n.then)}{/await}`;
		if ('comp' in n) {
			const child = `${name}_${children.length}`;
			children.push(child);
			component(child, n.script, n.kids, files);
			return `<${child} x0={${js(n.prop, fns, 'r')}} {r} s={r} />`;
		}
		const f = n.failed ? `{#snippet failed(x${n.failed[0]})}${nodes(n.failed[1])}{/snippet}` : '';
		const q = n.pending ? `{#snippet pending()}${nodes(n.pending)}{/snippet}` : '';
		return `<svelte:boundary>${nodes(n.boundary)}${q}${f}</svelte:boundary>`;
	}
	const markup = nodes(kids);
	const known = new Set([0]);
	const code = script.map(([x, y]) => {
		const value = js(y, fns, 's').replace(/^\((await .*)\)$/, '$1');
		if (x === null) return `${value};`;
		const dec = known.has(x) ? '' : 'let ';
		known.add(x);
		return `${dec}x${x} = ${value};`;
	});
	files[`${name}.svelte`] = [
		'<script>',
		...(fns.size ? [`import { ${[...fns].sort().join(', ')} } from 'svelte';`] : []),
		"import { api, api as io } from './api.js';",
		...children.map((c) => `import ${c} from './${c}.svelte';`),
		'',
		`let { ${prop ? 'x0, ' : ''}r, s } = $props();`,
		...code
	].map((l) => (l && l !== '<script>' ? `\t${l}` : l)).join('\n') + `\n</script>\n\n${markup}\n`;
}

const API = `/** The code of a Svelte error, or the thrown value. */
export const code = (e) => (e instanceof Error ? (/^\\w+/.exec(e.message)?.[0] ?? '') : String(e));
const promises = {};
const deferred = (p) => {
	const d = (promises[p] ??= Promise.withResolvers());
	d.promise.catch(() => {});
	return d;
};
/** The signals, by the render or the call outside any render that got them first. */
const signals = new Map();
let calls = 0;
export const api = {
	log: [],
	/** The new entries of the log by render: how renders that go on in the same step interleave is not specified. */
	take: () => api.log.splice(0).sort((a, b) => a[1] - b[1]),
	say(r, value) { api.log.push(['say', r, String(value)]); return value; },
	load(r, p) { api.log.push(['load', r, p]); return deferred(p).promise; },
	last(a, b) { return b; },
	boom(value) { throw value; },
	signal(r, signal) {
		if (!signals.has(signal)) signals.set(signal, r === null ? 'o' + calls++ : 'r' + r);
		api.log.push(['signal', r, signals.get(signal), signal.aborted]);
		return signal;
	},
	signals: () => [...signals].map(([signal, name]) => [name, signal.aborted]),
	resolve: (p, value) => deferred(p).resolve(value),
	reject: (p, value) => deferred(p).reject(value)
};
`;

/** @param {(typeof CASES)[number]} f @returns {Record<string, string>} */
function sources(f) {
	/** @type {Record<string, string>} */
	const files = { 'api.js': API };
	/** @type {string[]} */
	const props = [];
	f.programs.forEach((nodes, n) => {
		const root = nodes.length === 1 && 'comp' in nodes[0] && typeof nodes[0].prop === 'number' ? nodes[0] : null;
		if (root) component(`P${n}`, root.script, root.kids, files);
		else component(`P${n}`, [], nodes, files, false);
		props.push(root ? `{ x0: ${root.prop} }` : '{}');
	});
	files['main.svelte.js'] = `import { getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import { api, code } from './api.js';
${f.programs.map((_, n) => `import P${n} from './P${n}.svelte';\n`).join('')}
export { api };

const programs = [
${f.programs.map((_, n) => `\t[P${n}, ${props[n]}]`).join(',\n')}
];
const transforms = {
	value: (e) => 'T' + code(e),
	throw: (e) => { throw 'X' + code(e); }
};
let renders = 0;

/** Calls render() for a program, and records how the use of the result ends. */
function start(n, transform, use) {
	const r = renders++;
	const [component, props] = programs[n];
	const result = render(component, { props: { ...props, r, s: r }, transformError: transforms[transform] });
	use(
		result,
		(body) => api.log.push(['ended', r, body.replace(/<!--.*?-->/g, '')]),
		(e) => api.log.push(['failed', r, code(e)])
	);
}

export function input({ read, await: awaited, transform, settle, reject, outside }) {
	if (read !== undefined) {
		start(read, transform, (result, ended, failed) => {
			let body;
			try { body = result.body; } catch (e) { return failed(e); }
			ended(body);
		});
	}
	if (awaited !== undefined) start(awaited, transform, (result, ended, failed) => result.then((r) => ended(r.body), failed));
	if (settle) api.resolve(...settle);
	if (reject) api.reject(...reject);
	if (outside) api.signal(null, getAbortSignal());
}
`;
	return files;
}

/** @param {(typeof CASES)[number]} f @param {any[]} steps */
function test(f, steps) {
	const hasSignals = steps.some((s) => s.signals.length);
	const list = steps.map((s, k) => ({ ...f.inputs[k], log: s.log.toSorted((/** @type {any[]} */ a, /** @type {any[]} */ b) => a[1] - b[1]), ...(hasSignals && { signals: s.signals }) }));
	return `// Generated by tools/lean-packages/08-async-09.js from the Lean model of render results with async content
// (formal/lean/SvelteSSR/Pkg08Async09*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** After each input: what the renders have done and how they ended${hasSignals ? ', and whether the signals so far are aborted' : ''}. */
const steps = [
${list.map((x) => `\t${JSON.stringify(x)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(f.spec)},
	description: ${JSON.stringify(`${f.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: ${f.async ?? true} } },

	async testServer({ assert, module }) {
		for (const [n, { log, ${hasSignals ? 'signals, ' : ''}...input }] of steps.entries()) {
			module.input(input);
			for (let k = 0; k < 3; k++) await new Promise((r) => setTimeout(r));
			assert.deepEqual(module.api.take(), log, 'log ' + n);${hasSignals ? `
			assert.deepEqual(module.api.signals(), signals, 'signals ' + n);` : ''}
		}
	}
});
`;
}

// ---- generation ---------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
for (const f of CASES) {
	const programs = f.programs.map((nodes) => (nodes.length === 1 ? nodes[0] : { el: '#', kids: nodes }));
	const wrapped = programs.map((n) => (n.el === '#' ? { if: 1, then: n.kids } : n));
	const out = JSON.parse(execFileSync(BIN, ['pkg-08-async-09'], { input: JSON.stringify({ programs: wrapped, inputs: f.inputs }), encoding: 'utf8' }));
	if (out.error) throw new Error(`${f.name}: ${out.error}`);
	for (const [file, text] of Object.entries(sources(f))) files.set(`${f.name}/${file}`, text);
	files.set(`${f.name}/test.js`, test(f, out.steps));
}

const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((x) => x.isFile()).map((x) => path.relative(OUT, path.join(x.parentPath, x.name)).split(path.sep).join('/'))
	: [];
const extra = present.filter((f) => !files.has(f));
if (check) {
	const problems = extra.map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const file = path.join(OUT, f);
		if (!fs.existsSync(file)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(file, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const file = path.join(OUT, f);
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, text);
	}
	console.log(`${KEY}: ${CASES.length} tests`);
}
