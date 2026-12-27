#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-07-reactivity-10) for the scheduling functions that `svelte`
 * exports on the server (sec-reactivity-server) from the Lean model (formal/lean/SvelteSSR/Pkg07Reactivity10*.lean,
 * `svelte-model pkg-07-reactivity-10`, whose definitions the theorems of the package are about).
 *
 * A test is a list of inputs: code of a module, which can render components, and settlements of promises. After each input
 * it compares with the model what every call of `flushSync()`, `untrack`, `tick`, `settled` and `getAbortSignal` returned,
 * the other output of the programs, and which signals are aborted.
 *
 * Not generated: `flushSync(fn)` (Annex E); calls in the rest of a statement after a top-level `await`, for which 5.59.2 loses
 * the context (Annex F, ssr-abort-signal-in-statement-after-await); calls outside every rendering while an expression with
 * two suspending awaits waits for the second one, which get the signal of that rendering in 5.59.2 (the cause is that of
 * sec-annex-f-ssr-context-leak); calls outside every rendering while a rendering whose boundary handled a rejection waits for
 * other work, which get the signal of that rendering in 5.59.2 (`#collect_content_async` in `renderer.js` leaves the context
 * of the `failed` snippet current).
 *
 *   node tools/lean-packages/07-reactivity-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const MODEL = process.env.SVELTE_MODEL ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-07-reactivity-10';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

// ---- programs, in the JSON form of Pkg07Reactivity10Command.lean -----------------------------------

/** @typedef {any} Exp @typedef {any} Node @typedef {{ script: any[], kids: Node[] }} Component */

const host = (/** @type {number} */ p) => ['host', p];
const get = (/** @type {number} */ x) => ['var', x];
const set = (/** @type {number} */ x, /** @type {Exp} */ e) => ['set', x, e];
const seq = (/** @type {Exp[]} */ ...es) => ['seq', ...es];
const add = (/** @type {Exp} */ a, /** @type {Exp} */ b) => ['add', a, b];
const say = (/** @type {Exp} */ e) => ['say', e];
const raise = (/** @type {Exp} */ e) => ['throw', e];
const attempt = (/** @type {Exp} */ a, /** @type {number} */ x, /** @type {Exp} */ b) => ['catch', a, x, b];
const untrack = (/** @type {Exp} */ e) => ['untrack', e];
const then = (/** @type {Exp} */ e, /** @type {number} */ x, /** @type {Exp} */ b) => ['then', e, x, b];
const [flush, tick, settled, signal] = [['flushSync'], ['tick'], ['settled'], ['signal']];
/** A component: the statements of its script, and its template. */
const component = (/** @type {any[]} */ script, /** @type {Node[]} */ ...kids) => ({ script, kids });
/** Render a component; `destroy` is the code of its `onDestroy` callback. */
const render = (/** @type {Component} */ c, /** @type {Exp} */ destroy = null) => ['render', c, destroy];
const start = (/** @type {Component} */ c, /** @type {Exp} */ destroy = null) => ['start', c, destroy];
/** `x = await e;` in a script. */
const wait = (/** @type {Exp} */ e, /** @type {number} */ x) => ({ await: e, as: x });
const expr = (/** @type {Exp} */ e) => ({ expr: e });
const comp = (/** @type {Component} */ c) => ({ comp: c });
/** `{x = await e, then}` in a template. */
const asyncExpr = (/** @type {Exp} */ e, /** @type {number} */ x, /** @type {Exp} */ t) => ({ await: e, as: x, then: t });
const boundary = (/** @type {Node[]} */ kids, /** @type {number} */ x, /** @type {Node[]} */ failed) => ({ boundary: kids, as: x, failed });

const code = (/** @type {Exp} */ e) => ({ code: e });
const settle = (/** @type {number} */ p, /** @type {any} */ v) => ({ settle: [p, v] });
const reject = (/** @type {number} */ p, /** @type {any} */ v) => ({ reject: [p, v] });

// ---- tests -----------------------------------------------------------------------------------------

const R = {
	flush: 'reactivity.server.flushsync',
	untrack: 'reactivity.server.untrack',
	tick: 'reactivity.server.tick',
	settled: 'reactivity.server.settled',
	signal: 'reactivity.server.abort-signal'
};

/** @type {Record<string, { spec: string[], description: string, async?: boolean, inputs: any[] }>} */
const TESTS = {
	'flush-untrack': {
		spec: [R.flush, R.untrack],
		description: 'flushSync() returns undefined, and untrack(fn) calls fn once and returns its result or throws its exception: in a module, in scripts, tags and children, nested, and after an exception',
		inputs: [
			code(seq(say(flush), set(0, 1), say(untrack(seq(set(0, add(get(0), 1)), flush, untrack(add(get(0), 40))))), say(get(0)))),
			code(seq(attempt(untrack(seq(set(0, add(get(0), 1)), raise('e'), set(0, 100))), 1, say(get(1))), say(get(0)), untrack(null))),
			code(render(component(
				[flush, set(0, untrack(seq(set(1, 5), 'script'))), say(get(0))],
				expr(seq(flush, say(untrack(get(1))))),
				comp(component([untrack(flush), set(1, add(get(1), 1))], expr(untrack(untrack(set(1, add(get(1), 1))))))),
				expr(seq(say(get(1)), flush))
			))),
			code(attempt(render(component([untrack(raise('from the script'))], expr(say('not reached')))), 1, say(get(1))))
		]
	},
	'flush-waiting': {
		spec: [R.flush, R.tick, R.settled],
		description: 'flushSync() does nothing: the callbacks that wait for settled promises run only after the code that called it, in a module and in a component',
		inputs: [
			code(seq(then(tick, 0, say('tick')), then(settled, 0, say('settled')), flush, say('module'), untrack(flush), say('end'))),
			code(seq(render(component([then(tick, 0, say('tick')), flush, say('script')], expr(seq(then(settled, 0, say('settled')), flush, say('tag'))))), flush, say('end')))
		]
	},
	'tick-settled': {
		spec: [R.tick, R.settled],
		description: 'tick() and settled() return promises that resolve to undefined: outside, in scripts and tags of a synchronous rendering, and awaited in a script and in tags of a rendering that waits',
		async: true,
		inputs: [
			code(seq(set(0, 1), then(tick, 0, seq(say(get(0)), set(0, 1), then(settled, 0, say(get(0))))))),
			code(seq(set(1, 1), set(2, 1), render(component([then(tick, 1, say(get(1)))], expr(then(settled, 2, say(get(2)))))))),
			code(seq(set(0, 1), set(1, 1), start(component([say('script'), wait(tick, 0), say(get(0)), wait(settled, 1), say(get(1))])))),
			code(seq(set(0, 1), start(component([], asyncExpr(tick, 0, say(get(0))))))),
			code(seq(set(0, 1), start(component([], asyncExpr(settled, 0, say(get(0)))))))
		]
	},
	'signal-outside': {
		spec: [R.signal],
		description: 'getAbortSignal() outside every rendering returns a new signal for each call, which is not aborted, also between renderings, after a failed one and in the callback of a promise that a component has left',
		inputs: [
			code(seq(signal, signal, untrack(signal))),
			code(seq(render(component([signal, then(tick, 0, signal)], expr(signal))), signal)),
			code(seq(attempt(render(component([signal], comp(component([raise('e')])))), 0, signal), signal)),
			code(signal)
		]
	},
	'signal-components': {
		spec: [R.signal],
		description: 'getAbortSignal() returns the same signal, not aborted, in the script, the tags, the children and the untrack callbacks of a rendering, also after a boundary whose content threw; it is aborted when the rendering has ended',
		inputs: [
			code(render(component(
				[signal, untrack(signal)],
				comp(component([signal], expr(signal), comp(component([], expr(signal))))),
				boundary(
					[expr(signal), comp(component([signal], comp(component([raise('e')]))))],
					0,
					[expr(seq(say(get(0)), signal)), comp(component([signal]))]
				),
				expr(signal)
			))),
			code(render(component([], comp(component([], expr(signal))), expr(signal))))
		]
	},
	'signal-nested-renderings': {
		spec: [R.signal],
		description: 'getAbortSignal() in a rendering inside the script of a component returns the signal of the inner rendering, and that of the outer one before and after it, also when the inner rendering throws or did not ask for a signal',
		inputs: [
			code(render(component(
				[
					signal,
					render(component([signal, render(component([], comp(component([signal])))), signal], expr(signal))),
					signal,
					attempt(render(component([signal], comp(component([signal, raise('e')])))), 0, seq(say(get(0)), signal)),
					untrack(render(component([]))),
					signal
				],
				expr(signal)
			))),
			code(render(component([render(component([signal])), signal]))),
			code(signal)
		]
	},
	'signal-awaited': {
		spec: [R.signal],
		description: 'getAbortSignal() in renderings that wait side by side, before and after awaits in scripts and tags, returns the signal of the rendering of the code; a synchronous rendering and calls outside have signals of their own meanwhile',
		async: true,
		inputs: [
			code(start(component([signal, wait(host(0), 0), signal, untrack(signal), wait(host(2), 1), signal], comp(component([signal]))))),
			code(start(component([wait(host(1), 2), signal, render(component([signal])), signal]))),
			code(seq(signal, render(component([signal])))),
			settle(1, 'b'),
			code(signal),
			settle(0, 'a'),
			code(start(component([], asyncExpr(host(3), 3, seq(say(get(3)), signal)), expr(signal)))),
			settle(3, 'd'),
			settle(2, 'c'),
			code(signal)
		]
	},
	'signal-after-end': {
		spec: [R.signal],
		description: 'getAbortSignal() in the work of a component that goes on after its rendering has ended does not throw, and returns the signal of that rendering, which is aborted then, whether or not it was asked for before',
		async: true,
		inputs: [
			code(render(component([signal, wait(host(0), 0), signal]))),
			code(render(component([wait(host(1), 1), signal, signal]))),
			code(signal),
			settle(0, 'a'),
			settle(1, 'b'),
			code(signal)
		]
	},
	'signal-rejected': {
		spec: [R.signal],
		description: 'A rendering fails when a promise that its component awaits is rejected, or when it throws after an await: its signal is aborted then, that of another rendering and those of calls outside are not',
		async: true,
		inputs: [
			code(start(component([signal, wait(host(0), 0), signal]))),
			code(start(component([signal, wait(host(1), 1), signal, raise('thrown')]))),
			code(start(component([signal, wait(host(2), 2), signal]))),
			code(signal),
			reject(0, 'rejected'),
			settle(1, 'b'),
			code(signal),
			settle(2, 'c')
		]
	},
	'signal-boundary-awaited': {
		spec: [R.signal, R.tick, R.settled],
		description: 'When the content of a boundary fails after an await, getAbortSignal() in its failed snippet returns the signal of the rendering, which is not aborted, also when the snippet fails in turn inside another boundary; work of the replaced content still gets this signal, before and after the end of the rendering',
		async: true,
		inputs: [
			code(start(component(
				[signal],
				boundary(
					[
						comp(component([wait(host(0), 0), signal, raise('late')])),
						comp(component([wait(host(1), 1), signal, wait(host(2), 1), signal]))
					],
					2,
					[expr(seq(say(get(2)), signal)), comp(component([signal, wait(tick, 3), say(get(3)), signal]))]
				),
				asyncExpr(host(3), 4, signal)
			))),
			code(start(component([], boundary(
				[boundary([asyncExpr(host(4), 5, null)], 6, [expr(seq(say(get(6)), signal)), comp(component([wait(settled, 5), signal, raise('again')]))])],
				7,
				[expr(seq(say(get(7)), signal))]
			), asyncExpr(host(5), 8, signal)))),
			code(signal),
			settle(0, 'a'),
			settle(1, 'b'),
			reject(4, 'rejected'),
			settle(3, 'd'),
			settle(5, 'f'),
			settle(2, 'c'),
			code(signal)
		]
	},
	'on-destroy': {
		spec: [R.flush, R.untrack, R.tick, R.settled, R.signal],
		description: 'The functions in onDestroy callbacks, which run when the content is complete, before the signal of the rendering is aborted: getAbortSignal() returns a new signal, or that of the rendering around it, also after the content has thrown',
		async: true,
		inputs: [
			code(render(
				component([signal], expr(signal)),
				seq(signal, flush, say(untrack(seq(signal, 7))), then(tick, 0, say(get(0))), then(settled, 0, say(get(0))), signal)
			)),
			code(render(component([
				signal,
				render(component([signal]), seq(signal, untrack(signal))),
				attempt(render(component([raise('e')]), signal), 0, seq(say(get(0)), signal)),
				attempt(render(component([signal]), seq(signal, raise('from the callback'))), 0, seq(say(get(0)), signal))
			]))),
			code(start(component([signal, wait(host(0), 0), signal]), seq(flush, signal, untrack(signal)))),
			code(signal),
			settle(0, 'a'),
			code(signal)
		]
	}
};

// ---- the programs in JavaScript ---------------------------------------------------------------------

/** The components of a test, in files C0.svelte, ... */
class Files {
	/** @type {Record<string, string>} */
	files = {};
	n = 0;

	/** @param {Component} c @param {Exp} [destroy] @returns {string} its name */
	add(c, destroy = null) {
		const name = `C${this.n++}`;
		/** @type {Set<string>} */
		const used = new Set();
		const script = c.script.map((s) =>
			s !== null && !Array.isArray(s) && typeof s === 'object'
				? `V[${s.as}] = await ${this.exp(s.await, used)};`
				: `${this.exp(s, used)};`
		);
		if (destroy !== null) {
			used.add('onDestroy');
			script.unshift(`onDestroy(() => ${this.exp(destroy, used)});`);
		}
		const kids = c.kids.map((k) => this.node(k, used, ''));
		this.files[`${name}.svelte`] =
			`<script>\n${indent([...imports(used), "import { V, api } from './api.js';", '', ...script].join('\n'))}\n</script>\n\n${kids.join('\n')}\n`;
		return name;
	}

	/** @param {Node} k @param {Set<string>} used @param {string} tab @returns {string} */
	node(k, used, tab) {
		if ('expr' in k) return `${tab}{api.none(${this.exp(k.expr, used)})}`;
		if ('await' in k) return `${tab}{api.none(V[${k.as}] = await ${this.exp(k.await, used)}, ${this.exp(k.then, used)})}`;
		if ('comp' in k) {
			const name = this.add(k.comp);
			used.add(name);
			return `${tab}<${name} />`;
		}
		const inner = (/** @type {Node[]} */ l, /** @type {string} */ t) => l.map((n) => this.node(n, used, t)).join('\n');
		return `${tab}<svelte:boundary>\n${inner(k.boundary, tab + '\t')}\n${tab}\t{#snippet failed(e)}\n${tab}\t\t{api.none(V[${k.as}] = e)}\n${inner(k.failed, tab + '\t\t')}\n${tab}\t{/snippet}\n${tab}</svelte:boundary>`;
	}

	/** @param {Exp} e @param {Set<string>} used @returns {string} */
	exp(e, used) {
		if (!Array.isArray(e)) return e === null ? 'undefined' : JSON.stringify(e).replace(/^"(.*)"$/, "'$1'");
		const [op, ...a] = e;
		const x = (/** @type {number} */ i) => this.exp(a[i], used);
		const call = (/** @type {string} */ f, arg = '') => {
			used.add(f);
			return `api.call('${f}', () => ${f}(${arg}))`;
		};
		const renders = (/** @type {string} */ f) => {
			const name = this.add(a[0], a[1]);
			used.add(name);
			used.add('render');
			return `api.${f}(render(${name}, api.options))`;
		};
		switch (op) {
			case 'host': return `api.host(${a[0]})`;
			case 'var': return `V[${a[0]}]`;
			case 'set': return `(V[${a[0]}] = ${x(1)})`;
			case 'seq': return `(${a.map((_, i) => x(i)).join(', ')})`;
			case 'add': return `(${x(0)} + ${x(1)})`;
			case 'say': return `api.say(${x(0)})`;
			case 'throw': return `api.raise(${x(0)})`;
			case 'catch': return `api.attempt(() => ${x(0)}, (e) => ((V[${a[1]}] = e), ${this.exp(a[2], used)}))`;
			case 'flushSync': return call('flushSync');
			case 'untrack': return call('untrack', `() => ${x(0)}`);
			case 'tick': return call('tick');
			case 'settled': return call('settled');
			case 'signal': return call('getAbortSignal');
			case 'render': return renders('read');
			case 'start': return renders('start');
			case 'then': return `api.then(${x(0)}, (v) => ((V[${a[1]}] = v), ${this.exp(a[2], used)}))`;
			default: throw new Error(`unknown operation ${op}`);
		}
	}
}

const FROM_SVELTE = ['onDestroy', 'flushSync', 'untrack', 'tick', 'settled', 'getAbortSignal'];

/** @param {Set<string>} used */
function imports(used) {
	const fns = FROM_SVELTE.filter((f) => used.has(f));
	return [
		...(fns.length ? [`import { ${fns.join(', ')} } from 'svelte';`] : []),
		...(used.has('render') ? ["import { render } from 'svelte/server';"] : []),
		...[...used].filter((n) => /^C\d+$/.test(n)).map((n) => `import ${n} from './${n}.svelte';`)
	];
}

const indent = (/** @type {string} */ s) => s.replace(/^(?=.)/gm, '\t');

const API = `/** The variables of the programs. */
export const V = [];
/** The signals, in the order in which they were first returned. */
const signals = [];
const promises = [];
const show = (v) =>
	v instanceof AbortSignal ? 'signal ' + number(v) : v instanceof Promise ? 'promise' : String(v);
const number = (s) => (signals.includes(s) ? signals.indexOf(s) : signals.push(s) - 1);
const deferred = (p) => {
	const d = (promises[p] ??= Promise.withResolvers());
	d.promise.catch(() => {});
	return d;
};

export const api = {
	options: { transformError: (e) => e },
	log: [],
	signals: () => signals.map((s) => s.aborted),
	/** Call a function of svelte, and record how the call ends. */
	call(name, fn) {
		let value;
		try {
			value = fn();
		} catch (e) {
			api.log.push([name, 'throws', show(e)]);
			throw e;
		}
		api.log.push(value instanceof AbortSignal ? [name, show(value), value.aborted] : [name, show(value)]);
		return value;
	},
	say: (v) => void api.log.push(['say', show(v)]),
	none: () => '',
	raise(e) { throw e; },
	attempt(a, b) {
		try { return a(); } catch (e) { return b(e); }
	},
	then: (p, fn) => void p.then(fn, () => {}),
	read: (result) => void result.body,
	start: (result) => result.then(() => undefined, () => undefined),
	host: (p) => deferred(p).promise,
	resolve: (p, v) => deferred(p).resolve(v),
	reject: (p, v) => deferred(p).reject(v)
};
`;

/** @param {string} name @param {(typeof TESTS)[string]} t @returns {Record<string, string>} */
function files(name, t) {
	const out = execFileSync(MODEL, ['pkg-07-reactivity-10'], {
		input: JSON.stringify({ hosts: 8, inputs: t.inputs }),
		encoding: 'utf8'
	});
	const { steps } = JSON.parse(out);
	const f = new Files();
	/** @type {Set<string>} */
	const used = new Set();
	/** @type {string[]} */
	const codes = [];
	const rows = t.inputs.map((i, n) => {
		const { log, signals } = steps[n];
		const input = 'code' in i ? { code: codes.push(`() => ${f.exp(i.code, used)}`) - 1 } : i;
		return `\t${JSON.stringify({ ...input, log, signals })}`;
	});
	const main = `${[...imports(used), "import { V, api } from './api.js';"].join('\n')}

export { api };

export const codes = [
${codes.map((c) => '\t' + c).join(',\n')}
];
`;
	const test = `// Generated by tools/lean-packages/07-reactivity-10.js from the Lean model of the functions of svelte on the server
// (formal/lean/SvelteSSR/Pkg07Reactivity10*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** After each input: what the calls returned and the programs said, and whether the signals so far are aborted. */
const steps = [
${rows.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(t.spec)},
	description: ${JSON.stringify(t.description + ' (server mode only: the server build of the functions; generated from the Lean model)')},
	kind: 'runtime',
	modes: ['server'],${t.async ? '\n\tcompileOptions: { experimental: { async: true } },' : ''}

	async testServer({ assert, module }) {
		const { api, codes } = module;
		for (const [n, { code, settle, reject, log, signals }] of steps.entries()) {
			if (code !== undefined) codes[code]();
			if (settle) api.resolve(...settle);
			if (reject) api.reject(...reject);
			for (let k = 0; k < 3; k++) await new Promise((r) => setTimeout(r));
			assert.deepEqual(api.log.splice(0), log, 'log ' + n);
			assert.deepEqual(api.signals(), signals, 'signals ' + n);
		}
	}
});
`;
	return { ...f.files, 'api.js': API, 'main.svelte.js': main, 'test.js': test };
}

/** @type {Map<string, string>} */
const wanted = new Map();
for (const [name, t] of Object.entries(TESTS)) {
	for (const [file, text] of Object.entries(files(name, t))) wanted.set(path.join(name, file), text);
}

const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true })
			.filter((e) => e.isFile())
			.map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
	: [];

if (check) {
	const bad = [
		...[...wanted].filter(([f, text]) => !present.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f),
		...present.filter((f) => !wanted.has(f))
	];
	if (bad.length) {
		console.error(`${KEY}: out of date:\n${bad.map((f) => '  ' + f).join('\n')}`);
		process.exit(1);
	}
	console.log(`${KEY}: ${Object.keys(TESTS).length} tests up to date`);
} else {
	for (const f of present) if (!wanted.has(f)) fs.rmSync(path.join(OUT, f));
	for (const d of fs.existsSync(OUT) ? fs.readdirSync(OUT) : []) {
		if (!(d in TESTS)) fs.rmSync(path.join(OUT, d), { recursive: true });
	}
	for (const [f, text] of wanted) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${KEY}: wrote ${Object.keys(TESTS).length} tests`);
}
