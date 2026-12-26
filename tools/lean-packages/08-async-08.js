#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-08) for instance scripts with top-level
 * `await` from the Lean model (formal/lean/SvelteAsync/Pkg08Async08*.lean, `svelte-model pkg-08-async-08`):
 *
 * - suspend-*: the order of the statements, calls and nodes of scripts that are suspended (async.script.suspend);
 * - context-*, set-context-*: `getContext` and `setContext` before and after awaits, in components and in the
 *   functions that they call (async.script.context-restored, async.script.set-context);
 * - destroyed-*: components that are destroyed while their scripts are suspended (async.script.destroyed);
 * - exports-*: the exports of an instance between two steps (async.script.exports);
 * - in-step-*, orphan-*: `$derived(await ...)` in functions called at various times, and in modules
 *   (async.derived.in-step, async.derived.orphan, async.derived.server-module);
 * - server-*: the same scripts rendered on the server (async.ssr.script).
 *
 *   node tools/lean-packages/08-async-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-08-async-08';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- statements ---------------------------------------------------------------------------------

/** An expression: a number, `['v', x]` or `['add', e, e]`. A statement: see Pkg08Async08Exe.lean. @typedef {any} Expr @typedef {any[]} Stmt */

const v = (/** @type {number} */ x) => ['v', x];
const say = (/** @type {Expr} */ e) => ['say', e];
const let_ = (/** @type {number} */ x, /** @type {Expr} */ e) => ['let', x, e];
const get = (/** @type {number} */ x, /** @type {number} */ key) => ['get', x, key];
const set = (/** @type {number} */ key, /** @type {Expr} */ e) => ['set', key, e];
const wait = (/** @type {number} */ x, /** @type {number} */ p) => ['await', x, p];
const der = (/** @type {number} */ x, /** @type {number} */ p, /** @type {number | null} */ s = null) => ['der', x, p, s];
const call = (/** @type {Stmt[]} */ f) => ['call', f];
const awaitCall = (/** @type {number} */ x, /** @type {Stmt[]} */ f) => ['awaitCall', x, f];
const ret = (/** @type {number} */ x) => ['ret', x];
const text = (/** @type {number} */ x) => ['text', x];
const child = (/** @type {number} */ c, /** @type {number[]} */ needs = []) => ['child', c, needs];
const settle = (/** @type {number} */ p, /** @type {number} */ value, /** @type {number | null} */ arg = null) => ({ settle: [p, arg, value] });
const reject = (/** @type {number} */ p, /** @type {number} */ value, /** @type {number | null} */ arg = null) => ({ reject: [p, arg, value] });

/**
 * A program. `modules` puts the functions that the scripts call into a Svelte module. A handler or module of `inputs` is
 * code that runs outside a component. `bare`: the root is mounted without an error boundary. `texts: false`: the test does
 * not compare the document. `allContexts`: the contexts are read with `hasContext` and `getAllContexts`. `bind`: the instance is
 * that of `bind:this`, which is set when the content is shown. `functions`: the exports are functions that read the variables.
 * `via: 'effect'` in an input: the code of the handler is called by an effect instead.
 * @typedef {{ script: Stmt[], items: any[], exports?: number[] }} Component
 * @typedef {{ name: string, spec: string[], description: string, srv?: boolean, bare?: boolean, dev?: boolean, texts?: boolean, modules?: boolean, allContexts?: boolean, bind?: boolean, functions?: boolean, sources?: number[], comps: Component[], inputs: any[] }} Case
 */

/** @type {Case[]} */
const CASES = [
	{
		name: 'suspend-order',
		spec: ['async.script.suspend', 'async.script.sequential'],
		description: 'two scripts with awaits, async deriveds and awaited functions resume in turn: each statement runs after the awaits before it, with their values, and each node is created when the variables that it reads are set',
		comps: [
			{
				script: [say(1), let_(0, 5), wait(1, 0), say(['add', v(1), v(0)]), der(2, 1), say(v(2)), awaitCall(3, [say(2), let_(9, 7), ret(9)]), say(v(3))],
				items: [text(0), child(1), text(2), text(1), child(2, [3]), text(3)]
			},
			{ script: [say(10), wait(0, 2), say(v(0)), awaitCall(1, [wait(5, 3), say(v(5)), wait(6, 4), let_(7, ['add', v(5), v(6)]), ret(7)]), say(v(1))], items: [text(1), text(0)] },
			{ script: [say(20), der(0, 5), say(v(0))], items: [text(0)] }
		],
		inputs: [settle(3, 300), settle(0, 100), settle(2, 200), settle(1, 110), settle(5, 500), settle(4, 400)]
	},
	{
		name: 'suspend-reject',
		spec: ['async.script.suspend', 'async.error.boundary'],
		description: 'an awaited promise rejects: the statements after the await do not run, and the reason goes to the error boundary',
		comps: [{ script: [say(1), wait(0, 0), say(2), der(1, 1), say(3)], items: [text(0), text(1)] }],
		inputs: [settle(0, 10), reject(1, 66)]
	},
	{
		name: 'context-children',
		spec: ['async.script.context-restored', 'async.script.suspend'],
		description: 'contexts set before the first await are seen by the children, also by those created after a step; getContext works after every await, in every component, while their scripts resume in turn',
		comps: [
			{ script: [set(0, 1), set(1, 2), set(0, 3), wait(0, 0), get(1, 0), wait(2, 1), get(3, 1)], items: [child(1), child(2, [0]), child(3, [3])] },
			{ script: [get(0, 0), set(0, 11), get(1, 0), wait(2, 2), get(3, 0), get(4, 1), der(5, 3), get(6, 0), get(7, 2)], items: [child(4)] },
			{ script: [get(0, 0), set(1, 22), wait(1, 4), get(2, 0), get(3, 1)], items: [] },
			{ script: [get(0, 0), get(1, 1)], items: [text(1)] },
			{ script: [wait(0, 5), get(1, 0), get(2, 1)], items: [] }
		],
		inputs: [settle(2, 0), settle(0, 0), settle(5, 0), settle(4, 0), settle(3, 0), settle(1, 0)]
	},
	{
		name: 'context-functions',
		spec: ['async.script.context-restored', 'async.script.function-context-lost'],
		description: 'getContext in the functions that a script calls: it works until the first await of the function, before and after the awaits of the script; the script has its context again after an awaited function',
		comps: [
			{
				script: [
					set(0, 7), call([get(0, 0), wait(1, 0), get(2, 0), say(1)]), wait(3, 1), call([get(4, 0), say(2), wait(5, 2), get(6, 0), say(3)]),
					awaitCall(7, [get(8, 0), wait(9, 3), wait(11, 4), say(4)]), get(10, 0), say(v(10))
				],
				items: [text(10)]
			}
		],
		inputs: [settle(1, 0), settle(0, 0), settle(3, 0), settle(2, 0), settle(4, 0)]
	},
	{
		name: 'context-all',
		allContexts: true,
		spec: ['async.script.context-restored'],
		description: 'hasContext and getAllContexts after top-level awaits: they find the contexts of the component and of its parent, and not those that nobody has set',
		comps: [
			{ script: [set(0, 1), set(1, 2), wait(0, 0), get(1, 0), get(2, 2), der(3, 1), get(4, 1)], items: [child(1)] },
			{ script: [set(1, 12), wait(0, 2), get(1, 0), get(2, 1), get(3, 2), awaitCall(4, [get(5, 1), wait(6, 3)]), get(7, 0)], items: [] }
		],
		inputs: [settle(0, 0), settle(2, 0), settle(1, 0), settle(3, 0)]
	},
	{
		name: 'set-context-late',
		spec: ['async.script.set-context'],
		description: 'setContext after a top-level await: the error goes to the error boundary, and the rest of the script does not run',
		comps: [{ script: [set(0, 1), wait(0, 0), say(1), set(0, 2), say(2)], items: [text(0), child(1)] }, { script: [wait(0, 1), get(1, 0), say(3)], items: [] }],
		inputs: [settle(0, 5), settle(1, 6)]
	},
	{
		name: 'set-context-function',
		spec: ['async.script.set-context'],
		description: 'setContext in functions that a script calls: accepted in the first step before its await, also for the children; an error after an await of the script',
		comps: [
			{ script: [awaitCall(0, [set(0, 1), wait(1, 0)]), get(2, 0), call([say(1), set(0, 2), say(2)]), get(3, 0)], items: [child(1)] },
			{ script: [get(0, 0)], items: [] }
		],
		inputs: [settle(0, 0)]
	},
	{
		name: 'set-context-awaited',
		spec: ['async.script.set-context'],
		description: 'setContext in a function that the script calls and awaits after an await: the error is thrown by the await, and the rest of the script does not run',
		modules: true,
		comps: [{ script: [wait(0, 0), awaitCall(1, [say(1), set(0, 2), say(2)]), say(3)], items: [text(0)] }],
		inputs: [settle(0, 5)]
	},
	{
		name: 'destroyed-settle',
		texts: false,
		spec: ['async.script.destroyed'],
		description: 'components are destroyed while their scripts wait for a promise, for an async derived and for a function: whatever settles later, no further statement of the scripts runs and nothing is reported; a function that is running goes on',
		comps: [
			{ script: [say(1)], items: [child(1), child(2), child(3), child(4), child(5)] },
			{ script: [say(10), wait(0, 0), say(11)], items: [child(6)] },
			{ script: [say(20), der(0, 1), say(21)], items: [text(0)] },
			{ script: [say(30), awaitCall(0, [wait(1, 2), say(31), wait(2, 3), say(32), ret(2)]), say(33)], items: [text(0)] },
			{ script: [wait(0, 4), say(41), wait(1, 5), say(42)], items: [text(1)] },
			{ script: [wait(0, 6), say(51)], items: [text(0)] },
			{ script: [wait(0, 7), say(61)], items: [] }
		],
		inputs: [
			settle(4, 0), { destroy: 1 }, { destroy: 2 }, { destroy: 3 }, { destroy: 4 }, settle(0, 0), settle(1, 0), settle(2, 0), settle(3, 0), settle(5, 0), settle(7, 0),
			settle(6, 9)
		]
	},
	{
		name: 'destroyed-reject',
		texts: false,
		spec: ['async.script.destroyed'],
		description: 'the promises for which destroyed scripts wait reject: no error is reported, and the rest of the content is not affected',
		comps: [
			{ script: [say(1)], items: [child(1), child(2), child(3), child(4)] },
			{ script: [wait(0, 0), say(11)], items: [] },
			{ script: [der(0, 1), say(21)], items: [text(0)] },
			{ script: [awaitCall(0, [wait(1, 2), say(31)]), say(32)], items: [] },
			{ script: [wait(0, 3), say(41)], items: [text(0)] }
		],
		inputs: [{ destroy: 1 }, { destroy: 2 }, { destroy: 3 }, reject(0, 60), reject(1, 61), reject(2, 62), settle(3, 5)]
	},
	{
		name: 'exports-steps',
		bare: true,
		dev: true,
		spec: ['async.script.exports'],
		description: 'the exports of an instance: those before the first await are there at once, the others when their step has run, with the current values',
		sources: [1],
		comps: [
			{ script: [let_(0, 3), wait(1, 0), let_(2, ['add', v(1), v(0)]), der(3, 1, 0), awaitCall(4, [wait(5, 2), ret(5)])], items: [text(3)], exports: [0, 1, 2, 3, 4] }
		],
		inputs: [settle(0, 10), settle(1, 20, 1), settle(2, 30), { write: [0, 2] }, settle(1, 40, 2)]
	},
	{
		name: 'exports-bind',
		bind: true,
		functions: true,
		spec: ['async.script.exports'],
		description: 'the exported functions of an instance bound with bind:this read the variables that the steps of the script have set, with their current values, in production mode',
		sources: [1],
		comps: [
			{ script: [let_(0, 3), wait(1, 0), let_(2, ['add', v(1), v(0)]), der(3, 1, 0), awaitCall(4, [wait(5, 2), ret(5)])], items: [text(3)], exports: [0, 1, 2, 3, 4] }
		],
		inputs: [settle(0, 10), settle(1, 20, 1), settle(2, 30), { write: [0, 2] }, settle(1, 40, 2)]
	},
	{
		// sec-annex-f-exports-const-after-await: an expected failure
		name: 'defect-exports-const',
		bare: true,
		spec: ['async.script.exports'],
		description: 'an exported constant that is set after a top-level await is available on the instance, also in production mode',
		comps: [{ script: [let_(0, 3), wait(1, 0)], items: [text(1)], exports: [0, 1] }],
		inputs: [settle(0, 10)]
	},
	{
		// sec-annex-f-destroyed-script-derived: an expected failure
		name: 'defect-destroyed-derived',
		spec: ['async.pending.destroyed-work'],
		description: 'a component is destroyed while its script waits for an async derived: the boundary shows the rest of its content when that has settled',
		comps: [{ script: [], items: [child(1), child(2)] }, { script: [der(0, 0)], items: [] }, { script: [wait(0, 1)], items: [text(0)] }],
		inputs: [{ destroy: 1 }, settle(1, 5)]
	},
	{
		name: 'in-step-awaited',
		spec: ['async.derived.in-step'],
		description: 'an async derived created by an awaited function of a module: the script waits for its value, it follows the state, and is no longer evaluated when the component is destroyed',
		sources: [1],
		modules: true,
		comps: [
			{ script: [], items: [child(1), child(2)] },
			{ script: [awaitCall(0, [say(1), get(5, 0), der(1, 0, 0), say(v(1)), ret(1)]), say(v(0))], items: [text(0)] },
			{ script: [der(0, 1, 0), say(v(0))], items: [text(0)] }
		],
		inputs: [settle(0, 10, 1), settle(1, 10, 1), { write: [0, 2] }, settle(0, 20, 2), settle(1, 20, 2), { destroy: 1 }, { write: [0, 3] }, settle(1, 30, 3), { destroy: 2 }, { write: [0, 4] }]
	},
	{
		name: 'in-step-later',
		spec: ['async.derived.in-step'],
		description: 'async deriveds created in a later step, by a function called by the awaited function, and by a function that the step does not await',
		sources: [1, 1],
		modules: true,
		comps: [
			{
				script: [
					wait(9, 9), awaitCall(0, [awaitCall(1, [der(2, 0, 0), ret(2)]), say(1), ret(1)]), say(v(0)),
					call([der(3, 1, 1), say(['add', v(3), 1000])]), say(2)
				],
				items: [text(0)]
			}
		],
		inputs: [settle(9, 0), settle(0, 10, 1), settle(1, 5, 1), { write: [0, 2] }, settle(0, 20, 2), { write: [1, 2] }, settle(1, 6, 2)]
	},
	{
		name: 'orphan-handler',
		spec: ['async.derived.orphan'],
		description: 'an async derived cannot be created by a function called from an event handler, during and after the initialisation of a component whose script has steps',
		comps: [{ script: [wait(0, 0), say(1)], items: [text(0)] }],
		inputs: [{ handler: [0, [say(2), der(0, 1), say(3)]] }, settle(0, 5), { handler: [0, [say(4), wait(1, 2), say(5), der(0, 3), say(6)]] }, settle(2, 0)]
	},
	{
		name: 'orphan-effect',
		spec: ['async.derived.orphan'],
		description: 'an async derived cannot be created by a function called from an effect, while a script with steps is suspended and after it has ended',
		comps: [{ script: [wait(0, 0), say(1)], items: [text(0)] }],
		inputs: [{ handler: [0, [say(2), der(0, 1), say(3)]], via: 'effect' }, settle(0, 5), { handler: [0, [say(4), wait(1, 2), say(5), der(0, 3), say(6)]], via: 'effect' }, settle(2, 0)]
	},
	{
		name: 'orphan-before-steps',
		spec: ['async.derived.orphan'],
		description: 'functions called by a script before its first step, by a script without steps, and after an await of the function: only those called by a step can create an async derived',
		modules: true,
		comps: [
			{ script: [call([say(1), der(0, 0), say(2)]), wait(0, 1), call([der(0, 2), say(3)]), call([wait(1, 3), say(4), der(2, 4), say(5)])], items: [child(1), text(0)] },
			{ script: [say(10), call([der(0, 5), say(11)]), say(12)], items: [] }
		],
		inputs: [settle(1, 7), settle(2, 0), settle(3, 0)]
	},
	{
		name: 'orphan-module',
		spec: ['async.derived.orphan'],
		description: 'an async derived at the top level of a Svelte module cannot be created on the client, also when a component with a script in steps is being initialised',
		comps: [{ script: [wait(0, 0), say(1)], items: [text(0)] }],
		inputs: [{ module: [50, [say(2), der(0, 1), say(3)]] }, { module: [51, [say(4), wait(0, 2), say(5), der(1, 3), say(6)]] }, settle(2, 0), settle(0, 0)]
	},
	{
		name: 'server-module',
		srv: true,
		spec: ['async.derived.server-module'],
		description: 'async deriveds at the top level of a Svelte module on the server: the module waits for each of them, and they have the fulfillment values',
		comps: [{ script: [], items: [] }],
		inputs: [{ module: [50, [say(1), der(0, 0), say(v(0)), der(1, 1), say(['add', v(0), v(1)]), wait(2, 2), der(3, 3), say(v(3))]] }, settle(1, 5), settle(0, 40), settle(2, 0), settle(3, 6)]
	},
	{
		name: 'server-steps',
		srv: true,
		spec: ['async.ssr.script', 'async.script.context-restored', 'async.script.suspend'],
		description: 'server rendering: the steps of the scripts of three components run in order, with the context functions, and the content has their values',
		comps: [
			{ script: [set(0, 1), say(1), wait(0, 0), get(1, 0), say(v(0)), der(2, 1), say(v(2)), awaitCall(3, [get(5, 0), wait(4, 2), ret(4)]), get(6, 0)], items: [text(0), child(1), text(2), child(2, [2]), text(3)] },
			{ script: [get(0, 0), set(0, 11), wait(1, 3), get(2, 0), say(v(2))], items: [text(1)] },
			{ script: [get(0, 0), wait(1, 4), get(2, 0)], items: [text(1), text(2)] }
		],
		inputs: [settle(3, 300), settle(0, 100), settle(1, 110), settle(4, 400), settle(2, 200)]
	},
	{
		name: 'server-set-context',
		srv: true,
		spec: ['async.script.set-context', 'async.ssr.script'],
		description: 'server rendering: setContext is accepted in the first step before its await, and after it rejects the render',
		comps: [{ script: [awaitCall(0, [set(0, 1), wait(1, 0)]), get(2, 0), say(1), set(0, 2), say(2)], items: [child(1)] }, { script: [get(0, 0)], items: [] }],
		inputs: [settle(0, 5)]
	}
];

// ---- components ---------------------------------------------------------------------------------

/** The names of the variables of a component that are objects with a getter. @typedef {Set<number>} Boxes */

/** @param {Expr} e @param {Boxes} boxes @returns {string} */
function js(e, boxes) {
	if (typeof e === 'number') return String(e);
	if (e[0] === 'v') return `x${e[1]}${boxes.has(e[1]) ? '.v' : ''}`;
	return `${js(e[1], boxes)} + ${js(e[2], boxes)}`;
}

/**
 * The statements of a script, module or function.
 * @param {Stmt[]} l @param {string} tab @param {Boxes} boxes @param {string[]} fns the functions of the module, if functions go into it
 * @param {number[]} exports @returns {string[]}
 */
function stmts(l, tab, boxes, fns, exports = []) {
	/** @type {string[]} */
	const out = [];
	const fn = (/** @type {Stmt[]} */ f) => {
		if (!fns) {
			return ['(async () => {', ...stmts(f, tab + '\t', new Set(boxes), fns), `${tab}})()`];
		}
		const at = fns.push('') - 1;
		fns[at] = [`export async function f${at}(api) {`, ...stmts(f, '\t', new Set(), fns), '}'].join('\n');
		return [`${tab === '\t' && inModule(l) ? '' : 'fns.'}f${at}(api)`];
	};
	const dec = (/** @type {number} */ x) => `${exports.includes(x) ? 'export ' : ''}const x${x}`;
	for (const s of l) {
		switch (s[0]) {
			case 'say': out.push(`${tab}api.say(${js(s[1], boxes)});`); break;
			case 'let': out.push(`${tab}${dec(s[1])} = ${js(s[2], boxes)};`); boxes.delete(s[1]); break;
			case 'get': out.push(`${tab}${dec(s[1])} = api.ctx(${s[2]}, getContext(${s[2]}));`); boxes.delete(s[1]); break;
			case 'set': out.push(`${tab}setContext(${s[1]}, ${js(s[2], boxes)});`); break;
			case 'await': out.push(`${tab}${dec(s[1])} = await api.load(${s[2]});`); boxes.delete(s[1]); break;
			case 'der': out.push(`${tab}${exports.includes(s[1]) ? 'let' : 'const'} x${s[1]} = $derived(await api.load(${s[2]}${s[3] === null ? '' : `, api.s[${s[3]}]`}));`); boxes.delete(s[1]); break;
			case 'call': { const f = fn(s[1]); f[f.length - 1] += '.catch(api.rejected);'; out.push(tab + f[0], ...f.slice(1)); break; }
			case 'awaitCall': { const f = fn(s[2]); f[f.length - 1] += ';'; out.push(`${tab}${dec(s[1])} = await ${f[0]}`, ...f.slice(1)); boxes.add(s[1]); break; }
			case 'ret': out.push(`${tab}return { get v() { return ${js(v(s[1]), boxes)}; } };`); break;
			default: throw new Error(`invalid statement ${s}`);
		}
	}
	return out;
}
/** Functions that call functions are in the module themselves. @type {WeakSet<Stmt[]>} */
const nested = new WeakSet();
const inModule = (/** @type {Stmt[]} */ l) => nested.has(l);
/** @param {Stmt[]} l @param {boolean} inside */
function mark(l, inside) {
	if (inside) nested.add(l);
	for (const s of l) {
		if (s[0] === 'call') mark(s[1], true);
		if (s[0] === 'awaitCall') mark(s[2], true);
	}
}

const CTX = "import { getContext, setContext } from 'svelte';";
const ALL = "import { getAllContexts, hasContext, setContext } from 'svelte';";
const usesContext = (/** @type {string} */ s) => /[gs]etContext\(/.test(s);
/** The same code with the other functions that read contexts. */
const withAll = (/** @type {string} */ s) => s.replaceAll(CTX, ALL).replace(/\bgetContext\((\d+)\)/g, 'hasContext($1) ? getAllContexts().get($1) : undefined');

/** @param {Case} f @returns {Record<string, string>} */
function components(f) {
	/** @type {Record<string, string>} */
	const files = {};
	/** @type {string[] | null} */
	const fns = f.modules ? [] : null;
	f.comps.forEach((c, n) => {
		mark(c.script, false);
		/** @type {Boxes} */
		const boxes = new Set();
		const body = stmts(c.script, '\t', boxes, /** @type {any} */ (fns), f.functions ? [] : c.exports);
		const kids = c.items.filter((i) => i[0] === 'child').map((i) => i[1]);
		const derived = new Set(c.script.filter((s) => s[0] === 'der').map((s) => s[1]));
		const exported = (c.exports ?? []).filter((x) => f.functions || derived.has(x) || boxes.has(x));
		files[`C${n}.svelte`] = [
			'<script>',
			...(usesContext(body.join('\n')) ? [`\t${CTX}`] : []),
			...(f.modules && body.some((l) => l.includes('fns.')) ? ["\timport * as fns from './fns.svelte.js';"] : []),
			...kids.map((k) => `\timport C${k} from './C${k}.svelte';`),
			`\timport { api${kids.length ? ', alive' : ''} } from './api.svelte.js';`,
			'',
			...body,
			// a derived cannot be exported directly
			...exported.map((x) => f.functions ? `\texport function get${x}() { return ${js(v(x), boxes)}; }` : `\texport const get${x} = () => ${js(v(x), boxes)};`),
			'</script>',
			'',
			...c.items.map((it, i) => it[0] === 'text'
				? `<p id="t${n}-${i}">{${js(v(it[1]), boxes)}}</p>`
				: `{#if alive[${it[1]}]}<C${it[1]}${it[2].map((/** @type {number} */ x) => ` x${x}={${js(v(x), boxes)}}`).join('')} />{/if}`),
			''
		].join('\n').replace(/export const (x\d+) = await \(/, 'export const $1 = await (');
	});
	const modules = f.inputs.filter((i) => i.module).map((i) => i.module);
	for (const [m, code] of modules) {
		const body = stmts(code, '', new Set(), /** @type {any} */ (null));
		files[`module${m}.svelte.js`] = ["import { api } from './api.svelte.js';", '', ...body, ''].join('\n');
	}
	if (fns?.length) {
		const text = fns.join('\n\n');
		files['fns.svelte.js'] = `${usesContext(text) ? CTX + '\n\n' : ''}${text}\n`;
	}
	const handlers = f.inputs.filter((i) => i.handler).map((i) => i.handler);
	files['api.svelte.js'] = `const code = (e) => (typeof e === 'number' ? e : (/^(?:https:\\/\\/svelte\\.dev\\/e\\/)?(\\w+)/.exec(e.message)?.[1] ?? String(e)));
const promises = {};
/** The promise of a call: the same one for the same arguments. */
const deferred = (p, arg) => (promises[\`\${p}:\${arg}\`] ??= Promise.withResolvers());

const s = $state(${JSON.stringify(f.sources ?? [])});
export const alive = $state(${JSON.stringify(f.comps.map(() => true))});
export const api = {
	log: [],
	s,
	say(value) { api.log.push(['say', value]); },
	ctx(key, value) { api.log.push(['ctx', key, value ?? null]); return value ?? -1; },
	load(p, arg = null) { api.log.push(['load', p, arg]); return deferred(p, arg).promise; },
	error(e) { api.log.push(['error', code(e)]); },
	rejected(e) { api.log.push(['reject', code(e)]); }
};

/** The inputs of the model. */
export const inputs = {
	settle([p, arg, value]) { deferred(p, arg).resolve(value); },
	reject([p, arg, value]) { deferred(p, arg).reject(value); },
	write([i, value]) { api.s[i] = value; },
	destroy(c) { alive[c] = false; }
};
`;
	const main = [
		...(f.srv ? ["import { render } from 'svelte/server';", "import App from './C0.svelte';"] : ["import { mount } from 'svelte';", `import App from './${f.bare ? 'C0' : 'App'}.svelte';`]),
		"import { api, inputs } from './api.svelte.js';",
		'',
		'export { api };',
		'',
		...(modules.length ? ['const modules = {', ...modules.map(([m]) => `\t${m}: () => import('./module${m}.svelte.js')`).join(',\n').split('\n'), '};', ''] : []),
		...(handlers.length
			? ['/** The code of the event handlers. */', 'const handlers = [', ...handlers.map(([, code]) => ['\tasync () => {', ...stmts(code, '\t\t', new Set(), /** @type {any} */ (null)), '\t}'].join('\n')).join(',\n').split('\n'), '];', '']
			: []),
		...(f.srv
			? ['export let html = null;', '', 'export function mount() {', '\trender(App).then((r) => { html = r.body; }, api.error);', '}']
			: f.bind ? ['export { mount_app as mount };', 'export let instance;', 'const mount_app = (target) => { mount(App, { target, props: { bound: (c) => { instance = c; } } }); };']
			: ['export { mount_app as mount };', 'export let instance;', 'const mount_app = (target) => { instance = mount(App, { target }); };']),
		'',
		'export function input(i) {',
		...(modules.length ? ["\tif ('module' in i) return void modules[i.module]().catch(api.rejected);"] : []),
		...(handlers.length ? [f.inputs.some((i) => i.via === 'effect')
			? "\tif ('handler' in i) return void $effect.root(() => { $effect(() => { handlers.shift()().catch(api.rejected); }); });"
			: "\tif ('handler' in i) return void handlers.shift()().catch(api.rejected);"] : []),
		'\tconst [[name, args]] = Object.entries(i);',
		'\tinputs[name](args);',
		'}',
		''
	];
	files['main.svelte.js'] = main.join('\n');
	if (!f.srv && !f.bare) {
		files['App.svelte'] = `<script>
	import C0 from './C0.svelte';
	import { api } from './api.svelte.js';${f.bind ? '\n\n\tlet { bound } = $props();\n\tlet c = $state.raw();' : ''}
</script>

<svelte:boundary onerror={api.error}>
	<C0${f.bind ? ' bind:this={() => c, (x) => { c = x; bound(x); }}' : ''} />
	{#snippet pending()}pending{/snippet}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
`;
	}
	if (f.allContexts) for (const k of Object.keys(files)) files[k] = withAll(files[k]);
	return files;
}

/** @param {Case} f @param {any[]} res */
function test(f, res) {
	const derived = f.comps.map((c) => new Set(c.script.filter((s) => s[0] === 'der' || s[0] === 'awaitCall').map((s) => s[1])));
	const steps = res.map((r, k) => {
		if (!r.quiet) throw new Error(`${f.name}: the model is not at rest after input ${k}`);
		const i = k === 0 ? {} : f.inputs[k - 1];
		/** @type {any} */
		const step = { ...(i.module ? { module: i.module[0] } : i.handler ? { handler: i.handler[0] } : i), log: r.log };
		// while an evaluation is in flight, the document shows the values of the last committed batch
		if (r.current && f.texts !== false) step.texts = Object.fromEntries((f.srv && k !== res.length - 1 ? [] : r.dom).map((/** @type {number[]} */ [c, n, x]) => [`t${c}-${n}`, String(x)]));
		if (f.comps.some((c) => c.exports)) step.exports = r.current && (!f.bind || r.shown) ? r.exports.map((/** @type {number[]} */ [c, x, y]) => [f.functions || derived[c].has(x) ? `get${x}` : `x${x}`, y]) : [];
		return step;
	});
	const exports = f.comps.some((c) => c.exports);
	const body = `${f.texts === false ? '' : `		const texts = (html) => Object.fromEntries([...html.matchAll(/<p id="(t[^"]*)"[^>]*>(.*?)<\\/p>/g)].map((m) => [m[1], m[2].replace(/<!--.*?-->/g, '')]));
`}		for (const [n, { log, ${f.texts === false ? '' : 'texts: shown, '}${exports ? 'exports, ' : ''}...input }] of steps.entries()) {
			if (n === 0) module.mount(${f.srv ? '' : 'target'});
			else module.input(input);
			for (let k = 0; k < 4; k++) await new Promise((r) => setTimeout(r));
			assert.deepEqual(module.api.log.splice(0), log, 'log ' + n);${f.texts === false ? '' : `
			if (shown) assert.deepEqual(texts(${f.srv ? "module.html ?? ''" : 'target.innerHTML'}), shown, 'texts ' + n);`}${exports
	? `
			for (const [name, value] of exports) {
				const x = module.instance[name];
				assert.equal(typeof x === 'function' ? x() : x, value, 'export ' + name + ' ' + n);
			}`
	: ''}
		}`;
	return `// Generated by tools/lean-packages/08-async-08.js from the Lean model of instance scripts with top-level await
// (formal/lean/SvelteAsync/Pkg08Async08*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** After the mount and after each input: what the code has done${f.texts === false ? '' : ', and the texts of the document'}${exports ? ', and the exports that are available' : ''}. */
const steps = [
${steps.map((x) => `\t${JSON.stringify(x)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(f.spec)},
	description: ${JSON.stringify(`${f.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['${f.srv ? 'server' : 'client'}'],
	compileOptions: { ${f.dev ? 'dev: true, ' : ''}experimental: { async: true } },

	async ${f.srv ? 'testServer({ assert, module })' : 'test({ assert, target, module })'} {
${body}
	}
});
`;
}

// ---- generation ---------------------------------------------------------------------------------

const programs = CASES.map((f) => ({
	srv: f.srv ?? false,
	sources: f.sources ?? [],
	comps: f.comps.map((c) => ({ script: c.script, items: c.items, exports: c.exports ?? [] })),
	inputs: [{ mount: true }, ...f.inputs]
}));
const results = JSON.parse(execFileSync(BIN, ['pkg-08-async-08'], { input: JSON.stringify(programs), encoding: 'utf8', maxBuffer: 1 << 28 }));
if (results.error) throw new Error(results.error);

/** @type {Map<string, string>} */
const files = new Map();
CASES.forEach((f, k) => {
	for (const [file, text] of Object.entries(components(f))) files.set(`${f.name}/${file}`, text);
	files.set(`${f.name}/test.js`, test(f, results[k]));
});

const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
const extra = present.filter((f) => !files.has(f));
const count = CASES.length;
if (check) {
	const problems = extra.map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${count} tests`);
}
