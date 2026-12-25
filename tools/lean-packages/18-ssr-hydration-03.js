#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-18-ssr-hydration-03) for `hydratable` in
 * programs, from the Lean models of the package 18-ssr-hydration-03 (Annex D.7). The command
 * `hydratable` (SvelteSSR/Pkg18SsrHydration03Command.lean) runs a program and gives every call of a
 * function and every outcome of `hydratable`, in order, and the result of every render:
 *
 * - value-*, context-*, async-context, isolation-*, unresolved-*, clobbering-*, random-*: a module
 *   that starts renders of components whose scripts call `hydratable`, `await`, start other work and
 *   renders, and call functions made elsewhere. A virtual clock settles the promises in the order of
 *   the model's schedule, so the whole order of events is compared, and the time at which each render
 *   settles;
 * - client-*: components whose scripts call `hydratable` while they are mounted, hydrated, and mounted
 *   again after a failed hydration, with the entries that the script of the server output made
 *   available.
 *
 *   node tools/lean-packages/18-ssr-hydration-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 *
 * Not generated: a `mount` in an instance script while the component is hydrated, which the reference
 * does not support (18-ssr-hydration/hydrate-mount-in-script, an expected failure).
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-18-ssr-hydration-03');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} file name in OUT -> content */
const files = new Map();

/** @param {any} input */
function model(input) {
	const out = JSON.parse(execFileSync(BIN, ['hydratable'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));
	if (out.error) throw new Error(`${out.error}: ${JSON.stringify(input)}`);
	if (!out.finished || (out.client && !out.client.finished)) throw new Error('the program did not finish: ' + JSON.stringify(input));
	return out;
}

/** a random number generator with a fixed seed */
let seed = 20260703;
const rnd = (n) => {
	seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff;
	return Math.floor((seed / 0x80000000) * n);
};
const pick = (list) => list[rnd(list.length)];

/* ---------- statements ---------- */

let labels = 0;
const fn = (value, label = 'f' + ++labels) => ({ label, value });
const throws = (text, label = 'f' + ++labels) => ({ label, throws: text });
const call = (key, f) => ({ call: key, fn: f, caught: true });
const callThrough = (key, f) => ({ call: key, fn: f, caught: false });
const later = (d, value) => ({ promise: d, value });
const rejects = (d) => ({ promise: d, rejects: true });
const num = (n) => ({ num: String(n) });
const COUNT = { count: true };
const BAD = { bad: true };

/* ---------- server programs as components ---------- */

/** The components of one test: file name -> source. */
class Components {
	list = [];
	/** @param {any[]} stmts @returns {string} the name of the component with this code */
	add(stmts) {
		const name = 'C' + this.list.length;
		this.list.push('');
		const i = this.list.length - 1;
		let n = stmts.length;
		while (n > 0 && 'comp' in stmts[n - 1]) n--;
		const kids = stmts.slice(n).map((s) => this.add(s.comp));
		const used = new Set(kids);
		const code = this.code(stmts.slice(0, n), used, '\t');
		this.list[i] = `<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
${[...used].map((c) => `\timport ${c} from './${c}.svelte';\n`).join('')}	import { p } from './p.js';
${code}${kids.length ? '\t// the children are created after the script has run up to here, since they need this value\n\tconst ready = p.ready();\n' : ''}</script>

<p>${name}</p>
${kids.map((k) => `<${k} {ready} />\n`).join('')}`;
		return name;
	}
	/** @param {any[]} stmts @param {Set<string>} used @param {string} tab */
	code(stmts, used, tab) {
		let out = '';
		for (const [i, s] of stmts.entries()) {
			out += tab;
			const body = (b) => {
				const js = this.code(b, used, tab + '\t');
				return `${b.some((s) => 'await' in s || 'join' in s) ? 'async ' : ''}() => {\n${js}${tab}}`;
			};
			if ('call' in s) {
				const c = `p.call(hydratable, ${JSON.stringify(s.call)}, ${JSON.stringify(s.fn)}, ${s.caught});`;
				out += stmts[i + 1]?.value ? `const value_${i} = ${c}` : c;
			} else if ('await' in s) out += s.value ? `await value_${i - 1};` : `await p.sleep(${s.await});`;
			else if ('join' in s) out += `await p.joined(${s.join});`;
			else if ('render' in s) {
				const c = this.add(s.render);
				used.add(c);
				out += `p.start(render(${c}));`;
			} else if ('sync' in s) {
				const c = this.add(s.sync);
				used.add(c);
				out += `p.sync(() => render(${c}).body);`;
			} else if ('define' in s) out += `p.fns.${s.define} = ${body(s.do)};`;
			else if ('invoke' in s) out += `p.fns.${s.invoke}();`;
			else if ('fork' in s) out += `void (async ${body(s.fork).replace(/^async /, '')})().catch(() => {});`;
			else if ('react' in s) out += `void p.sleep(${s.react}).then(${body(s.do)}).catch(() => {});`;
			else if ('throw' in s) out += `p.fail(${JSON.stringify(s.throw)});`;
			else throw new Error('unknown statement ' + JSON.stringify(s));
			out += '\n';
		}
		return out;
	}
}

/**
 * The functions of _lib/run.js as an import. A component that calls an import has an output of its own
 * in the reference; in production mode the reference does not wait for the script of a component that has
 * none when a sibling component awaits too, which is a defect of another chapter (async.ssr.error-rejects).
 */
const P = 'export const p = globalThis.__pkg18_03;\n';

/** @param {any} v */
const lit = (v) => JSON.stringify(v);
/** @param {any[]} list */
const rows = (list) => (list.length ? `[\n${list.map((r) => '\t\t\t' + lit(r)).join(',\n')}\n\t\t]` : '[]');

/**
 * @param {string} name
 * @param {string[]} spec
 * @param {string} description
 * @param {boolean} dev
 * @param {any[]} server
 */
function serverTest(name, spec, description, dev, server) {
	const out = model({ dev, server });
	const comps = new Components();
	const used = new Set();
	const code = comps.code(server, used, '\t');
	files.set(`${name}/main.svelte.js`, `import { hydratable } from 'svelte';
import { render } from 'svelte/server';
${[...used].map((c) => `import ${c} from './${c}.svelte';\n`).join('')}import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
${code}}
`);
	files.set(`${name}/Warm.svelte`, '<p>warm</p>\n');
	files.set(`${name}/p.js`, P);
	for (const [i, src] of comps.list.entries()) files.set(`${name}/C${i}.svelte`, src);
	const warnings = out.renders.flatMap((r) => r.warnings);
	/** the times at which warnings are emitted, with their number */
	const times = [...new Set(out.renders.filter((r) => r.warnings.length).map((r) => r.contentAt))].sort((a, b) => a - b)
		.map((t) => [t, out.renders.filter((r) => r.contentAt === t).flatMap((r) => r.warnings).length]);
	const renders = out.renders.map((r) => (r.error ? { error: r.error } : { at: r.at }));
	files.set(`${name}/test.js`, `import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ${lit(spec)},
	description: ${lit(description)},
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: ${dev}, experimental: { async: true } },
	runtimeWarnings: { server: ${lit(warnings)} },
	testServer: (ctx) => runServer(ctx, {
		log: ${rows(out.log)},
		renders: ${rows(renders)},
		warnings: ${lit(times)}
	})
});
`);
	return out;
}

const V = 'api.hydratable.server.value';
const C = 'api.hydratable.server.context';
const A = 'api.hydratable.server.async-context';
const I = 'api.hydratable.server.isolation';
const U = 'api.hydratable.server.unresolved';
const B = 'api.hydratable.server.clobbering';
const E = 'api.hydratable.server.clobbering-equal';

for (const dev of [false, true]) {
	const mode = dev ? 'dev' : 'prod';
	serverTest(`value-${mode}`, [V], 'A call with a key that has no entry calls fn once and returns its result; calls whose fn throws, or returns a value that is not serializable, add no entry, so the next call with the key calls its fn; the values are the number of functions called before', dev, [
		{ render: [
			call('k', throws('no')), call('k', fn(BAD)), call('k', fn({ arr: [BAD] })), call('k', throws('again')),
			{ await: 5 }, call('k', throws('later')), call('k', fn(COUNT)), call('other', fn({ obj: [['n', COUNT], ['p', later(3, 'x')]] })), { await: 10 }, call('third', fn(COUNT)),
			{ comp: [call('child', throws('c')), { await: 1 }, call('child', fn(COUNT))] }
		] }
	]);
	serverTest(`context-${mode}`, [C, A], 'hydratable throws server_context_required without calling fn outside of any render, in a synchronous render and its children, after an await and in a reaction outside of renders, and in a function that a render created when code outside the render calls it, also while the render is suspended; the same function called by the render works', dev, [
		call('a', fn('x')),
		{ sync: [call('b', fn('x')), { comp: [callThrough('c', fn('x'))] }] },
		{ render: [{ define: 'g', do: [call('g', fn('from g'))] }, call('d', fn('x')), { await: 20 }, { invoke: 'g' }, { define: 'h', do: [call('h', fn('from h'))] }] },
		{ fork: [call('e', fn('x')), { await: 3 }, call('f', fn('x'))] },
		{ react: 4, do: [call('i', fn('x'))] },
		{ await: 10 },
		{ invoke: 'g' },
		{ sync: [{ invoke: 'g' }] },
		{ join: 0 },
		{ invoke: 'h' },
		call('l', fn('x')),
		{ render: [{ invoke: 'h' }] }
	]);
}

serverTest('context-uncaught', [C], 'server_context_required is thrown to the caller: a synchronous render that does not catch it fails, and the code after the call does not run', false, [
	{ define: 'g', do: [callThrough('g', fn('x')), call('after', fn('x'))] },
	{ sync: [callThrough('a', fn('x')), call('b', fn('x'))] },
	{ sync: [{ invoke: 'g' }, call('c', fn('x'))] },
	{ render: [{ invoke: 'g' }] }
]);

serverTest('async-context', [A], 'Calls after an await in an instance script, in child components created after asynchronous work and after their own awaits, in work that nothing awaits, in promise reactions and in a synchronous render started by the render use the table of the render: a second call with a key returns the first value', true, [
	{ render: [
		call('a', fn('first a')), { await: 5 }, call('a', fn('first a')), call('b', fn('first b')),
		{ fork: [call('c', fn('first c')), { await: 7 }, call('b', fn('first b'))] },
		{ react: 8, do: [call('c', fn('first c'))] },
		{ sync: [call('b', fn('first b'))] },
		{ await: 20 }, call('d', fn('first d')),
		{ comp: [call('a', fn('first a')), { await: 11 }, call('e', fn('first e')), { comp: [{ await: 2 }, call('d', fn('first d')), call('e', fn('first e'))] }] },
		{ comp: [{ await: 4 }, call('b', fn('first b'))] }
	] }
]);

serverTest('isolation-concurrent', [I, V], 'Concurrent renders with the same keys: each call gets the value of its own render, each render calls its functions, and different values in different renders do not clobber', true, [
	{ render: [call('k', fn('A')), { await: 10 }, call('k', fn('A')), { await: 10 }, call('l', fn('A')), { comp: [call('l', fn('A'))] }] },
	{ render: [{ await: 5 }, call('k', fn('B')), { await: 10 }, call('k', fn('B')), call('l', fn('B'))] },
	{ await: 7 },
	{ render: [call('l', fn('C')), { await: 1 }, call('k', fn('C')), { await: 30 }, call('k', fn('C'))] }
]);

serverTest('isolation-nested', [I, A], 'A render started by the instance script of another one has its own table, also for a function that the outer render created; a clobbered inner render does not fail the outer one, and an unresolved promise warns once', true, [
	{ render: [
		call('k', fn('outer')), { define: 'g', do: [call('g', fn(COUNT))] },
		{ render: [call('k', fn('inner')), { invoke: 'g' }, { await: 3 }, call('k', fn('other')), call('late', fn(later(50, 'v')))] },
		{ await: 1 }, call('k', fn('outer')), { invoke: 'g' }, { await: 9 }, call('late', fn('mine'))
	] }
]);

for (const dev of [false, true]) {
	serverTest(`unresolved-${dev ? 'dev' : 'prod'}`, [U], 'unresolved_hydratable is emitted once for each promise in a hydratable value that has not settled when the content has been produced; the render settles when the last promise has', dev, [
		// awaited by the content (when nothing in the template needs the last await of the script, the reference
		// warns although the promise has settled); not awaited; settled before the end of the content
		{ render: [call('a', fn(later(5, 'x'))), { await: 5, value: true }, { comp: [] }] },
		{ render: [call('a', fn(later(1007, 'x'))), { await: 5 }] },
		{ render: [call('a', fn({ arr: [later(3, 'x'), later(30, 'y'), { obj: [['p', later(40, 'z')]] }] })), { await: 9 }, { comp: [{ await: 2 }] }] },
		// the promises around it: fulfilled before the end, so that the inner one is part of the value; not fulfilled
		{ render: [call('a', fn(later(4, { obj: [['in', later(60, 'x')]] }))), { await: 10 }] },
		{ render: [call('a', fn(later(70, { obj: [['in', later(80, 'x')]] }))), { await: 10 }] },
		// two entries, and containers
		{ render: [call('a', fn({ map: [['m', later(25, 'x')]] })), call('b', fn({ set: [later(26, 'x'), later(1, 'y')] })), { await: 10 }] },
		// a promise of work that nothing awaits
		{ render: [{ fork: [{ await: 2 }, call('a', fn(later(90, 'x')))] }, { await: 10 }] },
		// it warns before the render fails
		{ render: [call('a', fn(rejects(35))), { await: 10 }] },
		// no content
		{ render: [call('a', fn(later(36, 'x'))), { throw: 'no content' }] }
	]);
}

const p = (d, v) => later(d, v);
const pairs = {
	differ: [
		['a', 'b'], [num(1), '1'], [num(0), num('-0')], [{ undefined: true }, null], [num('NaN'), num(0)], [{ big: '1' }, num(1)],
		[{ arr: ['a'] }, { arr: ['a', 'b'] }], [{ obj: [['a', 'x']] }, { obj: [['b', 'x']] }], [{ obj: [['a', 'x']] }, { map: [['a', 'x']] }],
		[{ set: ['a'] }, { arr: ['a'] }], [p(5, 'x'), p(5, 'y')], [p(5, 'x'), 'x'], [{ obj: [['p', p(5, 'x')]] }, { obj: [['p', p(9, 'z')]] }],
		[p(5, { obj: [['q', p(20, 'x')]] }), p(5, { obj: [['q', p(20, 'y')]] })], [{ arr: [p(5, 'x'), p(6, 'y')] }, { arr: [p(5, 'y'), p(6, 'x')] }],
		['1', { bool: true }]
	],
	equal: [
		['a', 'a'], [num('-0'), num('-0')], [num('NaN'), num('NaN')], [{ undefined: true }, { undefined: true }],
		[{ obj: [['a', { arr: [null, { bool: false }] }]] }, { obj: [['a', { arr: [null, { bool: false }] }]] }], [p(5, 'x'), p(50, 'x')],
		[{ arr: [p(5, 'x'), p(60, 'y')] }, { arr: [p(61, 'x'), p(6, 'y')] }], [p(5, { obj: [['q', p(20, 'x')]] }), p(70, { obj: [['q', p(7, 'x')]] })],
		[{ map: [['a', p(5, 'x')]] }, { map: [['a', p(8, 'x')]] }]
	]
};
const clobber = (list) => list.map(([a, b]) => ({ render: [call('k', fn(a)), call('k', fn(b)), { await: 100 }] }));
serverTest('clobbering-differ', [B], 'In development mode, a render in which a second call with the same key gave a value that serializes differently fails with hydratable_clobbering, although the call returned the first value: different primitives, types, elements, keys and classes, and promises with different fulfillment values, at any depth', true, clobber(pairs.differ));
serverTest('clobbering-equal', [B, E], 'In development mode, later calls whose values serialize identically do not make the render fail, whenever their promises settle; the render waits for the promises of both', true, clobber(pairs.equal));
serverTest('clobbering-when', [B], 'hydratable_clobbering for calls in children, after awaits, in functions and in unawaited work before the content is produced, compared with the first value that was added, not for calls that throw', true, [
	{ render: [call('k', fn('a')), { comp: [{ await: 5 }, call('k', fn('b'))] }] },
	{ render: [call('k', throws('t')), call('k', fn(BAD)), call('k', fn('a')), call('k', throws('t')), call('k', fn(BAD)), call('k', fn('a'))] },
	{ render: [call('k', throws('t')), call('k', fn('a')), call('k', fn('a')), call('k', fn('b'))] },
	{ render: [call('k', fn('a')), { fork: [{ await: 2 }, call('k', fn('b'))] }, { await: 10 }] },
	{ render: [call('k', fn('a')), { define: 'g', do: [callThrough('k', fn('b'))] }, { await: 1 }, { invoke: 'g' }, { await: 1 }, call('x', fn('still runs'))] },
	{ render: [call('k', fn('a')), call('l', fn('b')), call('l', fn('b')), call('k', fn('a'))] },
	{ render: [call('k', fn('a')), call('k', fn('b')), { await: 3 }, { throw: 'the content fails first' }] }
]);
serverTest('clobbering-prod', [B], 'In production mode, different values for the same key do not make the render fail; calls return the first value (whether fn is called again is implementation-defined and not checked)', false,
	[['a', 'b'], [p(5, 'x'), p(5, 'y')]].map(([a, b]) => ({ render: [call('k', fn(a)), call('k', fn(b, '')), { await: 100 }] })));

/* ---------- random programs ---------- */

const time = () => 1 + rnd(1_000_000);
/** a time that is short compared with the others, for work that nothing awaits */
const short = () => 1 + rnd(10_000);
function randomValue(depth) {
	switch (rnd(depth ? 9 : 4)) {
		case 0: return 'v' + rnd(2);
		case 1: return num(rnd(2));
		case 2: return COUNT;
		case 3: return 'v0';
		case 4: return { arr: [randomValue(depth - 1), randomValue(depth - 1)] };
		case 5: return { obj: [['a', randomValue(depth - 1)]] };
		// a promise fulfilled with a promise does not exist in JavaScript
		case 6: case 7: return later(time(), { arr: [randomValue(depth - 1)] });
		// not inside a value: the reference warns for the promises before it, although the value has no entry
		default: return depth === 2 && !rnd(3) ? BAD : 'v1';
	}
}
/**
 * `through`: whether an exception may leave the body. Whether the siblings of a component that throws still
 * run is not specified, so only a root, or work that nothing awaits, lets exceptions out.
 * @param {boolean} dev @param {string[]} fns the functions that exist
 */
function randomBody(dev, fns, depth, { inFunction = false, sync = false, through = false } = {}) {
	const out = [];
	const n = 2 + rnd(4);
	const keys = ['k', 'l', 'm'];
	const theCall = () => {
		const f = rnd(6) ? fn(randomValue(2)) : throws('t' + rnd(3));
		// in production mode a function of a later call may or may not be called: then the log leaves functions out
		return (rnd(8) || !through ? call : callThrough)(pick(keys), dev ? f : { ...f, label: '', ...(f.value ? { value: JSON.parse(JSON.stringify(f.value).replaceAll('{"count":true}', '"v0"')) } : {}) });
	};
	for (let i = 0; i < n; i++) {
		switch (rnd(inFunction || sync ? 3 : 11)) {
			case 0: case 1: case 2: case 3: out.push(theCall()); break;
			case 4: case 5: case 6: out.push({ await: inFunction ? short() : time() }); break;
			case 7: out.push({ fork: depth ? [...randomBody(dev, fns, depth - 1, { inFunction: true, through: true }), { await: short() }, theCall()] : [theCall()] }); break;
			case 8: out.push({ react: short(), do: [theCall()] }); break;
			case 9: if (!depth) break;
				// the order of the start of a render and of other work that can run at the same time is not specified
				if (rnd(2)) out.push({ sync: randomBody(dev, fns, 0, { sync: true, through: true }) });
				else out.push({ render: randomBody(dev, fns, 0, { through: true }) }, { await: time() });
				break;
			case 10: { const g = pick(fns); out.push({ define: g, do: randomBody(dev, fns, 0, { inFunction: true }) }, { invoke: g }); break; }
		}
	}
	if (!inFunction && depth) while (rnd(2)) out.push({ comp: randomBody(dev, fns, depth - 1, { sync }) });
	return out;
}
/** @param {boolean} dev */
function randomProgram(dev) {
	const fns = ['g', 'h'];
	const server = [{ define: 'g', do: [call('k', fn('v0', dev ? undefined : ''))] }, { define: 'h', do: [call('m', fn(num(1), dev ? undefined : ''))] }];
	for (let r = 0; r < 3; r++) {
		server.push({ render: randomBody(dev, fns, 2, { through: true }) });
		if (rnd(2)) server.push({ await: time() }, { invoke: pick(fns) });
	}
	return server;
}
for (let i = 0; i < 16; i++) {
	const dev = i % 4 !== 3;
	let server;
	// what a call does that work which nothing awaits makes after the content of its render was produced is
	// implementation-defined when the render has settled, and not clear before
	do server = randomProgram(dev);
	while (model({ dev, server }).renders.some((r) => r.late));
	serverTest(`random-${String(i + 1).padStart(2, '0')}`, dev ? [V, C, A, I, U, B] : [C, A, I, U, B], `A random program of concurrent renders in ${dev ? 'development' : 'production'} mode: the order of the calls of functions, the outcome of every call of hydratable, the warnings, and how and when every render settles`, dev, server);
}

/* ---------- the client ---------- */

const N = 'api.hydratable.client.not-hydrating';

/**
 * @param {string} name @param {string[]} spec @param {string} description @param {boolean} dev
 * @param {any[]} server the script of the root component on the server
 * @param {any[]} late the script of its last child on the server
 * @param {any[]} client
 */
function clientTest(name, spec, description, dev, server, late, client) {
	const out = model({ dev, server: [{ render: [...server, { comp: [] }, { comp: late }] }], client });
	const comps = new Components();
	const used = new Set();
	const code = comps.code(server, used, '\t\t');
	const usedLate = new Set();
	const lateCode = comps.code(late, usedLate, '\t\t');
	const imports = (set) => [...set].map((c) => `\timport ${c} from './${c}.svelte';\n`).join('');
	// the function given to $effect.root is called on the client and never on the server (effect.server)
	const side = `	let on_client = false;
	$effect.root(() => {
		on_client = true;
	})();
`;
	files.set(`${name}/p.js`, P);
	files.set(`${name}/main.svelte`, `<script>
	import { hydratable, hydrate, mount, unmount, flushSync } from 'svelte';
	import { render } from 'svelte/server';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	import Late from './Late.svelte';
	import { p } from './p.js';
${imports(used)}	let { run, child } = $props();
	export const api = {
		hydratable, hydrate, mount, unmount, flushSync, Self,
		// an effect of the component whose script is running
		effect(f) {
			$effect(f);
		}
	};
${side}	if (on_client) {
		run?.();
	} else {
${code}	}
</script>

<p>x</p>
<Child run={child} />
<Late />
`);
	files.set(`${name}/Child.svelte`, `<script>
	let { run } = $props();
	run?.();
</script>

<b>c</b>
`);
	files.set(`${name}/Late.svelte`, late.length ? `<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
${imports(usedLate)}${side}	if (!on_client) {
${lateCode}	}
</script>

<i>l</i>
` : '<i>l</i>\n');
	for (const [i, src] of comps.list.entries()) files.set(`${name}/C${i}.svelte`, src);
	files.set(`${name}/test.js`, `import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ${lit(spec)},
	description: ${lit(description + ' (hydrate only: needs the server output, whose script the test runs itself)')},
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: ${dev}, experimental: { async: true } },
	runtimeWarnings: { hydrate: ${lit(out.client.warnings)} },
	test: (ctx) => runClient(ctx, ${rows(client)}, ${rows(out.client.log)})
});
`);
}

const SERVER = [call('k', fn('server k')), call('p', fn({ obj: [['q', later(1, 'server p')]] })), call('n', fn(num(1)))];
const mountOf = (...b) => ({ mount: b });
const hydrateOf = (b, o = {}) => ({ hydrate: b, found: true, recover: true, mismatch: false, ...o });
const child = (...b) => ({ child: b });
/** an effect of the component: for the model, a function that is called where the effects are flushed */
const effect = (g, ...b) => ({ define: g, do: b, effect: true });

for (const dev of [false, true]) {
	const mode = dev ? 'dev' : 'prod';
	clientTest(`client-mount-${mode}`, [N], 'Instances of mount and their children call fn for keys that the server transferred, once for each call; so does code outside of components', dev, SERVER, [], [
		call('k', fn('outside')),
		mountOf(call('k', fn(COUNT)), call('k', fn(COUNT)), call('p', throws('t')), call('unknown', fn('u')), child(call('p', fn('child')), call('n', fn(COUNT)))),
		{ attempt: [mountOf(callThrough('k', throws('stops')))] },
		call('n', fn(COUNT))
	]);
	clientTest(`client-after-hydrate-${mode}`, [N, 'api.hydratable.client.transferred'], 'During hydration the transferred values are returned; after hydrate returned, functions that the hydrated instance and its child created call fn, and so do later instances of mount', dev, SERVER, [], [
		{ define: 'h', do: [call('k', fn('h'))] },
		hydrateOf([call('k', fn('no')), { define: 'g', do: [call('k', fn(COUNT)), call('p', fn('g'))] }, { invoke: 'h' }, child(call('p', fn('no')), { define: 'i', do: [call('n', fn(COUNT))] })]),
		{ invoke: 'g' }, { invoke: 'i' }, { invoke: 'h' },
		mountOf(call('k', fn('mounted')), { invoke: 'g' }, child()),
		hydrateOf([{ invoke: 'g' }, child({ invoke: 'i' })]),
		{ invoke: 'g' }
	]);
	clientTest(`client-effects-${mode}`, [N], 'The effects of a hydrated instance and of its child run after hydrate returned, when hydration has finished, so their calls call fn for keys that the server transferred', dev, SERVER, [], [
		hydrateOf([call('k', fn('no')), effect('e', call('k', fn(COUNT)), call('p', throws('t')), call('unknown', fn('u'))), child(call('n', fn('no')), effect('f', call('n', fn(COUNT)), call('k', fn('child'))))]),
		// flushSync runs both, that of the child first
		{ invoke: 'f', effects: 'flush' }, { invoke: 'e', effects: 'done' },
		call('k', fn('after the effects'))
	]);
	clientTest(`client-recovery-${mode}`, [N], 'When hydration fails (a mismatch at the end of the root, an exception of a script), the instance that is mounted instead calls fn, although the same script received transferred values before; after a hydration that failed with or without recovery, calls call fn; so does an instance that hydrate mounts because there is no server output', dev, SERVER, [], [
		hydrateOf([call('k', fn(COUNT)), child(call('p', fn('recovered')))], { mismatch: true }),
		call('k', fn('after recovery')),
		{ attempt: [hydrateOf([call('k', fn('not reached')), child()], { mismatch: true, recover: false })] },
		call('k', fn('after hydration_failed')),
		{ attempt: [hydrateOf([call('k', fn(COUNT)), { throw: 'user' }, child()])] },
		call('k', fn('after the recovery threw')),
		hydrateOf([call('k', fn('no server output')), child(call('n', fn(COUNT)))], { found: false }),
		{ attempt: [hydrateOf([call('k', fn('never')), child()], { found: false, recover: false })] },
		call('n', fn('end'))
	]);
	clientTest(`client-nested-${mode}`, [N], 'hydrate called by the script of an instance of mount: its instance is hydrating, and the calls after it call fn again', dev, SERVER, [], [
		mountOf(call('k', fn('before')), hydrateOf([call('k', fn('no')), child(call('p', fn('no')))]), call('k', fn('after')), child(call('n', fn(COUNT)))),
		...(dev ? [{ attempt: [hydrateOf([callThrough('unknown', fn('no')), child()])] }] : [hydrateOf([callThrough('unknown', fn('missing')), child()])]),
		call('k', fn('after a missing key'))
	]);
}

clientTest('client-transfer', [A, I, 'api.hydratable.client.transferred'], 'The server output transfers the entries of its own render: those made after an await in a child component, but not those of a render that the component started, for whose keys hydration has no value', true,
	[call('k', fn('main')), { render: [call('k', fn('other')), call('only other', fn('other'))] }],
	[{ await: 5 }, call('late', fn('late child')), call('k', fn('main'))],
	[hydrateOf([call('k', fn('no')), call('late', fn('no')), call('only other', fn('no')), child(call('late', fn('no')))]), call('late', fn('client'))]);

/* ---------- the library of the tests ---------- */

files.set('_lib/run.js', `// Generated by tools/lean-packages/18-ssr-hydration-03.js. Do not edit.

const immediate = () => new Promise((r) => setImmediate(r));

/** the virtual clock, when a server program runs */
let clock = null;
/** @type {any[]} */
let log = [];
/** the number of functions given to hydratable that were called */
let called = 0;

/** A promise that settles d units of time later. */
const sleep = (d) => new Promise((resolve) => (clock ? clock.queue.push({ at: clock.now + d, resolve }) : setTimeout(resolve, d)));

/** The value that the model describes. */
function make(v) {
	if (v === null || typeof v === 'string') return v;
	if ('num' in v) return Number(v.num);
	if ('big' in v) return BigInt(v.big);
	if ('bool' in v) return v.bool;
	if ('undefined' in v) return undefined;
	if ('bad' in v) return () => {};
	if ('count' in v) return called - 1;
	if ('arr' in v) return v.arr.map(make);
	if ('set' in v) return new Set(v.set.map(make));
	if ('obj' in v) return Object.fromEntries(v.obj.map(([k, x]) => [k, make(x)]));
	if ('map' in v) return new Map(v.map.map(([k, x]) => [make(k), make(x)]));
	if (v.rejects) return sleep(v.promise).then(() => { throw new Error('rejected'); });
	const value = make(v.value);
	return sleep(v.promise).then(() => value);
}

/** The description of a value; a promise is awaited when deep. */
async function show(v, deep) {
	if (v === null || typeof v === 'string') return v;
	if (typeof v === 'number') return { num: Object.is(v, -0) ? '-0' : String(v) };
	if (typeof v === 'bigint') return { big: String(v) };
	if (typeof v === 'boolean') return { bool: v };
	if (v === undefined) return { undefined: true };
	const all = (list) => Promise.all(list.map((x) => show(x, deep)));
	if (Array.isArray(v)) return { arr: await all(v) };
	if (v instanceof Set) return { set: await all([...v]) };
	if (v instanceof Map) return { map: await Promise.all([...v].map(all)) };
	if (typeof v.then === 'function') return { promise: deep ? await show(await v, deep) : true };
	return { obj: await Promise.all(Object.entries(v).map(async ([k, x]) => [k, await show(x, deep)])) };
}

/** The description of an exception. */
function error(e) {
	const code = /svelte\\.dev\\/e\\/(\\w+)/.exec(e?.message)?.[1];
	return code ? { code } : e?.user ? { user: e.user } : { other: true };
}

const fail = (text) => {
	throw Object.assign(new Error(text), { user: text });
};

/** hydratable(key, fn), with a log of the calls of fn and of the outcome */
function call(hydratable, key, fn, caught) {
	let value;
	try {
		value = hydratable(key, () => {
			called++;
			if (fn.label) log.push(['fn', fn.label]);
			return 'throws' in fn ? fail(fn.throws) : make(fn.value);
		});
	} catch (e) {
		log.push(['threw', key, error(e)]);
		if (caught) return;
		throw e;
	}
	log.push(['value', key, value]);
	return value;
}

/** @type {Record<string, () => any>} */
let fns = {};
/** @type {any[]} */
let results = [];
/** @type {Promise<void>[]} */
let promises = [];

globalThis.__pkg18_03 = {
	call,
	sleep,
	fail,
	ready: () => true,
	get fns() {
		return fns;
	},
	/** performs the asynchronous render of a render result */
	start(result) {
		const i = results.push(null) - 1;
		promises.push(result.then(() => void (results[i] = { at: clock?.now }), (e) => void (results[i] = { error: error(e) })));
	},
	joined: (i) => promises[i],
	sync(read) {
		try {
			read();
		} catch {
			// the calls are in the log
		}
	}
};

function reset(virtual) {
	clock = virtual ? { now: 0, queue: [] } : null;
	log = [];
	called = 0;
	fns = {};
	results = [];
	promises = [];
}

/** @param {any} ctx @param {{ log: any[], renders: any[], warnings: [number, number][] }} expected */
export async function runServer({ module, assert, warnings }, expected) {
	await module.warm();
	/** when unresolved_hydratable was emitted, and how often */
	const times = [];
	let count = warnings.length;
	reset(true);
	try {
		const done = module.program();
		done.catch(() => {});
		for (;;) {
			// everything that can happen at this time happens
			for (let i = 0; i < 3; i++) await immediate();
			if (warnings.length > count) {
				if (times.at(-1)?.[0] === clock.now) times.at(-1)[1] += warnings.length - count;
				else times.push([clock.now, warnings.length - count]);
			}
			count = warnings.length;
			const { queue } = clock;
			if (!queue.length) break;
			const first = queue.reduce((a, b) => (b.at < a.at ? b : a));
			queue.splice(queue.indexOf(first), 1);
			clock.now = first.at;
			first.resolve();
		}
		await done.catch(() => {});
		const actual = await Promise.all(log.map(async (l) => (l[0] === 'value' ? ['value', l[1], await show(l[2], false)] : l)));
		assert.deepEqual(actual, expected.log, 'the calls and their outcomes');
		assert.deepEqual(results, expected.renders, 'the renders');
		assert.deepEqual(times, expected.warnings, 'the times and numbers of the warnings');
	} finally {
		reset(false);
	}
}

/** @param {any} ctx @param {any[]} program @param {any[]} expected */
export async function runClient({ target, instance, assert, document }, program, expected) {
	const { hydratable, hydrate, mount, unmount, flushSync, Self, effect } = instance.api;
	// let the instance that the harness hydrated finish
	await new Promise((r) => setTimeout(r, 0));
	const server = target.innerHTML;
	reset(false);
	const targets = [];
	const instances = [];
	const element = (html) => {
		const e = document.createElement('div');
		e.innerHTML = html;
		document.body.appendChild(e);
		targets.push(e);
		return e;
	};
	/** the options of an instance whose script and child do what the statements say */
	const options = (stmts, target) => {
		const last = stmts.at(-1);
		const child = last && 'child' in last ? last.child : [];
		return { target, props: { run: () => run(last && 'child' in last ? stmts.slice(0, -1) : stmts), child: () => run(child) } };
	};
	const run = (stmts) => {
		for (const s of stmts) {
			if ('call' in s) call(hydratable, s.call, s.fn, s.caught);
			else if ('mount' in s) instances.push(mount(Self, options(s.mount, element(''))));
			else if ('hydrate' in s) {
				const target = element(s.found ? server : '');
				// one more element at the end of the root is found after the scripts have run
				if (s.mismatch) target.insertBefore(document.createElement('del'), target.lastChild);
				instances.push(hydrate(Self, { ...options(s.hydrate, target), recover: s.recover }));
			} else if ('attempt' in s) {
				try {
					run(s.attempt);
				} catch {
					// the calls are in the log
				}
			} else if (s.effect) effect(() => run(s.do));
			else if ('define' in s) fns[s.define] = () => run(s.do);
			else if (s.effects === 'flush') flushSync();
			else if (s.effects === 'done') continue;
			else if ('invoke' in s) fns[s.invoke]();
			else if ('throw' in s) fail(s.throw);
		}
	};
	new Function(document.head.querySelector('script').textContent)();
	try {
		run(program);
		flushSync();
		const actual = await Promise.all(log.map(async (l) => (l[0] === 'value' ? ['value', l[1], await show(l[2], true)] : l)));
		assert.deepEqual(actual, expected, 'the calls and their outcomes');
		await new Promise((r) => setTimeout(r, 0));
		for (const x of instances) await unmount(x);
	} finally {
		reset(false);
		delete window.__svelte;
		for (const t of targets) t.remove();
	}
}
`);

/* ---------- output ---------- */

/** @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : []);

if (check) {
	const bad = list(OUT).filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, content] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) bad.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== content) bad.push(`different: ${f}`);
	}
	if (bad.length) {
		console.error(bad.join('\n'));
		process.exit(1);
	}
	console.log(`${files.size} files are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, content] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), content);
	}
	console.log(`${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests written to ${path.relative(ROOT, OUT)}`);
}
