#!/usr/bin/env node
// Generates conformance tests from the Lean model of asynchronous reactivity (SvelteAsync,
// spec/93-annex-d-formal/09-async.md, sec-annex-d-async-tests).
//
//   node tools/gen-lean-async-tests.js [--count 60] [--seed 1] [--out DIR] [--clean] [--exact]
//
// Each test is a random component in async mode with `$state` sources, `$derived` deriveds, and
// async expressions `{await q(j, request)}` whose promises the test resolves, and a random list of
// inputs (updates, forks, commits and discards of forks, resolutions of pending runs). The model
// (`svelte-model async`, or `lake env lean --run tools/lean-async-run.lean` when the executable is
// not built) runs the inputs, and the test checks against the implementation the properties that
// the theorems of the model prove (sec-annex-d-async-theorems):
//
// - before the runs of the mount settle, the paragraph is not inserted (async.initial.root-waits);
// - after every input, the paragraph shows a coherent state: every derived and every async value
//   is the one computed from the source values it shows (no torn reads: async.batch.atomic,
//   async.batch.wait);
// - creating or discarding a fork changes nothing (async.fork.speculative, async.fork.discard);
// - once every pending promise has settled, the paragraph shows the final state that the model
//   computes: the latest write to each source, committed forks included (async.batch.commit,
//   async.fork.commit, async.fork.commit-order).
//
// With `--exact`, each test also asserts the paragraph that the model shows after every input.
// The model makes choices that the specification leaves open (sec-annex-d-async-variants), so these
// assertions are not conformance requirements; `--exact` exists to measure how closely the model
// follows the reference implementation.

import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const lean = path.join(root, 'formal/lean');

const args = process.argv.slice(2);
const opt = (name, def) => {
	const i = args.indexOf(`--${name}`);
	return i >= 0 ? args[i + 1] : def;
};
const count = Number(opt('count', 60));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-async')));
const clean = args.includes('--clean');
const exactAll = args.includes('--exact');

function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

function gen(r) {
	const int = (n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const nD = int(3);
	const nA = 1 + int(3);

	/** an expression over sources and the deriveds below `maxDer` */
	const expr = (maxDer, depth) => {
		const leaf = () => (maxDer > 0 && r() < 0.3 ? { der: int(maxDer) } : { src: int(nS) });
		if (depth <= 0) return leaf();
		const k = r();
		if (k < 0.35) return leaf();
		if (k < 0.75) return { add: [expr(maxDer, depth - 1), expr(maxDer, depth - 1)] };
		if (k < 0.85) return { add: [expr(maxDer, depth - 1), { lit: 1 + int(5) }] };
		return { ite: [expr(maxDer, depth - 1), expr(maxDer, depth - 1), expr(maxDer, depth - 1)] };
	};

	const deriveds = Array.from({ length: nD }, (_, k) => expr(k, 2));
	const asyncs = Array.from({ length: nA }, () => expr(nD, 2));
	const nodes = [
		...Array.from({ length: nS }, (_, i) => ({ src: i })),
		...Array.from({ length: nD }, (_, k) => ({ der: k })),
		...Array.from({ length: nA }, (_, j) => ({ async: j }))
	];
	for (let i = nodes.length - 1; i > 0; i--) {
		const j = int(i + 1);
		[nodes[i], nodes[j]] = [nodes[j], nodes[i]];
	}

	// fresh values per source, so that no write is a write of an equal value
	const next = Array.from({ length: nS }, () => 1);
	const fresh = (i) => next[i]++ * 10 + i;
	const writes = () => {
		const n = 1 + int(2);
		const ws = [];
		for (let k = 0; k < n; k++) {
			const i = int(nS);
			if (!ws.some((w) => w[0] === i)) ws.push([i, fresh(i)]);
		}
		return ws;
	};

	const inputs = [];
	// resolve the runs of the mount (as many picks as async expressions, at most)
	for (let j = 0; j < nA; j++) inputs.push({ pick: 0 });
	const live = [];
	const len = 6 + int(8);
	for (let k = 0; k < len; k++) {
		const t = inputs.length + 1;
		const x = r();
		if (x < 0.4) inputs.push({ update: writes() });
		else if (x < 0.75) inputs.push({ pick: int(4) });
		else if (x < 0.85 && live.length === 0) {
			inputs.push({ fork: writes() });
			live.push(t);
		} else if (live.length > 0) {
			const f = live.pop();
			inputs.push(r() < 0.5 ? { commit: f } : { discard: f });
		} else inputs.push({ pick: int(4) });
	}
	// settle everything that is left
	for (let k = 0; k < 6; k++) inputs.push({ pick: 0 });
	return { sources: Array(nS).fill(0), deriveds, asyncs, nodes, inputs };
}

function runModel(programs) {
	const input = JSON.stringify(programs);
	const exe = path.join(lean, '.lake/build/bin/svelte-model');
	try {
		if (fs.existsSync(exe)) {
			const res = execFileSync(exe, ['async'], { input, encoding: 'utf8' });
			return JSON.parse(res);
		}
	} catch {
		// fall back below
	}
	const res = execFileSync('lake', ['env', 'lean', '--run', '../../tools/lean-async-run.lean'], {
		cwd: lean,
		input,
		encoding: 'utf8',
		maxBuffer: 1 << 28
	});
	const json = JSON.parse(res);
	if (json.error) throw new Error(json.error);
	return json;
}

function js(e) {
	if ('src' in e) return `s${e.src}`;
	if ('der' in e) return `d${e.der}`;
	if ('lit' in e) return String(e.lit);
	if ('add' in e) return `(${js(e.add[0])} + ${js(e.add[1])})`;
	return `(${js(e.ite[0])} ? ${js(e.ite[1])} : ${js(e.ite[2])})`;
}

function component(p, name) {
	const lines = ['<script>', "\timport { fork } from 'svelte';", ''];
	p.sources.forEach((v, i) => lines.push(`\tlet s${i} = $state(${v});`));
	p.deriveds.forEach((e, k) => lines.push(`\tlet d${k} = $derived(${js(e)});`));
	lines.push(
		'',
		'\tconst pending = [];',
		'\tconst forks = new Map();',
		'',
		'\tfunction q(j, request) {',
		'\t\treturn new Promise((resolve) => pending.push({ key: `${j}:${request}`, resolve }));',
		'\t}',
		'',
		'\tfunction set(writes) {',
		'\t\tfor (const [i, v] of writes) {',
		...p.sources.map((_, i) => `\t\t\t${i ? 'else ' : ''}if (i === ${i}) s${i} = v;`),
		'\t\t}',
		'\t}',
		'',
		`\tglobalThis.${name} = {`,
		'\t\tupdate: set,',
		'\t\tfork: (t, writes) => forks.set(t, fork(() => set(writes))),',
		'\t\tcommit: (t) => forks.get(t).commit(),',
		'\t\tdiscard: (t) => forks.get(t).discard(),',
		'\t\tpending,',
		'\t\tresolve(key, value) {',
		'\t\t\tfor (const p of pending.filter((p) => p.key === key)) {',
		'\t\t\t\tpending.splice(pending.indexOf(p), 1);',
		'\t\t\t\tp.resolve(value);',
		'\t\t\t}',
		'\t\t}',
		'\t};',
		'</script>',
		''
	);
	const parts = p.nodes.map((n) =>
		'src' in n ? `{s${n.src}}` : 'der' in n ? `{d${n.der}}` : `{await q(${n.async}, ${js(p.asyncs[n.async])})}`
	);
	lines.push(`<p>${parts.join(' ')}</p>`, '');
	return lines.join('\n');
}

function testFile(p, res, name, exact, extraSpec = []) {
	const show = (o) => (o.dom === null ? null : o.dom.map((v) => (v === null ? '' : String(v))).join(' '));
	const steps = p.inputs.map((input, n) => {
		const o = res.steps[n];
		let action;
		if ('update' in input) action = { update: input.update };
		else if ('fork' in input) action = { fork: [n + 1, input.fork] };
		else if ('commit' in input) action = { commit: input.commit };
		else if ('discard' in input) action = { discard: input.discard };
		else if ('resolve' in input) action = { resolve: [`${input.resolve[0]}:${input.resolve[1]}`, input.resolve[2]] };
		else action = o.resolved ? { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] } : null;
		return exact ? { action, dom: show(o) } : { action };
	});
	const used = steps.filter((s) => s.action !== null);
	const final = show(res.steps.at(-1));
	const spec = new Set(['async.initial.root-waits', 'async.batch.atomic', 'async.batch.wait', 'async.batch.commit']);
	if (p.inputs.some((i) => 'fork' in i)) spec.add('async.fork.speculative');
	if (p.inputs.some((i) => 'commit' in i)) spec.add('async.fork.commit');
	// async.fork.commit-order is exercised only when an update after a committed fork writes a source
	// that the fork writes
	const commitOrder = p.inputs.some((i) => {
		if (!('commit' in i)) return false;
		const f = p.inputs[i.commit - 1];
		const srcs = new Set(f.fork.map(([s]) => s));
		return p.inputs.slice(i.commit).some((u) => 'update' in u && u.update.some(([s]) => srcs.has(s)));
	});
	if (commitOrder) spec.add('async.fork.commit-order');
	if (p.inputs.some((i) => 'discard' in i)) spec.add('async.fork.discard');
	for (const x of extraSpec) spec.add(x);
	// the nodes of the paragraph, and the functions that compute deriveds and requests
	const nodes = JSON.stringify(p.nodes.map((n) => ('src' in n ? ['s', n.src] : 'der' in n ? ['d', n.der] : ['a', n.async])));
	const ders = p.deriveds.map((e) => `(s, d) => ${jsv(e)}`).join(', ');
	const reqs = p.asyncs.map((e) => `(s, d) => ${jsv(e)}`).join(', ');
	return `import { defineTest } from '#harness';

// Generated by tools/gen-lean-async-tests.js from the Lean model SvelteAsync
// (sec-annex-d-async-tests). The inputs are those of the model; \`final\` is the paragraph that the
// model shows once every promise has settled.
const steps = ${JSON.stringify(used)};
const final = ${JSON.stringify(final)};

// the nodes of the paragraph ([kind, index]), and how deriveds and requests are computed
const nodes = ${nodes};
const deriveds = [${ders}];
const requests = [${reqs}];
const answer = (j, request) => 1000 * (j + 1) + request;

export default defineTest({
	spec: ${JSON.stringify([...spec])},
	description: ${JSON.stringify(`Generated from the Lean model of asynchronous reactivity: the root content waits for the runs of the mount, every input leaves the DOM in a coherent state (no torn reads), forks and their discards change nothing${exact ? ', the DOM after every input is the one the model shows' : ''}, and once every promise has settled the DOM shows the final state of the model`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const text = async () => {
			await tick();
			await tick();
			const [p] = target.querySelectorAll('p');
			return p === undefined ? null : p.textContent;
		};
		// every derived and async value shown is the one computed from the source values shown
		const coherent = (t, label) => {
			const xs = t.split(' ').map(Number);
			const s = [];
			nodes.forEach(([k, i], n) => { if (k === 's') s[i] = xs[n]; });
			const d = [];
			deriveds.forEach((f, k) => (d[k] = f(s, d)));
			const expected = nodes.map(([k, i]) => (k === 's' ? s[i] : k === 'd' ? d[i] : answer(i, requests[i](s, d))));
			assert.equal(t, expected.join(' '), label + ': torn read');
		};
		let shown = await text();
		assert.equal(shown, null, 'mount');
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			if (action.update) api.update(action.update);
			else if (action.fork) api.fork(...action.fork);
			else if (action.commit) api.commit(action.commit);
			else if (action.discard) api.discard(action.discard);
			else api.resolve(...action.resolve);
			const label = \`step \${n}: \${JSON.stringify(action)}\`;
			const now = await text();
			if (action.fork || action.discard) assert.equal(now, shown, label + ': a fork is not applied');
			if (now !== null) coherent(now, label);${exact ? "\n\t\t\tassert.equal(now, step.dom, label);" : ''}
			shown = now;
		}
		// settle every promise that is still pending, in the order in which it was created
		for (let k = 0; k < 500 && api.pending.length > 0; k++) {
			const key = api.pending[0].key;
			const [j, request] = key.split(':').map(Number);
			api.resolve(key, answer(j, request));
			const now = await text();
			if (now !== null) coherent(now, \`settle \${key}\`);
		}
		assert.equal(api.pending.length, 0, 'settled');
		assert.equal(await text(), final, 'final state');
	}
});
`;
}

/** an expression as JavaScript over the arrays \`s\` and \`d\` */
function jsv(e) {
	if ('src' in e) return `s[${e.src}]`;
	if ('der' in e) return `d[${e.der}]`;
	if ('lit' in e) return String(e.lit);
	if ('add' in e) return `(${jsv(e.add[0])} + ${jsv(e.add[1])})`;
	return `(${jsv(e.ite[0])} ? ${jsv(e.ite[1])} : ${jsv(e.ite[2])})`;
}

/**
 * Programs of `SvelteAsync/Examples.lean` (sec-annex-d-async-examples), with the DOM after every
 * input asserted: on them the choices of the model are those of the reference implementation.
 * `n` is source 0, `other` source 1; `{await q(0, ...)}` resolves with `answer`.
 */
const a = (j, req) => 1000 * (j + 1) + req;
const slow = { sources: [0, 0], deriveds: [], asyncs: [{ src: 0 }], nodes: [{ src: 0 }, { src: 1 }, { async: 0 }] };
const scenarios = [
	{
		id: 'scenario-torn',
		spec: ['async.batch.independent'],
		p: {
			sources: [0, 0], deriveds: [], nodes: [{ src: 0 }, { src: 1 }, { async: 0 }],
			asyncs: [{ add: [{ add: [{ src: 0 }, { src: 0 }] }, { src: 1 }] }],
			inputs: [{ resolve: [0, 0, a(0, 0)] }, { update: [[0, 1]] }, { update: [[1, 1]] }, { resolve: [0, 1, a(0, 1)] },
				{ resolve: [0, 2, a(0, 2)] }, { resolve: [0, 3, a(0, 3)] }]
		}
	},
	{
		id: 'scenario-overlap',
		spec: ['async.batch.overlap'],
		p: { ...slow, inputs: [{ resolve: [0, 0, a(0, 0)] }, { update: [[0, 1]] }, { update: [[0, 2]] }, { resolve: [0, 1, a(0, 1)] }, { resolve: [0, 2, a(0, 2)] }] }
	},
	{
		id: 'scenario-supersede',
		spec: ['async.batch.supersede'],
		p: { ...slow, inputs: [{ resolve: [0, 0, a(0, 0)] }, { update: [[0, 1], [1, 1]] }, { update: [[0, 2]] }, { resolve: [0, 2, a(0, 2)] }, { resolve: [0, 1, a(0, 1)] }] }
	},
	{
		id: 'scenario-three-batches',
		spec: ['async.batch.supersede', 'async.batch.overlap'],
		p: { ...slow, inputs: [{ resolve: [0, 0, a(0, 0)] }, { update: [[0, 1]] }, { update: [[0, 2]] }, { update: [[0, 3]] },
			{ resolve: [0, 2, a(0, 2)] }, { resolve: [0, 1, a(0, 1)] }, { resolve: [0, 3, a(0, 3)] }] }
	},
	{
		id: 'scenario-independent',
		spec: ['async.batch.independent'],
		p: { ...slow, inputs: [{ resolve: [0, 0, a(0, 0)] }, { update: [[0, 1]] }, { update: [[1, 5]] }, { resolve: [0, 1, a(0, 1)] }] }
	},
	{
		id: 'scenario-fork-commit-settled',
		spec: [],
		p: { ...slow, inputs: [{ resolve: [0, 0, a(0, 0)] }, { fork: [[0, 5]] }, { resolve: [0, 5, a(0, 5)] }, { commit: 2 }] }
	},
	{
		id: 'scenario-fork-commit-pending',
		spec: [],
		p: { ...slow, inputs: [{ resolve: [0, 0, a(0, 0)] }, { fork: [[0, 5]] }, { commit: 2 }, { resolve: [0, 5, a(0, 5)] }] }
	},
	{
		id: 'scenario-fork-discard',
		spec: [],
		p: { ...slow, inputs: [{ resolve: [0, 0, a(0, 0)] }, { fork: [[0, 5]] }, { discard: 2 }, { resolve: [0, 5, a(0, 5)] }, { update: [[0, 1]] }, { resolve: [0, 1, a(0, 1)] }] }
	},
	{
		id: 'scenario-fork-superseded',
		spec: ['async.fork.commit-superseded'],
		p: { ...slow, inputs: [{ resolve: [0, 0, a(0, 0)] }, { fork: [[0, 5]] }, { update: [[0, 1]] }, { resolve: [0, 1, a(0, 1)] }, { commit: 2 }, { resolve: [0, 1, a(0, 1)] }] }
	}
];

const r = rng(seed);
const generated = Array.from({ length: count }, (_, k) => ({
	id: `gen-${String(seed).padStart(2, '0')}-${String(k).padStart(3, '0')}`,
	p: gen(r),
	exact: exactAll,
	spec: []
}));
const entries = [...scenarios.map((x) => ({ ...x, exact: true })), ...generated];
const programs = entries.map((e) => e.p);
// resolve pending runs until none is left, so that the last observation of the model is settled
let results = runModel(programs);
for (let round = 0; round < 20; round++) {
	const open = programs.filter((p, k) => results[k].steps.at(-1).pending > 0);
	if (open.length === 0) break;
	for (const p of open) for (let k = 0; k < 8; k++) p.inputs.push({ pick: 0 });
	results = runModel(programs);
}
for (const [k, res] of results.entries()) {
	if (res.steps.at(-1).pending > 0) throw new Error(`program ${entries[k].id} does not settle`);
}

if (clean && fs.existsSync(out)) {
	for (const d of fs.readdirSync(out)) if (d.startsWith('gen-') || d.startsWith('scenario-')) fs.rmSync(path.join(out, d), { recursive: true });
}
fs.mkdirSync(out, { recursive: true });
let forks = 0;
entries.forEach(({ id, p, exact, spec }, k) => {
	const name = `__formal_async_${id.replace(/-/g, '_')}`;
	const dir = path.join(out, id);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), component(p, name));
	fs.writeFileSync(path.join(dir, 'test.js'), testFile(p, results[k], name, exact, spec));
	fs.writeFileSync(path.join(dir, 'program.json'), JSON.stringify(p) + '\n');
	if (p.inputs.some((i) => 'fork' in i)) forks++;
});
console.log(`wrote ${entries.length} tests to ${path.relative(root, out)} (${scenarios.length} scenarios, ${forks} with forks)`);
