#!/usr/bin/env node
// Generates conformance tests from the Lean model of asynchronous reactivity (SvelteAsync,
// spec/93-annex-d-formal/08-async.md, sec-annex-d-async-tests).
//
//   node tools/gen-lean-async-tests.js [--count 40] [--seed 1] [--out DIR] [--clean]
//
// Each test is a random component in async mode with `$state` sources, `$derived` deriveds, and
// async expressions `{await q(j, request)}` whose promises the test resolves, and a random list of
// inputs (updates, forks, commits and discards of forks, resolutions of pending runs). The model
// (`svelte-model async`, or `lake env lean --run tools/lean-async-run.lean` when the executable is
// not built) computes the DOM after mounting and after each input; the test checks it against the
// implementation.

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
const count = Number(opt('count', 40));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-async')));
const clean = args.includes('--clean');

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

function testFile(p, res, name) {
	const show = (o) => (o.dom === null ? null : o.dom.map((v) => (v === null ? '' : String(v))).join(' '));
	const steps = p.inputs.map((input, n) => {
		const o = res.steps[n];
		let action;
		if ('update' in input) action = { update: input.update };
		else if ('fork' in input) action = { fork: [n + 1, input.fork] };
		else if ('commit' in input) action = { commit: input.commit };
		else if ('discard' in input) action = { discard: input.discard };
		else action = o.resolved ? { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] } : null;
		return { action, dom: show(o) };
	});
	const used = steps.filter((s) => s.action !== null);
	const spec = new Set(['async.batch.atomic', 'async.batch.wait', 'async.batch.commit']);
	if (p.inputs.some((i) => 'fork' in i)) spec.add('async.fork.speculative');
	if (p.inputs.some((i) => 'commit' in i)) spec.add('async.fork.commit');
	if (p.inputs.some((i) => 'discard' in i)) spec.add('async.fork.discard');
	return `import { defineTest } from '#harness';

// Generated by tools/gen-lean-async-tests.js from the Lean model SvelteAsync
// (sec-annex-d-async-tests). Each step is an input and the text of the paragraph that the model
// shows after it (null: the root content is not inserted yet).
const steps = ${JSON.stringify(used, null, '\t').replace(/\n/g, '\n')};

export default defineTest({
	spec: ${JSON.stringify([...spec])},
	description: 'Generated from the Lean model of asynchronous reactivity: after mounting and after each update, fork, commit, discard or resolution, the DOM shows the state that the model commits (client only: the inputs are updates)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const check = async (expected, label) => {
			await tick();
			await tick();
			const [p] = target.querySelectorAll('p');
			if (expected === null) assert.equal(p, undefined, label);
			else assert.equal(p?.textContent, expected, label);
		};
		await check(${JSON.stringify(show(res.mount))}, 'mount');
		for (const [n, { action, dom }] of steps.entries()) {
			if (action.update) api.update(action.update);
			else if (action.fork) api.fork(...action.fork);
			else if (action.commit) api.commit(action.commit);
			else if (action.discard) api.discard(action.discard);
			else api.resolve(...action.resolve);
			await check(dom, \`step \${n}: \${JSON.stringify(action)}\`);
		}
	}
});
`;
}

const r = rng(seed);
const programs = Array.from({ length: count }, () => gen(r));
const results = runModel(programs);

if (clean && fs.existsSync(out)) {
	for (const d of fs.readdirSync(out)) if (d.startsWith('gen-')) fs.rmSync(path.join(out, d), { recursive: true });
}
fs.mkdirSync(out, { recursive: true });
let forks = 0;
programs.forEach((p, k) => {
	const id = `gen-${String(seed).padStart(2, '0')}-${String(k).padStart(3, '0')}`;
	const name = `__formal_async_${id.replace(/-/g, '_')}`;
	const dir = path.join(out, id);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), component(p, name));
	fs.writeFileSync(path.join(dir, 'test.js'), testFile(p, results[k], name));
	fs.writeFileSync(path.join(dir, 'program.json'), JSON.stringify(p) + '\n');
	if (p.inputs.some((i) => 'fork' in i)) forks++;
});
console.log(`wrote ${programs.length} tests to ${path.relative(root, out)} (${forks} with forks)`);
