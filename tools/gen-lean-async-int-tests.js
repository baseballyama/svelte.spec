#!/usr/bin/env node
// Generates conformance tests from the connected models of the extended Lean model of asynchronous
// reactivity (SvelteAsync, files Int*.lean; spec/93-annex-d-formal/09-async.md,
// sec-annex-d-async-int-tests).
//
//   node tools/gen-lean-async-int-tests.js [--count 20] [--seed 1] [--out DIR]
//
// The model is `svelte-model async-int` (or `lake env lean --run tools/lean-async-int-run.lean`
// when the executable is not built). Three kinds of tests, on random components in async mode (as
// in tools/gen-lean-async-full-tests.js: `$state` sources, `$derived` deriveds, async deriveds in the
// script, `<svelte:boundary>` blocks and await expressions whose promises the test settles):
//
// - `settled-*`: updates, some followed in the same task by a call of `settled()`, and calls of
//   `settled()` without a change; after every input, the promises of `settled()` that have resolved
//   are those of the model (int_settled_resolves, int_settled_waits, int_settled_merged,
//   int_settled_idle), and once every promise has settled, every promise of `settled()` has
//   resolved. A promise that has not resolved is justified by async.settled.resolves ("after" the
//   commit); a promise that has resolved at the input that commits its batch by step 8 of
//   CommitBatch (sec-commitbatch) and, for a merged batch, async.settled.merged and MergeBatch step 4
//   (sec-mergebatch); a call without a change that resolves at once, while other batches may still
//   be pending, by EnsureBatch (sec-ensurebatch) and CommitBatch, and by async.settled.idle when no
//   work is pending.
// - `signal-*`: after every input, every signal returned by `getAbortSignal()` is aborted exactly
//   when the model aborted it (int_signal_aborted; async.abort.rerun), the implementation made one
//   call of `getAbortSignal()` per evaluation of the model that requested a signal
//   (sec-getabortsignal, step 5), and the reason of an aborted signal is an `Error`
//   (async.abort.reason; checked here only, not proved). The `abort` events are counted as well;
//   their number, like `throwIfAborted()`, is the platform's (DOM Standard), so it is not asserted
//   beyond that one event per aborted signal is dispatched. Only programs in which at least one
//   aborted signal is compared are kept.
// - `hydrate-*`: components with async work in the root content (await expressions outside the
//   boundaries with a `pending` snippet, async deriveds of the script, which make script steps),
//   rendered on the server, where every promise settles at once, and hydrated with the client's
//   promises settled one by one in a random order; after each, the document is the model's (`hdoc`,
//   int_hydrate_doc, int_hydrate_server; async.hydrate.resolved, async.hydrate.pending), and the
//   root paragraph of the server is kept.
//
// The inputs compared stop where the executable flags a case that the model leaves to the
// implementation or does not model (sec-annex-d-async-ext-executable): `unmerged`, `asyncOverlap`,
// `depsDiffer`, content that does not show yet while a batch is open (`heldBatch`), a blocked
// run that replaces an evaluation, which the model decides with the dependencies of the committed
// value instead of those of the replaced run (`blockedRep`, sec-annex-d-async-int-not-proved), and
// an open batch whose write a later committed write supersedes, for which whether the batch is
// validated again is implementation-defined (`superseded`,
// sec-annex-d-async-int-findings), and a commit that replaces the committed evaluation of an
// expression that gates a run of an open batch without a run of it, which async.batch.rebase read
// literally evaluates again in that batch's view and the validation of sec-async-batch-view does
// not (`rebaseLit`, sec-annex-d-async-int-findings).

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
const count = Number(opt('count', 20));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-async-int')));
const useLean = args.includes('--lean');

function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

/** a value in its own `<b>` element */
const b = (node) => ({ el: 'b', children: [node] });
const answer = (j, req) => 1000 * (j + 1) + req;

/**
 * A random program of `async-full`. `kind`: `settled` and `signal` (boundaries without a `pending`
 * snippet, so that after mounting no content waits to be shown; no conditional expressions, whose
 * dependencies differ between views), `hydrate` (async work in the root content, boundaries with a
 * `pending` snippet).
 */
function gen(r, kind) {
	const int = (n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const nD = int(3);
	const nAD = kind === 'signal' ? int(2) : int(3);
	const nB = kind === 'hydrate' ? 1 + int(3) : int(3);
	const nAT = 1 + int(3);
	const expr = (maxDer, maxAsy, depth) => {
		const leaf = () => {
			const x = r();
			if (maxAsy > 0 && x < 0.3) return { asy: int(maxAsy) };
			if (maxDer > 0 && x < 0.55) return { der: int(maxDer) };
			return { src: int(nS) };
		};
		if (depth <= 0) return leaf();
		const k = r();
		if (k < 0.45) return leaf();
		if (k < 0.85) return { add: [expr(maxDer, maxAsy, depth - 1), expr(maxDer, maxAsy, depth - 1)] };
		return { add: [expr(maxDer, maxAsy, depth - 1), { lit: 1 + int(5) }] };
	};
	const deriveds = Array.from({ length: nD }, (_, k) => expr(k, 0, 2));
	const boundaries = [{}];
	for (let B = 1; B <= nB; B++) boundaries.push({ parent: int(B), pending: kind === 'hydrate' && (B === 1 || r() < 0.7) });
	const sigP = kind === 'signal' ? 0.7 : kind === 'settled' ? 0.3 : 0;
	const asyncs = [];
	for (let j = 0; j < nAD; j++) {
		asyncs.push({ expr: expr(nD, j, 2), sig: r() < sigP, gate: Array.from({ length: j }, (_, g) => g), boundary: 0, script: true });
	}
	for (let j = 0; j < nAT; j++) {
		// in `hydrate`, the first await expression is in the root content when there is no script step
		const B = kind === 'hydrate' && j === 0 && nAD === 0 ? 0 : int(nB + 1);
		asyncs.push({ expr: expr(nD, nAD, 2), sig: r() < sigP, gate: Array.from({ length: nAD }, (_, g) => g), boundary: B });
	}
	const content = boundaries.map(() => []);
	for (let i = 0; i < nS; i++) content[0].push(b({ tag: { src: i } }));
	const nTags = int(3);
	for (let k = 0; k < nTags; k++) content[0].push(b({ tag: expr(nD, nAD, 1) }));
	asyncs.forEach((a, j) => {
		if (j >= nAD) content[a.boundary].push(b({ await: j }));
	});
	const tree = (B) => {
		const kids = [...content[B]];
		for (let C = 1; C <= nB; C++) if (boundaries[C].parent === B) kids.push({ boundary: C, children: [tree(C)] });
		return B === 0 ? kids : { el: 'div', children: kids };
	};
	const top = tree(0);
	const template = [{ el: 'p', children: top.filter((n) => 'el' in n) }, ...top.filter((n) => 'boundary' in n)];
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
	// mounting: every promise settles before the first update
	for (let k = 0; k < asyncs.length + 2; k++) inputs.push({ pick: 0 });
	const len = 6 + int(8);
	for (let k = 0; k < len; k++) {
		const x = r();
		if (kind === 'settled' && x < 0.4) inputs.push({ settled: writes() });
		else if (kind === 'settled' && x < 0.5) inputs.push({ settled: [] });
		else if (x < 0.65) inputs.push({ update: writes() });
		else inputs.push({ pick: int(4) });
	}
	for (let k = 0; k < 8; k++) inputs.push({ pick: 0 });
	const hydrate = Array.from({ length: 12 }, () => int(4));
	return { sources: Array(nS).fill(0), deriveds, asyncs, boundaries, template, inputs, hydrate };
}

function runModel(programs) {
	const input = JSON.stringify(programs);
	const exe = path.join(lean, '.lake/build/bin/svelte-model');
	if (!useLean && fs.existsSync(exe)) {
		const res = JSON.parse(execFileSync(exe, ['async-int'], { input, encoding: 'utf8', maxBuffer: 1 << 28 }));
		if (Array.isArray(res)) return res;
		throw new Error(JSON.stringify(res).slice(0, 500));
	}
	const res = JSON.parse(
		execFileSync('lake', ['env', 'lean', '--run', '../../tools/lean-async-int-run.lean'], { cwd: lean, input, encoding: 'utf8', maxBuffer: 1 << 28 })
	);
	if (res.error) throw new Error(res.error);
	return res;
}

function js(e) {
	if ('src' in e) return `s${e.src}`;
	if ('der' in e) return `d${e.der}`;
	if ('asy' in e) return `a${e.asy}`;
	if ('lit' in e) return String(e.lit);
	return `(${js(e.add[0])} + ${js(e.add[1])})`;
}

function markup(p, nodes, extra) {
	return nodes
		.map((n) => {
			if ('tag' in n) return `{${js(n.tag)}}`;
			if ('await' in n) return `{await q(${n.await}, ${js(p.asyncs[n.await].expr)}${extra(n.await)})}`;
			if ('el' in n) return `<${n.el}>${markup(p, n.children, extra)}</${n.el}>`;
			const pending = p.boundaries[n.boundary].pending ? `{#snippet pending()}<i>p${n.boundary}</i>{/snippet}` : '';
			return `<svelte:boundary>${markup(p, n.children, extra)}${pending}</svelte:boundary>`;
		})
		.join('');
}

/** the HTML of DOM tokens of the model (`null`: nothing is shown) */
function html(dom) {
	if (dom === null) return '';
	const stack = [];
	let s = '';
	for (const t of dom) {
		if (t.startsWith('v:')) s += t.slice(2);
		else if (t.startsWith('pend:')) s += `<i>p${t.slice(5)}</i>`;
		else if (t.startsWith('<')) {
			stack.push(t.slice(1));
			s += `<${t.slice(1)}>`;
		} else s += `</${stack.pop()}>`;
	}
	return s;
}

function script(p, name, imports, qLines, apiLines) {
	const nAD = p.asyncs.filter((a) => a.script).length;
	const lines = ['<script>'];
	if (imports) lines.push(`\t${imports}`, '');
	p.sources.forEach((v, i) => lines.push(`\tlet s${i} = $state(${v});`));
	p.deriveds.forEach((e, k) => lines.push(`\tlet d${k} = $derived(${js(e)});`));
	lines.push('', ...qLines);
	if (apiLines) {
		lines.push(
			'',
			`\tglobalThis.${name} = {`,
			'\t\tupdate(writes) {',
			'\t\t\tfor (const [i, v] of writes) {',
			...p.sources.map((_, i) => `\t\t\t\t${i ? 'else ' : ''}if (i === ${i}) s${i} = v;`),
			'\t\t\t}',
			'\t\t},',
			...apiLines,
			'\t};'
		);
	}
	return { lines, nAD };
}

const CLIENT_Q = [
	'\tconst pending = [];',
	'\tconst all = [];',
	'',
	'\tfunction q(j, request, sig) {',
	'\t\tconst key = `${j}:${request}`;',
	'\t\tconst call = { key, signal: null, events: 0 };',
	'\t\tif (sig) {',
	'\t\t\tcall.signal = getAbortSignal();',
	"\t\t\tcall.signal.addEventListener('abort', () => call.events++);",
	'\t\t}',
	'\t\tall.push(call);',
	'\t\treturn new Promise((resolve) => pending.push({ key, resolve }));',
	'\t}'
];
const CLIENT_API = [
	'\t\tpending,',
	'\t\tall,',
	'\t\tproms: [],',
	'\t\tsettled(writes) {',
	'\t\t\tthis.update(writes);',
	'\t\t\tconst k = this.proms.length;',
	'\t\t\tthis.proms.push(false);',
	'\t\t\tsettled().then(() => (this.proms[k] = true));',
	'\t\t},',
	'\t\tresolve(key, value) {',
	'\t\t\tfor (const p of pending.filter((p) => p.key === key)) {',
	'\t\t\t\tpending.splice(pending.indexOf(p), 1);',
	'\t\t\t\tp.resolve(value);',
	'\t\t\t}',
	'\t\t}'
];

function clientComponent(p, name) {
	const { lines, nAD } = script(p, name, "import { getAbortSignal, settled } from 'svelte';", CLIENT_Q, CLIENT_API);
	if (nAD > 0) lines.push('');
	for (let k = 0; k < nAD; k++) {
		const a = p.asyncs[k];
		lines.push(`\tlet a${k} = $derived(await q(${k}, ${js(a.expr)}${a.sig ? ', true' : ''}));`);
	}
	lines.push('</script>', '', markup(p, p.template, (j) => (p.asyncs[j].sig ? ', true' : '')), '');
	return lines.join('\n');
}

/** hydration: on the server (`$effect.tracking()` is false there) every promise settles by itself */
function hydrateComponent(p, name) {
	const q = [
		'\tconst pending = [];',
		'',
		'\t// `client` is `$effect.tracking()` at the call: true on the client, where the call is made by',
		'\t// a reaction, false on the server',
		'\tfunction q(j, request, client) {',
		'\t\tif (!client) return Promise.resolve(1000 * (j + 1) + request);',
		'\t\tconst key = `${j}:${request}`;',
		'\t\treturn new Promise((resolve) => pending.push({ key, resolve }));',
		'\t}',
		'',
		`\tglobalThis.${name} = {`,
		'\t\tpending,',
		'\t\tresolve(key, value) {',
		'\t\t\tfor (const p of pending.filter((p) => p.key === key)) {',
		'\t\t\t\tpending.splice(pending.indexOf(p), 1);',
		'\t\t\t\tp.resolve(value);',
		'\t\t\t}',
		'\t\t}',
		'\t};'
	];
	const { lines, nAD } = script(p, name, null, q, null);
	if (nAD > 0) lines.push('');
	for (let k = 0; k < nAD; k++) lines.push(`\tlet a${k} = $derived(await q(${k}, ${js(p.asyncs[k].expr)}, $effect.tracking()));`);
	lines.push('</script>', '', markup(p, p.template, () => ', $effect.tracking()'), '');
	return lines.join('\n');
}

const HEADER = (what) => `import { defineTest } from '#harness';

// Generated by tools/gen-lean-async-int-tests.js from the connected models of the Lean model
// SvelteAsync (sec-annex-d-async-int-tests): ${what}`;

/** the inputs with what the model observes after each, up to the first flagged input */
function actions(p, res) {
	const steps = [];
	for (const [n, input] of p.inputs.entries()) {
		const o = res.steps[n];
		if (o.unmerged || o.asyncOverlap || o.depsDiffer || o.heldBatch || o.blockedRep || o.superseded || o.rebaseLit) break;
		let action = null;
		if ('settled' in input) action = { settled: input.settled };
		else if ('update' in input) action = { update: input.update };
		else if (o.resolved) action = { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] };
		if (action) steps.push({ action, html: html(o.dom), proms: o.proms.map((x) => x[1]), sigs: o.sigs });
	}
	return steps;
}

const RUN = `const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		const act = (action) => {
			if (action.settled) api.settled(action.settled);
			else if (action.update) api.update(action.update);
			else api.resolve(...action.resolve);
		};`;

function settledTest(p, res, name) {
	const steps = actions(p, res).map(({ action, html, proms }) => ({ action, html, proms }));
	// an unresolved promise: async.settled.resolves; a promise resolved at the commit of its batch:
	// step 8 of CommitBatch, and for a merged batch async.settled.merged with MergeBatch step 4
	const spec = ['async.settled.resolves', 'async.settled.merged', 'sec-commitbatch', 'sec-mergebatch'];
	// a call without a change: EnsureBatch creates a batch without writes, which CommitBatch commits
	// at once even while other batches are pending; async.settled.idle when no work is pending
	if (p.inputs.some((i) => 'settled' in i && i.settled.length === 0)) spec.push('async.settled.idle', 'sec-ensurebatch');
	return `${HEADER('`steps` are the inputs of the model with, after each, the DOM and whether each\n// promise of `settled()` has resolved (`proms`, in the order of the calls).')}
const steps = ${JSON.stringify(steps)};
const answer = (j, request) => 1000 * (j + 1) + request;

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: 'Generated from the connected models of the Lean model of asynchronous reactivity: after every input, the promises of settled() that have resolved are exactly those whose batch, or the batch it was merged into, has been committed (resolved no earlier than the commit, async.settled.resolves; at the commit, CommitBatch step 8 and async.settled.merged); a call without a change resolves at once (EnsureBatch, CommitBatch); once every promise has settled, every promise of settled() has resolved',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		${RUN}
		await settle();
		for (const [n, { action, html, proms }] of steps.entries()) {
			act(action);
			await settle();
			const label = \`step \${n}: \${JSON.stringify(action)}\`;
			assert.htmlEqual(target.innerHTML, html, label + ': DOM');
			assert.deepEqual(api.proms, proms, label + ': resolved promises of settled()');
		}
		for (let k = 0; k < 500 && api.pending.length > 0; k++) {
			const key = api.pending[0].key;
			const [j, request] = key.split(':').map(Number);
			api.resolve(key, answer(j, request));
			await settle();
		}
		assert.ok(api.proms.every((x) => x), 'every promise of settled() resolves once every promise has settled');
	}
});
`;
}

function signalTest(p, res, name) {
	const steps = actions(p, res).map(({ action, sigs }) => ({ action, sigs }));
	return `${HEADER('`steps` are the inputs of the model with, after each, every evaluation that requested a\n// signal as [expression, request, aborted, fired] (the signal object of IntSignal.lean).')}
const steps = ${JSON.stringify(steps)};
const mountSigs = ${JSON.stringify(res.mount.sigs)};

export default defineTest({
	spec: ['async.abort.rerun', 'async.abort.reason', 'sec-getabortsignal'],
	description: 'Generated from the connected models of the Lean model of asynchronous reactivity: after every input, getAbortSignal() has been called once per evaluation of the model that requested a signal, every signal is aborted exactly when the model aborted it, and the reason of an aborted signal is an Error',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, tick }) {
		const api = globalThis.${name};
		${RUN}
		// the evaluations of the model that requested a signal, in the order in which they started,
		// are matched with the calls of getAbortSignal() of the implementation with the same key
		// (expression and request), in the order of the calls; every key is compared
		const check = (label, sigs) => {
			const model = new Map();
			for (const [j, request, aborted, fired] of sigs) {
				const key = j + ':' + request;
				if (!model.has(key)) model.set(key, []);
				model.get(key).push({ aborted, fired });
			}
			const keys = new Set([...model.keys(), ...api.all.filter((c) => c.signal).map((c) => c.key)]);
			for (const key of keys) {
				const evals = model.get(key) ?? [];
				const calls = api.all.filter((c) => c.signal && c.key === key);
				assert.equal(calls.length, evals.length, label + ': ' + key + ' calls of getAbortSignal()');
				for (const [k, c] of calls.entries()) {
					const s = c.signal;
					assert.equal(s.aborted, evals[k].aborted, label + ': ' + key + ' #' + k + ' aborted');
					assert.equal(c.events, evals[k].fired, label + ': ' + key + ' #' + k + ' abort events');
					if (s.aborted) assert.ok(s.reason instanceof Error, label + ': ' + key + ' #' + k + ' reason is an Error');
				}
			}
		};
		await settle();
		check('mount', mountSigs);
		for (const [n, { action, sigs }] of steps.entries()) {
			act(action);
			await settle();
			check(\`step \${n}: \${JSON.stringify(action)}\`, sigs);
		}
	}
});
`;
}

function hydrateTest(p, res, name) {
	const spec = ['async.hydrate.resolved', 'async.ssr.await-render'];
	if (p.boundaries.some((x, B) => B > 0 && x.pending)) spec.push('async.hydrate.pending', 'async.ssr.pending');
	const docs = res.hydration.map((h) => ({ resolved: h.resolved ? `${h.resolved[0]}:${h.resolved[1]}` : null, html: html(h.doc) }));
	return `${HEADER('`ssrHtml` is the server output of the model and `docs` the documents of a hydration\n// (`hdoc`, int_hydrate_doc) in which the promises of the client settle one by one in the given order.')}
const docs = ${JSON.stringify(docs)};
const answer = (j, request) => 1000 * (j + 1) + request;

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: 'Generated from the connected models of the Lean model of asynchronous reactivity: with async work in the root content and script steps, hydration keeps the server output while that work is pending, takes the root content over without replacing it, and shows the content of each boundary whose server output is its pending snippet once its async work has settled, with the values of the server',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	ssrHtml: ${JSON.stringify(html(res.server))},

	async test({ assert, target, tick, mode }) {
		if (mode !== 'hydrate') return;
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		const p = target.querySelector('p');
		assert.htmlEqual(target.innerHTML, docs[0].html, 'when hydration starts');
		for (const [n, doc] of docs.slice(1).entries()) {
			const [j, request] = doc.resolved.split(':').map(Number);
			api.resolve(doc.resolved, answer(j, request));
			await settle();
			assert.htmlEqual(target.innerHTML, doc.html, \`after \${n + 1} settlements (\${doc.resolved})\`);
			assert.equal(target.querySelector('p'), p, 'the server-rendered root paragraph is kept');
		}
	}
});
`;
}

const r = rng(seed);
const pad = (k) => String(k).padStart(3, '0');
const sd = String(seed).padStart(2, '0');
const entries = [];
for (let k = 0; k < count; k++) entries.push({ id: `settled-${sd}-${pad(k)}`, p: gen(r, 'settled') });
for (let k = 0; k < count; k++) entries.push({ id: `signal-${sd}-${pad(k)}`, p: gen(r, 'signal') });
for (let k = 0; k < count; k++) entries.push({ id: `hydrate-${sd}-${pad(k)}`, p: gen(r, 'hydrate') });
// further candidates for `signal-*`, generated after the others so that those stay the same
for (let k = 0; k < 4 * count; k++) entries.push({ id: 'signal-extra', p: gen(r, 'signal') });
const programs = entries.map((e) => e.p);
let results = runModel(programs);
for (let round = 0; round < 20; round++) {
	const open = programs.filter((p, k) => results[k].steps.at(-1).pending.length > 0);
	if (open.length === 0) break;
	for (const p of open) for (let k = 0; k < 8; k++) p.inputs.push({ pick: 0 });
	results = runModel(programs);
}
// keep the `signal-*` programs in which at least one aborted signal is compared, in order
const comparesAbort = (p, res) => res.mount.sigs.some((x) => x[2]) || actions(p, res).some((st) => st.sigs.some((x) => x[2]));
{
	const kept = [];
	let n = 0;
	entries.forEach((e, k) => {
		if (!e.id.startsWith('signal-')) return kept.push(k);
		if (n < count && comparesAbort(e.p, results[k])) kept.push({ k, id: `signal-${sd}-${pad(n++)}` });
	});
	const ks = kept.map((x) => (typeof x === 'number' ? x : x.k));
	const ids = kept.map((x) => (typeof x === 'number' ? entries[x].id : x.id));
	const ps = ks.map((k) => entries[k].p);
	const rs = ks.map((k) => results[k]);
	entries.length = 0;
	ks.forEach((_, i) => entries.push({ id: ids[i], p: ps[i] }));
	results = rs;
	if (n < count) console.warn(`only ${n} signal programs compare an aborted signal`);
}

fs.mkdirSync(out, { recursive: true });
for (const d of fs.readdirSync(out)) {
	if (/^(settled|signal|hydrate)-/.test(d)) fs.rmSync(path.join(out, d), { recursive: true });
}
entries.forEach(({ id, p }, k) => {
	const res = results[k];
	const name = `__formal_async_int_${id.replace(/-/g, '_')}`;
	const dir = path.join(out, id);
	fs.mkdirSync(dir, { recursive: true });
	if (id.startsWith('hydrate-')) {
		fs.writeFileSync(path.join(dir, 'main.svelte'), hydrateComponent(p, name));
		fs.writeFileSync(path.join(dir, 'test.js'), hydrateTest(p, res, name));
	} else {
		fs.writeFileSync(path.join(dir, 'main.svelte'), clientComponent(p, name));
		fs.writeFileSync(path.join(dir, 'test.js'), id.startsWith('settled-') ? settledTest(p, res, name) : signalTest(p, res, name));
	}
	fs.writeFileSync(path.join(dir, 'program.json'), JSON.stringify(p) + '\n');
});
console.log(`wrote ${entries.length} tests to ${path.relative(root, out)}`);
