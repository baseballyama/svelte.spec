#!/usr/bin/env node
// Generates conformance tests from the extensions of the Lean model of asynchronous reactivity
// (SvelteAsync, files Ext*.lean; spec/93-annex-d-formal/09-async.md, sec-annex-d-async-ext-tests).
//
//   node tools/gen-lean-async-ext-tests.js [--count 20] [--seed 1] [--out DIR] [--clean]
//
// The model (`lake env lean --run tools/lean-async-ext-run.lean`, the commands `async-ext`,
// `async-signal` and `async-eager` of `svelte-model`) runs the programs, and the tests check against
// the implementation what the theorems of the extensions prove:
//
// - `pending-*`: `$effect.pending()` in the root content and in every boundary, as the
//   specification counts it, with the evaluations with the current value that blocked runs stand for
//   (`pendingSpecS`, ext_cur_counted, ext_cur_settled; async.effect-pending.count), and the DOM, after
//   every input; the tests settle the evaluations with the current value by their keys;
// - `hydrate-*`: hydration of the server output with promises of the client that the test settles
//   one by one: the document is the server output when hydration starts, then the server output
//   with the content of each boundary in place of its `pending` snippet as soon as the boundary
//   shows its content (ext_hydrate_dom, ext_hydrate_server; async.hydrate.resolved,
//   async.hydrate.pending);
// - `abort-*`: random programs whose async expressions call `getAbortSignal()`: after every input,
//   `signal.aborted` of every evaluation is the model's (`OSt`, ext_spec_abort_dead,
//   ext_signal_current; async.abort.rerun); the test settles the promise of an evaluation whose
//   signal is aborted with a value that no evaluation computes, and checks that the DOM never shows
//   it (async.abort.discard-outcome), and that once everything has settled the DOM is the model's;
// - `reject-*`: random programs where some promises reject: every boundary has a `failed` snippet,
//   and after every input the boundaries that show it are the failed boundaries of the model
//   (`fstep`, ext_fail_commit, ext_fail_at_commit; async.error.boundary), up to the first failure;
// - `signal-*`: random evaluations that call `getAbortSignal()` around awaits and calls of async
//   functions: the value, or the error code shown by the `failed` snippet, is the model's
//   (`EProg`, ext_get_abort_signal_*; async.abort.after-await, async.abort.outside-reaction);
// - `eager-*`: `$state.eager` while a batch waits for async work and with forks (ext_eager_latest,
//   ext_eager_fork; state.eager.pending, async.eager.fork).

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
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-async-ext')));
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

// The model runs through the front end `tools/lean-async-ext-run.lean` on the modules of SvelteAsync,
// which are built first: a `svelte-model` executable can be older than the sources.
let built = false;
function runModel(command, programs) {
	if (!built) {
		execFileSync('lake', ['build', 'SvelteAsync.ExtExe'], { cwd: lean, stdio: ['ignore', 'ignore', 'inherit'] });
		built = true;
	}
	const res = execFileSync('lake', ['env', 'lean', '--run', '../../tools/lean-async-ext-run.lean', command], {
		cwd: lean,
		input: JSON.stringify(programs),
		encoding: 'utf8',
		maxBuffer: 1 << 28
	});
	const json = JSON.parse(res);
	if (json.error) throw new Error(json.error);
	return json;
}

/** a value in its own `<b>` element */
const b = (node) => ({ el: 'b', children: [node] });
const answer = (j, req) => 1000 * (j + 1) + req;

/** a random program of `async-full` (as in tools/gen-lean-async-full-tests.js) */
//
// `hydrate`: no async derived in the script and every async expression of the template inside a
// boundary with a `pending` snippet, so that no async work belongs to the root unit. The model holds
// every unit until the root content shows and the root content until every script step has settled
// (sec-annex-d-async-ext-hydrate); hydration shows the content of a boundary that does not depend on
// a pending script step or on pending work of an enclosing unit as soon as its own work has settled
// (async.script.suspend, async.hydrate.pending), so the generated hydrations avoid that difference.
function gen(r, { sig, hydrate = false }) {
	const int = (n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const nD = int(3);
	const nAD = hydrate ? 0 : int(3);
	const nB = 1 + int(3);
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
		if (k < 0.4) return leaf();
		if (k < 0.75) return { add: [expr(maxDer, maxAsy, depth - 1), expr(maxDer, maxAsy, depth - 1)] };
		if (k < 0.85) return { add: [expr(maxDer, maxAsy, depth - 1), { lit: 1 + int(5) }] };
		return { ite: [expr(maxDer, maxAsy, depth - 1), expr(maxDer, maxAsy, depth - 1), expr(maxDer, maxAsy, depth - 1)] };
	};
	const deriveds = Array.from({ length: nD }, (_, k) => expr(k, 0, 2));
	const boundaries = [{}];
	for (let B = 1; B <= nB; B++) boundaries.push({ parent: int(B), pending: (hydrate && B === 1) || r() < 0.6 });
	const unit = (B) => (B === 0 || boundaries[B].pending ? B : unit(boundaries[B].parent));
	const units = Array.from({ length: nB }, (_, k) => k + 1).filter((B) => unit(B) !== 0);
	const place = () => (hydrate ? units[int(units.length)] : int(nB + 1));
	const asyncs = [];
	for (let j = 0; j < nAD; j++) {
		asyncs.push({ expr: expr(nD, j, 2), sig: sig && r() < 0.5, gate: Array.from({ length: j }, (_, g) => g), boundary: 0, script: true });
	}
	for (let j = 0; j < nAT; j++) {
		asyncs.push({ expr: expr(nD, nAD, 2), sig: sig && r() < 0.6, gate: Array.from({ length: nAD }, (_, g) => g), boundary: place() });
	}
	const content = boundaries.map(() => []);
	for (let i = 0; i < nS; i++) content[0].push(b({ tag: { src: i } }));
	const nTags = int(4);
	for (let k = 0; k < nTags; k++) content[hydrate ? place() : int(nB + 1)].push(b({ tag: expr(nD, nAD, 1) }));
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
	const nMount = int(asyncs.length + 1);
	for (let j = 0; j < nMount; j++) inputs.push({ pick: int(3) });
	const len = 5 + int(8);
	for (let k = 0; k < len; k++) inputs.push(r() < 0.45 ? { update: writes() } : { pick: int(4) });
	for (let k = 0; k < 8; k++) inputs.push({ pick: 0 });
	return { sources: Array(nS).fill(0), deriveds, asyncs, boundaries, template, inputs };
}

function js(e) {
	if ('src' in e) return `s${e.src}`;
	if ('der' in e) return `d${e.der}`;
	if ('asy' in e) return `a${e.asy}`;
	if ('lit' in e) return String(e.lit);
	if ('add' in e) return `(${js(e.add[0])} + ${js(e.add[1])})`;
	return `(${js(e.ite[0])} ? ${js(e.ite[1])} : ${js(e.ite[2])})`;
}

/**
 * The markup of the template. `counts`: an `<i class="c">{$effect.pending()}</i>` first in the
 * root paragraph and first in the content of every boundary. `extra(j)`: further arguments of the
 * call of `q` of expression `j`.
 */
function markup(p, nodes, counts, extra, top = true) {
	return nodes
		.map((n, k) => {
			if ('raw' in n) return n.raw;
			if ('tag' in n) return `{${js(n.tag)}}`;
			if ('await' in n) return `{await q(${n.await}, ${js(p.asyncs[n.await].expr)}${extra(n.await)})}`;
			if ('el' in n) {
				const c = counts && top && k === 0 && n.el === 'p' ? '<i class="c">{$effect.pending()}</i>' : '';
				return `<${n.el}>${c}${markup(p, n.children, counts, extra, false)}</${n.el}>`;
			}
			const pending =
				(p.boundaries[n.boundary].pending ? `{#snippet pending()}<i>p${n.boundary}</i>{/snippet}` : '') +
				(p.failedSnippets ? `{#snippet failed()}<i>f${n.boundary}</i>{/snippet}` : '');
			const inner = n.children.map((x) =>
				counts && 'el' in x ? { ...x, children: [{ raw: '<i class="c">{$effect.pending()}</i>' }, ...x.children] } : x
			);
			return `<svelte:boundary>${markup(p, inner, counts, extra, false)}${pending}</svelte:boundary>`;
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

/** the script of a component of `async-full`; `q` is given by `qLines` */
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

const CONTROLLED_Q = [
	'\tconst pending = [];',
	'\tconst all = [];',
	'',
	'\tfunction q(j, request, sig) {',
	'\t\tconst key = `${j}:${request}`;',
	'\t\tconst signal = sig ? getAbortSignal() : null;',
	'\t\treturn new Promise((resolve, reject) => {',
	'\t\t\tconst call = { key, resolve, reject, signal };',
	'\t\t\tpending.push(call);',
	'\t\t\tall.push(call);',
	'\t\t});',
	'\t}'
];
const RESOLVE_API = [
	'\t\tpending,',
	'\t\tall,',
	'\t\tresolve(key, value, poison) {',
	'\t\t\tconst calls = pending.filter((p) => p.key === key);',
	'\t\t\tfor (const p of calls) {',
	'\t\t\t\tpending.splice(pending.indexOf(p), 1);',
	'\t\t\t\tif (value < 0) p.reject(new Error(String(value)));',
	'\t\t\t\telse p.resolve(p.signal?.aborted && poison !== undefined ? poison : value);',
	'\t\t\t}',
	'\t\t\treturn calls.length;',
	'\t\t}'
];

function clientComponent(p, name, { counts }) {
	const { lines, nAD } = script(p, name, "import { getAbortSignal } from 'svelte';", CONTROLLED_Q, RESOLVE_API);
	if (nAD > 0) lines.push('');
	for (let k = 0; k < nAD; k++) {
		const a = p.asyncs[k];
		lines.push(`\tlet a${k} = $derived(await q(${k}, ${js(a.expr)}${a.sig ? ', true' : ''}));`);
	}
	lines.push('</script>', '', markup(p, p.template, counts, (j) => (p.asyncs[j].sig ? ', true' : '')), '');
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
	for (let k = 0; k < nAD; k++) {
		lines.push(`\tlet a${k} = $derived(await q(${k}, ${js(p.asyncs[k].expr)}, $effect.tracking()));`);
	}
	lines.push('</script>', '', markup(p, p.template, false, () => ', $effect.tracking()'), '');
	return lines.join('\n');
}

const HEADER = (what) => `import { defineTest } from '#harness';

// Generated by tools/gen-lean-async-ext-tests.js from the extensions of the Lean model SvelteAsync
// (sec-annex-d-async-ext-tests): ${what}`;

const ACTIONS = (p, res) =>
	p.inputs.map((input, n) => {
		const o = res.steps[n];
		let action = null;
		if ('update' in input) action = { update: input.update };
		else if ('resolve' in input) action = { resolve: [`${input.resolve[0]}:${input.resolve[1]}`, input.resolve[2]] };
		else if (o.resolved) action = { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] };
		return { action, html: html(o.dom), counts: o.countsSpec, keys: o.pending.map(([j, req]) => `${j}:${req}`), sigs: o.sigs, failed: o.failed, unmerged: o.unmerged, heldBatch: o.heldBatch, held: o.held, depsDiffer: o.depsDiffer, asyncOverlap: o.asyncOverlap };
	});

/** `$effect.pending()` per boundary after every input (async.effect-pending.count) */
/**
 * The inputs compared: up to the first update made while content that shows its pending snippet,
 * or the root content before it shows, is evaluated by the model only in the real world (the model
 * commits the update at once for that content, sec-annex-d-async-full-simplifications), and up to
 * the first input after which such content is evaluated while a batch is open, or after which a
 * run of an open batch read other signals than the committed evaluation of its expression (the model
 * decides which expressions depend on a change of a batch by the dependencies of the committed
 * evaluation, the reference by those of its latest evaluation in any view; dependencies per view are
 * not modelled, sec-annex-d-async-ext-not-proved), or after which two batches that write no common
 * source have recorded outcomes of the same async expression (whether they overlap is
 * implementation-defined, sec-annex-e-async).
 */
function untilHeld(p, res) {
	const all = ACTIONS(p, res);
	const out = [];
	let prev = res.mount;
	for (const [i, s] of all.entries()) {
		if (s.action !== null && 'update' in s.action && (prev.held || prev.dom === null)) break;
		if (s.heldBatch || s.depsDiffer || s.asyncOverlap) break;
		out.push(s);
		prev = res.steps[i];
	}
	return out;
}

function pendingTest(p, res, name, spec) {
	const steps = untilHeld(p, res)
		.filter((s) => s.action !== null)
		.map(({ action, html, counts, keys, unmerged, heldBatch }) => ({ action, html, counts, keys, unmerged, heldBatch }));
	const mount = { html: html(res.mount.dom), counts: res.mount.countsSpec, keys: res.mount.pending.map(([j, req]) => `${j}:${req}`) };
	return `${HEADER('`steps` are the inputs of the model, with the DOM that the model shows after each,\n// `$effect.pending()` per boundary as the specification counts it (`pendingSpecS`) and the keys of the\n// pending evaluations, including the evaluations with the current value.')}
const steps = ${JSON.stringify(steps)};
const mount = ${JSON.stringify(mount)};

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: 'Generated from the extensions of the Lean model of asynchronous reactivity: after every input, the DOM is the one the model shows, and $effect.pending() in the root content and in every boundary that shows its content is the number of pending runs of its async expressions, counting the evaluations with the current value of a pending async derived that an expression which also depends on another change starts, until they settle',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		// The value of a source in the view of a batch is implementation-defined when the source is
		// written by a batch included in the view and by an earlier open batch that is not included
		// (sec-annex-e-async); the model takes the latest write. Once the implementation starts a run of
		// an expression that reads no async value with a request that the model does not start, or a
		// settlement settles a number of calls other than the number of pending evaluations of the
		// model with that key, the runs no longer correspond and nothing more is compared; nor once the
		// specification merges batches that the model does not (\`unmerged\`: step 3 of CommitBatch
		// for an evaluation with the current value, sec-annex-d-async-ext-simplifications), or once content
		// that shows its pending snippet is evaluated while a batch is open (\`heldBatch\`: the model
		// evaluates it only in the real world, sec-annex-d-async-full-simplifications), or after an update
		// made before the root content shows (the model commits it at once, the root content being a
		// unit, sec-annex-d-async-full-simplifications).
		let ambiguous = false;
		const direct = ${JSON.stringify(p.asyncs.map((a, j) => (readsAsync(a.expr) ? -1 : j)).filter((j) => j >= 0))};
		// the DOM without the counts, and the counts of the boundaries in document order
		const observe = () => {
			const copy = target.cloneNode(true);
			const counts = [...copy.querySelectorAll('i.c')].map((x) => Number(x.textContent));
			for (const x of copy.querySelectorAll('i.c')) x.remove();
			return { html: copy.innerHTML, counts };
		};
		// the boundaries whose count is shown, in document order, from the DOM of the model
		const order = ${JSON.stringify(countOrder(p))};
		let compared = 0;
		const check = (label, model) => {
			const now = observe();
			assert.htmlEqual(now.html, model.html, label + ': DOM');
			compared++;
			const shown = order.filter((B) => B === 0 ? model.html !== '' : visible(model.html, B));
			assert.deepEqual(now.counts, shown.map((B) => model.counts[B]), label + ': $effect.pending()');
		};
		const visible = (h, B) => h !== '' && !h.includes('<i>p' + B + '</i>') && ancestorsShown(h, B);
		const parents = ${JSON.stringify(p.boundaries.map((x) => x.parent ?? null))};
		const ancestorsShown = (h, B) => parents[B] === null || parents[B] === 0 ? true : !h.includes('<i>p' + parents[B] + '</i>') && ancestorsShown(h, parents[B]);
		await settle();
		check('mount', mount);
		let keys = mount.keys;
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			const before = [...api.pending];
			if (action.update) api.update(action.update);
			else if (api.resolve(...action.resolve) !== keys.filter((k) => k === action.resolve[0]).length) ambiguous = true;
			await settle();
			for (const call of api.pending) {
				const j = Number(call.key.split(':')[0]);
				if (!before.includes(call) && direct.includes(j) && !step.keys.includes(call.key)) ambiguous = true;
			}
			if (ambiguous || step.unmerged) break;
			check(\`step \${n}: \${JSON.stringify(action)}\`, step);
			keys = step.keys;
		}
		assert.ok(compared > 0, 'compared');
	}
});
`;
}

/** the expression reads the value of an async derived */
function readsAsync(e) {
	if ('asy' in e) return true;
	if ('add' in e) return e.add.some(readsAsync);
	if ('ite' in e) return e.ite.some(readsAsync);
	return false;
}

/** the boundaries whose count element is in the markup, in document order */
function countOrder(p) {
	const order = [];
	const walk = (nodes, top) =>
		nodes.forEach((n, k) => {
			if ('el' in n) {
				if (top && k === 0 && n.el === 'p') order.push(0);
				walk(n.children, false);
			} else if ('boundary' in n) {
				for (const x of n.children) {
					if ('el' in x) {
						order.push(n.boundary);
						walk(x.children, false);
					} else if ('boundary' in x) walk([x], false);
				}
			}
		});
	walk(p.template, true);
	return order;
}

/** hydration with promises of the client that the test settles (async.hydrate.resolved, async.hydrate.pending) */
function hydrateTest(p, res, name) {
	const spec = ['async.hydrate.resolved', 'async.ssr.await-render'];
	if (p.boundaries.some((x, B) => B > 0 && x.pending)) spec.push('async.hydrate.pending', 'async.ssr.pending');
	const seq = res.hydration.map((h) => ({ resolved: h.resolved ? `${h.resolved[0]}:${h.resolved[1]}` : null, html: html(h.dom) }));
	return `${HEADER('`ssrHtml` is the server output of the model and `docs` the documents of a\n// hydration in which the promises of the client settle one by one (`dom`, ext_hydrate_dom).')}
const docs = ${JSON.stringify(seq)};
const answer = (j, request) => 1000 * (j + 1) + request;

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: 'Generated from the extensions of the Lean model of asynchronous reactivity: while the promises of the client are pending, hydration keeps showing the server output, the root content is not replaced, and each boundary whose server output is its pending snippet shows its content once its own async work has settled, with the values of the server',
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
		}
		assert.equal(target.querySelector('p'), p, 'the server-rendered root content is kept');
	}
});
`;
}

/** abort signals: the outcome of an aborted evaluation is never shown (async.abort.discard-outcome) */
function abortTest(p, res, name) {
	const steps = ACTIONS(p, res)
		.filter((s) => s.action !== null)
		.map((s) => ({ action: s.action, sigs: s.sigs, unmerged: s.unmerged || s.asyncOverlap || s.depsDiffer }));
	return `${HEADER('`steps` are the inputs of the model with, after each, every evaluation that requested a\n// signal as [expression, request, aborted] (`sigs`), and `final` the DOM it shows once every promise\n// has settled.')}
const steps = ${JSON.stringify(steps)};
const mountSigs = ${JSON.stringify(res.mount.sigs)};
const final = ${JSON.stringify(html(res.steps.at(-1).dom))};
const answer = (j, request) => 1000 * (j + 1) + request;

export default defineTest({
	spec: ['async.abort.discard-outcome', 'async.abort.rerun', 'async.batch.commit'],
	description: 'Generated from the extensions of the Lean model of asynchronous reactivity: after every input, the signal of every evaluation is aborted exactly when the model has aborted it (when the evaluation that replaces it starts); a promise whose abort signal has been aborted is settled with a value that no evaluation computes, and that value is never shown; once every promise has settled, the DOM shows the final state of the model',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		let poison = -1;
		const poisons = [];
		const resolve = (key, value) => {
			poisons.push(--poison);
			api.resolve(key, value, poison);
		};
		const check = (label) => {
			for (const x of poisons) assert.ok(!target.textContent.includes(String(x)), label + ': the outcome ' + x + ' of an aborted evaluation is shown');
		};
		// Evaluations are identified by their keys: a key is compared when the implementation has made
		// as many calls with it as the model has evaluations with it, the model's evaluations with it
		// are all aborted or all not aborted, and the unit of the expression shows its content (the
		// model evaluates content that shows its pending snippet only in the real world,
		// sec-annex-d-async-full-simplifications).
		let comparedSigs = 0;
		const checkSigs = (label, sigs) => {
			const model = new Map();
			for (const [j, request, aborted, shown] of sigs) {
				const e = model.get(j + ':' + request) ?? { n: 0, aborted: 0, held: false };
				e.n++;
				if (aborted) e.aborted++;
				if (!shown) e.held = true;
				model.set(j + ':' + request, e);
			}
			for (const [key, e] of model) {
				const calls = api.all.filter((c) => c.signal && c.key === key);
				if (e.held || calls.length !== e.n || (e.aborted !== 0 && e.aborted !== e.n)) continue;
				for (const c of calls) assert.equal(c.signal.aborted, e.aborted !== 0, label + ': signal of ' + key + ' aborted');
				comparedSigs++;
			}
		};
		// Once the specification merges batches that the model does not (step 3 of CommitBatch for an
		// evaluation with the current value, sec-annex-d-async-ext-simplifications), once two batches
		// that write no common source have recorded outcomes of the same async expression (whether they
		// overlap is implementation-defined, sec-annex-e-async), or once a run read other signals than
		// the committed evaluation (dependencies per view are not modelled), the signals are no longer
		// compared (\`unmerged\`).
		let unmerged = false;
		await settle();
		checkSigs('mount', mountSigs);
		for (const [n, { action, sigs, unmerged: u }] of steps.entries()) {
			if (action.update) api.update(action.update);
			else resolve(...action.resolve);
			await settle();
			check(\`step \${n}: \${JSON.stringify(action)}\`);
			unmerged ||= u;
			if (!unmerged) checkSigs(\`step \${n}: \${JSON.stringify(action)}\`, sigs);
		}
		for (let k = 0; k < 500 && api.pending.length > 0; k++) {
			const key = api.pending[0].key;
			const [j, request] = key.split(':').map(Number);
			resolve(key, answer(j, request));
			await settle();
			check(\`settle \${key}\`);
		}
		assert.equal(api.pending.length, 0, 'settled');
		assert.htmlEqual(target.innerHTML, final, 'final state');
	}
});
`;
}

/** rejections and failed boundaries (async.error.boundary) */
function rejectTest(p, res, name) {
	const all = untilHeld(p, res).filter((s) => s.action !== null);
	// up to and including the first input after which a boundary is failed: the machine keeps
	// evaluating the content of a failed boundary, which the implementation destroys
	const k = all.findIndex((s) => s.failed.length > 0);
	const steps = (k < 0 ? all : all.slice(0, k + 1)).map(({ action, html, failed }) => ({ action, html, failed }));
	const parents = p.boundaries.map((x) => x.parent ?? null);
	const inFailed = (B, failed) => parents[B] !== null && parents[B] !== 0 && (failed.includes(parents[B]) || inFailed(parents[B], failed));
	for (const s of steps) s.shownFailed = s.failed.filter((B) => !inFailed(B, s.failed)).sort();
	return `${HEADER('`steps` are the inputs of the model (a negative outcome is a rejection), with the DOM\n// that the model shows after each and its failed boundaries (`failed`), up to the first failure.')}
const steps = ${JSON.stringify(steps)};
const mount = ${JSON.stringify(html(res.mount.dom))};

export default defineTest({
	spec: ['async.error.boundary', 'async.batch.wait'],
	description: 'Generated from the extensions of the Lean model of asynchronous reactivity: a boundary shows its failed snippet when a rejection of one of its async expressions is committed, with the batch or the content of its unit, and not when the promise rejects; until then the DOM is the one the model shows',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		const failedShown = () => [...target.querySelectorAll('i')].map((x) => x.textContent).filter((t) => /^f\\d+$/.test(t)).map((t) => Number(t.slice(1))).sort();
		await settle();
		assert.htmlEqual(target.innerHTML, mount, 'mount');
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			if (action.update) api.update(action.update);
			else api.resolve(...action.resolve);
			await settle();
			const label = \`step \${n}: \${JSON.stringify(action)}\`;
			assert.deepEqual(failedShown(), step.shownFailed, label + ': failed boundaries');
			if (step.failed.length === 0) assert.htmlEqual(target.innerHTML, step.html, label + ': DOM');
		}
	}
});
`;
}

/** a random evaluation (`EProg`) that calls `getAbortSignal()`, awaits and calls async functions */
function genEProg(r, depth, own) {
	const x = r();
	if (depth <= 0 || x < 0.2) return { ret: 1 + Math.floor(r() * 9) };
	if (x < 0.45) return { sig: genEProg(r, depth - 1, own) };
	if (x < 0.75) return { await: genEProg(r, depth - 1, own) };
	return { call: [genEProg(r, depth - 1, false), genEProg(r, depth - 1, own)] };
}

/** the expression of an evaluation, and the async functions it calls */
function jsEProg(e, fns) {
	if ('ret' in e) return String(e.ret);
	if ('sig' in e) return `(sig(), ${jsEProg(e.sig, fns)})`;
	if ('await' in e) return `(await tick0(), ${jsEProg(e.await, fns)})`;
	const name = `f${fns.length}`;
	fns.push(null);
	fns[Number(name.slice(1))] = `\tasync function ${name}() {\n${bodyEProg(e.call[0], fns)}\n\t}`;
	return `(await ${name}(), ${jsEProg(e.call[1], fns)})`;
}

function bodyEProg(e, fns) {
	if ('ret' in e) return `\t\treturn ${e.ret};`;
	if ('sig' in e) return `\t\tsig();\n${bodyEProg(e.sig, fns)}`;
	if ('await' in e) return `\t\tawait tick0();\n${bodyEProg(e.await, fns)}`;
	const name = `f${fns.length}`;
	fns.push(null);
	fns[Number(name.slice(1))] = `\tasync function ${name}() {\n${bodyEProg(e.call[0], fns)}\n\t}`;
	return `\t\tawait ${name}();\n${bodyEProg(e.call[1], fns)}`;
}

function signalComponent(progs) {
	const fns = [];
	const exprs = progs.map((e) => jsEProg(e, fns));
	const lines = ['<script>', "\timport { getAbortSignal } from 'svelte';", '', '\tconst tick0 = () => Promise.resolve(0);', '\tconst sig = () => getAbortSignal();', ...fns, '</script>', ''];
	for (const e of exprs) lines.push(`<svelte:boundary><p>{${e}}</p>{#snippet failed(e)}<i>{(/get_abort_signal_\\w+/.exec(e.message) ?? [e.message])[0]}</i>{/snippet}</svelte:boundary>`);
	return lines.join('\n') + '\n';
}

function signalTest(progs, results) {
	const expected = results.map((r) => ('error' in r ? `<i>${r.error}</i>` : `<p>${r.value}</p>`)).join('');
	return `${HEADER('`expected` is the model\'s result of each evaluation (`EProg.eval`): its value, or the\n// error code of getAbortSignal(), which the failed snippet of its boundary shows.')}

export default defineTest({
	spec: ['async.abort.after-await', 'async.abort.outside-reaction', 'async.error.boundary'],
	description: 'Generated from the extensions of the Lean model of asynchronous reactivity: getAbortSignal() returns the signal before the first await of an expression, throws get_abort_signal_after_await after an await of the expression, and throws get_abort_signal_outside_reaction in an async function called by the expression once that function has resumed after an await of its own; the error is handled by the boundary like any other error of the expression',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		for (let k = 0; k < 20; k++) await tick();
		assert.htmlEqual(target.innerHTML, ${JSON.stringify(expected)});
	}
});
`;
}

/** $state.eager on the base model (state.eager.pending, async.eager.fork) */
function eagerComponent(p, name) {
	const lines = ['<script>', "\timport { fork } from 'svelte';", ''];
	p.sources.forEach((v, i) => lines.push(`\tlet s${i} = $state(${v});`));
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
	const parts = p.nodes.map((n) => ('src' in n ? `{s${n.src}}` : `{await q(${n.async}, ${jsBase(p.asyncs[n.async])})}`));
	lines.push(`<p>${parts.join(' ')}</p>`);
	lines.push(`<ul>${p.sources.map((_, i) => `<li>{$state.eager(s${i})}</li>`).join('')}</ul>`, '');
	return lines.join('\n');
}

function jsBase(e) {
	if ('src' in e) return `s${e.src}`;
	if ('lit' in e) return String(e.lit);
	if ('add' in e) return `(${jsBase(e.add[0])} + ${jsBase(e.add[1])})`;
	return `(${jsBase(e.ite[0])} ? ${jsBase(e.ite[1])} : ${jsBase(e.ite[2])})`;
}

function eagerTest(p, res, name, spec) {
	const show = (o) => (o.dom === null ? '' : `<p>${o.dom.map((v) => (v === null ? '' : String(v))).join(' ')}</p>`);
	const steps = p.inputs.map((input, n) => {
		const o = res.steps[n];
		let action;
		if ('update' in input) action = { update: input.update };
		else if ('fork' in input) action = { fork: [n + 1, input.fork] };
		else if ('commit' in input) action = { commit: input.commit };
		else if ('discard' in input) action = { discard: input.discard };
		else action = { resolve: [`${input.resolve[0]}:${input.resolve[1]}`, input.resolve[2]] };
		return { action, p: show(o), eager: o.eager };
	});
	return `${HEADER('`steps` are the inputs of the model, with the paragraph it shows after each\n// and the values that `$state.eager` reads (`eagerSrc`).')}
const steps = ${JSON.stringify(steps)};

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: 'Generated from the extensions of the Lean model of asynchronous reactivity: $state.eager shows the latest value written to each source as soon as the batch is flushed, while the rest of the batch waits for its async work, and does not show the writes of a fork before it is committed',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		await settle();
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			if (action.update) api.update(action.update);
			else if (action.fork) api.fork(...action.fork);
			else if (action.commit) api.commit(action.commit);
			else if (action.discard) api.discard(action.discard);
			else api.resolve(...action.resolve);
			await settle();
			const label = \`step \${n}: \${JSON.stringify(action)}\`;
			const p = target.querySelector('p');
			assert.htmlEqual(p === null ? '' : p.outerHTML, step.p, label + ': the paragraph');
			const eager = [...target.querySelectorAll('li')].map((x) => Number(x.textContent));
			if (p !== null) assert.deepEqual(eager, step.eager, label + ': $state.eager');
		}
	}
});
`;
}

// ---------------------------------------------------------------------------------------------
// programs

const norm = (p) => ({
	...p,
	asyncs: p.asyncs.map((a) => ({ expr: a.expr, sig: a.sig ?? false, gate: a.gate ?? [], boundary: a.boundary ?? 0, script: a.script ?? false }))
});

/** scenarios of `$effect.pending()` (sec-annex-d-async-ext-pending) */
const pendingScenarios = [
	{
		// an await expression in a boundary that reads an async derived of the script: when the
		// derived is evaluated again, the expression that also reads the changed source is evaluated
		// at once with the current value of the derived (counted), the other one only once the
		// derived has settled
		id: 'pending-scenario-blocked',
		spec: ['async.effect-pending.count', 'async.effect-pending.root', 'sec-createasyncexpression'],
		p: {
			sources: [0, 0], deriveds: [],
			asyncs: [{ expr: { src: 0 }, script: true }, { expr: { add: [{ asy: 0 }, { src: 1 }] }, gate: [0], boundary: 1 },
				{ expr: { add: [{ asy: 0 }, { src: 0 }] }, gate: [0], boundary: 1 }],
			boundaries: [{}, { parent: 0, pending: false }],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ tag: { src: 1 } }), b({ tag: { asy: 0 } })] },
				{ boundary: 1, children: [{ el: 'div', children: [b({ await: 1 }), b({ await: 2 })] }] }],
			inputs: [{ resolve: [0, 0, 100] }, { resolve: [1, 100, 1] }, { resolve: [2, 100, 7] }, { update: [[0, 1]] },
				{ resolve: [0, 1, 200] }, { resolve: [2, 201, 10] }, { resolve: [1, 200, 9] }]
		}
	},
	{
		// the same, with an update of the other source while the derived is pending: an independent
		// batch evaluates the first expression with the committed value of the derived
		id: 'pending-scenario-independent',
		spec: ['async.effect-pending.count', 'sec-createasyncexpression'],
		p: {
			sources: [0, 0], deriveds: [],
			asyncs: [{ expr: { src: 0 }, script: true }, { expr: { add: [{ asy: 0 }, { src: 1 }] }, gate: [0], boundary: 1 }],
			boundaries: [{}, { parent: 0, pending: false }],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ tag: { src: 1 } }), b({ tag: { asy: 0 } })] },
				{ boundary: 1, children: [{ el: 'div', children: [b({ await: 1 })] }] }],
			inputs: [{ resolve: [0, 0, 100] }, { resolve: [1, 100, 1] }, { update: [[0, 1]] }, { update: [[1, 5]] },
				{ resolve: [0, 1, 200] }, { resolve: [1, 105, 2] }, { resolve: [1, 205, 3] }]
		}
	}
];

/** scenarios of `$state.eager` on the base model (sec-annex-d-async-ext-eager) */
const slow = { sources: [0], deriveds: [], asyncs: [{ src: 0 }], nodes: [{ src: 0 }, { async: 0 }] };
const a0 = (req) => answer(0, req);
const eagerScenarios = [
	{
		id: 'eager-scenario-pending',
		spec: ['state.eager.pending', 'async.batch.wait'],
		p: { ...slow, inputs: [{ resolve: [0, 0, a0(0)] }, { update: [[0, 1]] }, { update: [[0, 2]] }, { resolve: [0, 1, a0(1)] }, { resolve: [0, 2, a0(2)] }] }
	},
	{
		id: 'eager-scenario-fork',
		spec: ['async.eager.fork', 'state.eager.pending', 'async.fork.speculative'],
		p: { ...slow, inputs: [{ resolve: [0, 0, a0(0)] }, { fork: [[0, 5]] }, { resolve: [0, 5, a0(5)] }, { update: [[0, 1]] }, { commit: 2 }, { resolve: [0, 1, a0(1)] }] }
	},
	{
		id: 'eager-scenario-fork-discard',
		spec: ['async.eager.fork', 'async.fork.discard'],
		p: { ...slow, inputs: [{ resolve: [0, 0, a0(0)] }, { fork: [[0, 5]] }, { discard: 2 }, { update: [[0, 1]] }, { resolve: [0, 1, a0(1)] }] }
	}
];

const r = rng(seed);
const pad = (k) => String(k).padStart(3, '0');
const sd = String(seed).padStart(2, '0');
const pendingGen = Array.from({ length: count }, (_, k) => ({ id: `pending-${sd}-${pad(k)}`, p: gen(r, { sig: false }) }));
const hydrateGen = Array.from({ length: count }, (_, k) => ({ id: `hydrate-${sd}-${pad(k)}`, p: gen(r, { sig: false, hydrate: true }) }));
const abortGen = Array.from({ length: count }, (_, k) => ({ id: `abort-${sd}-${pad(k)}`, p: gen(r, { sig: true }) }));
// rejections: every async expression is in a boundary with a `pending` snippet (no async work in the
// root, whose errors no boundary handles), every boundary has a `failed` snippet, and some settlements
// are rejections
const rejectGen = Array.from({ length: count }, (_, k) => {
	const p = gen(r, { sig: false, hydrate: true });
	p.failedSnippets = true;
	p.inputs = p.inputs.map((i) => ('pick' in i && r() < 0.2 ? { reject: i.pick } : i));
	return { id: `reject-${sd}-${pad(k)}`, p };
});

const fullEntries = [...pendingScenarios.map((x) => ({ ...x, p: norm(x.p) })), ...pendingGen, ...hydrateGen, ...abortGen, ...rejectGen];
const programs = fullEntries.map((e) => e.p);
let results = runModel('async-ext', programs);
for (let round = 0; round < 20; round++) {
	const open = programs.filter((p, k) => results[k].steps.at(-1).pending.length > 0 && !fullEntries[k].id.includes('scenario'));
	if (open.length === 0) break;
	for (const p of open) for (let k = 0; k < 8; k++) p.inputs.push({ pick: 0 });
	results = runModel('async-ext', programs);
}
for (const [k, res] of results.entries()) {
	if (res.steps.at(-1).pending.length > 0) throw new Error(`program ${fullEntries[k].id} does not settle`);
}
const eagerResults = runModel('async-eager', eagerScenarios.map((x) => x.p));
const signalGen = Array.from({ length: Math.max(1, Math.round(count / 2)) }, (_, k) => ({
	id: `signal-${sd}-${pad(k)}`,
	progs: Array.from({ length: 4 }, () => genEProg(r, 4, true))
}));
const signalResults = signalGen.map((x) => runModel('async-signal', x.progs));

if (clean && fs.existsSync(out)) {
	for (const d of fs.readdirSync(out)) fs.rmSync(path.join(out, d), { recursive: true });
}
fs.mkdirSync(out, { recursive: true });
const write = (id, main, test, program) => {
	const dir = path.join(out, id);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), main);
	fs.writeFileSync(path.join(dir, 'test.js'), test);
	fs.writeFileSync(path.join(dir, 'program.json'), JSON.stringify(program) + '\n');
};
let n = 0;
fullEntries.forEach(({ id, p, spec }, k) => {
	const name = `__formal_async_ext_${id.replace(/-/g, '_')}`;
	const res = results[k];
	if (id.startsWith('pending-')) {
		write(id, clientComponent(p, name, { counts: true }), pendingTest(p, res, name, spec ?? ['async.effect-pending.count', 'async.effect-pending.root']), p);
	} else if (id.startsWith('hydrate-')) {
		write(id, hydrateComponent(p, name), hydrateTest(p, res, name), p);
	} else if (id.startsWith('reject-')) {
		write(id, clientComponent(p, name, { counts: false }), rejectTest(p, res, name), p);
	} else {
		write(id, clientComponent(p, name, { counts: false }), abortTest(p, res, name), p);
	}
	n++;
});
signalGen.forEach(({ id, progs }, k) => {
	write(id, signalComponent(progs), signalTest(progs, signalResults[k]), progs);
	n++;
});
eagerScenarios.forEach(({ id, p, spec }, k) => {
	const name = `__formal_async_ext_${id.replace(/-/g, '_')}`;
	write(id, eagerComponent(p, name), eagerTest(p, eagerResults[k], name, spec), p);
	n++;
});
console.log(`wrote ${n} tests to ${path.relative(root, out)}`);
