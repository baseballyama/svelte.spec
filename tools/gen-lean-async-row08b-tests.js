#!/usr/bin/env node
// Generates conformance tests from the row-08 models of the Lean model of asynchronous reactivity
// that take the failed boundaries from the nesting of the template and abort the signals of
// destroyed content (SvelteAsync, files Row08Nest.lean and Row08Destroy.lean;
// spec/93-annex-d-formal/09-async.md, sec-annex-d-async-row08-nest and
// sec-annex-d-async-row08-destroy).
//
//   node tools/gen-lean-async-row08b-tests.js [--count 12] [--seed 1] [--out DIR]
//
// The models run through `svelte-model async-row08b` (or the front end
// `tools/lean-async-row08b-run.lean`, through `lake env lean --run`, used here so that the executable
// is never older than the sources). Components are those of tools/gen-lean-async-row08-tests.js mode
// `fail`: `$state` sources, `$derived` deriveds, nested `<svelte:boundary>` blocks, some with a
// `pending` snippet, each with a `failed` snippet, with only an `onerror` handler, or with neither
// (it then does not handle errors, svelte-boundary.able, and its errors go to the next enclosing
// boundary that handles them, svelte-boundary.no-handler), and await expressions whose promises the
// test settles or rejects. Two kinds of tests:
//
// - `nest-*`: the machine with failed boundaries whose parameters come from the template (`nestFP`):
//   templates with two to five nested boundaries and await expressions inside further elements.
//   After every input, the DOM is the model's (`domZ`, where a failed boundary with only `onerror`
//   shows nothing, svelte-boundary.onerror-only) and the boundaries that show their `failed`
//   snippet are the model's. The generator checks, for every observation, that the template places
//   every boundary under its parent (`nestOk`) and that the await expressions and `failed` snippets
//   shown are the visible marks of the template (`marksOk`, `row08_nest_dom`).
// - `destroy-*`: the same machine with the world of signals (Row08Destroy.lean): the await
//   expressions call `getAbortSignal()`, and user code makes `AbortSignal.any([signal])` for each.
//   After every input, the signal of every evaluation and that dependent signal are aborted exactly
//   when the model aborts them: when the evaluation is replaced (async.abort.rerun) and when its
//   expression is inside a failed boundary (async.abort.destroy), with an `Error` reason
//   (async.abort.reason); no other evaluation requests a signal; the DOM is the model's.
//
// At the end of both kinds, the test settles the promises of the runs of destroyed expressions that
// the model had started and that the test never settled, alternately fulfilling and rejecting them,
// and checks that nothing changes (async.expr.destroyed, `row08_fail_obsolete`).
//
// The inputs compared stop before an input after which the root has failed in the model (`uncaught`:
// the rejection is thrown out of the flush, async.error.no-boundary, which the model does not
// follow), at a rejection of content that does not show yet, at the flags of
// `async-ext` that the model leaves to the implementation, as in tools/gen-lean-async-row08-tests.js,
// and at an update made while a run of an open batch read a synchronous derived with a value other
// than its committed value (`sharedDer`): whether the new batch evaluates again the expressions that
// read the derived is implementation-defined (sec-annex-e-async), and at an input without a commit
// after which a run of a batch that stays open read a value that a merge changed in its view
// (`mergeView`): when the batch evaluates again is not specified (sec-annex-d-async-row08b-findings).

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
const count = Number(opt('count', 12));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-async-row08b')));

function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

let built = false;
function runModel(front, programs) {
	if (!built) {
		execFileSync('lake', ['build', 'SvelteAsync.Row08bExe'], { cwd: lean, stdio: ['ignore', 'ignore', 'inherit'] });
		built = true;
	}
	const res = execFileSync('lake', ['env', 'lean', '--run', `../../tools/${front}`], {
		cwd: lean,
		input: JSON.stringify(programs),
		encoding: 'utf8',
		maxBuffer: 1 << 28
	});
	const json = JSON.parse(res);
	if (json.error) throw new Error(json.error);
	return json;
}

const b = (node) => ({ el: 'b', children: [node] });

/** a random program of `async-full` (as in tools/gen-lean-async-ext-tests.js) */
function gen(r, { sig, rootFree = false, cond = true, deep = false }) {
	const int = (n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const nD = int(3);
	const nAD = rootFree ? 0 : 1 + int(2);
	const nB = deep ? 2 + int(4) : rootFree ? 1 + int(3) : int(3);
	const nAT = 1 + int(3);
	const expr = (maxDer, maxAsy, depth) => {
		const leaf = () => {
			const x = r();
			if (maxAsy > 0 && x < 0.35) return { asy: int(maxAsy) };
			if (maxDer > 0 && x < 0.55) return { der: int(maxDer) };
			return { src: int(nS) };
		};
		if (depth <= 0) return leaf();
		const k = r();
		if (k < 0.4) return leaf();
		if (k < 0.8 || !cond) return { add: [expr(maxDer, maxAsy, depth - 1), expr(maxDer, maxAsy, depth - 1)] };
		if (k < 0.9) return { add: [expr(maxDer, maxAsy, depth - 1), { lit: 1 + int(5) }] };
		return { ite: [expr(maxDer, maxAsy, depth - 1), expr(maxDer, maxAsy, depth - 1), expr(maxDer, maxAsy, depth - 1)] };
	};
	const deriveds = Array.from({ length: nD }, (_, k) => expr(k, 0, 2));
	const boundaries = [{}];
	for (let B = 1; B <= nB; B++) {
		const parent = int(B);
		const pending = (rootFree && B === 1) || r() < (rootFree ? 0.6 : 0);
		// a `failed` snippet, only `onerror`, or neither (svelte-boundary.able)
		const x = r();
		const kind = x < 0.6 ? 'failed' : x < 0.8 ? 'onerror' : 'none';
		boundaries.push({ parent, pending, kind, handles: kind !== 'none' });
	}
	const unit = (B) => (B === 0 || boundaries[B].pending ? B : unit(boundaries[B].parent));
	const units = Array.from({ length: nB }, (_, k) => k + 1).filter((B) => unit(B) !== 0);
	const place = () => (rootFree ? units[int(units.length)] : int(nB + 1));
	const asyncs = [];
	for (let j = 0; j < nAD; j++) {
		asyncs.push({ expr: expr(nD, j, 2), sig: sig && r() < 0.4, gate: Array.from({ length: j }, (_, g) => g), boundary: 0, script: true });
	}
	for (let j = 0; j < nAT; j++) {
		const e = expr(nD, nAD, 2);
		const ex = nAD > 0 && sig && r() < 0.7 ? { add: [e, { asy: int(nAD) }] } : e;
		asyncs.push({ expr: ex, sig: sig && r() < 0.8, gate: Array.from({ length: nAD }, (_, g) => g), boundary: place() });
	}
	const content = boundaries.map(() => []);
	for (let i = 0; i < nS; i++) content[0].push(b({ tag: { src: i } }));
	const nTags = int(3);
	for (let k = 0; k < nTags; k++) content[rootFree ? place() : int(nB + 1)].push(b({ tag: expr(nD, nAD, 1) }));
	asyncs.forEach((a, j) => {
		// with `deep`, some await expressions are inside a further element of their boundary
		if (j >= nAD) content[a.boundary].push(deep && r() < 0.4 ? { el: 'span', children: [b({ await: j })] } : b({ await: j }));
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
	for (let j = 0; j < asyncs.length + 2; j++) inputs.push({ pick: 0 });
	const len = 5 + int(8);
	for (let k = 0; k < len; k++) inputs.push(r() < 0.5 ? { update: writes() } : { pick: int(4) });
	for (let k = 0; k < 10; k++) inputs.push({ pick: 0 });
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

function markup(p, nodes) {
	return nodes
		.map((n) => {
			if ('tag' in n) return `{${js(n.tag)}}`;
			if ('await' in n) return `{await q(${n.await}, ${js(p.asyncs[n.await].expr)}${p.asyncs[n.await].sig ? ', true' : ''})}`;
			if ('el' in n) return `<${n.el}>${markup(p, n.children)}</${n.el}>`;
			const kind = p.boundaries[n.boundary].kind;
			const snippets =
				(p.boundaries[n.boundary].pending ? `{#snippet pending()}<i>p${n.boundary}</i>{/snippet}` : '') +
				(kind === 'failed' ? `{#snippet failed()}<i>f${n.boundary}</i>{/snippet}` : '');
			const attrs = kind === 'onerror' ? ' onerror={() => {}}' : '';
			return `<svelte:boundary${attrs}>${markup(p, n.children)}${snippets}</svelte:boundary>`;
		})
		.join('');
}

/** the HTML of the model's DOM tokens (`fail:B`: boundary B shows its `failed` snippet, or nothing
 * when it has only `onerror`, from `domZ`) */
function html(p, dom) {
	if (dom === null) return '';
	let i = 0;
	const walk = (nodes) => {
		let s = '';
		for (const n of nodes) {
			if ('tag' in n || 'await' in n) s += dom[i++].slice(2);
			else if ('el' in n) {
				i++;
				s += `<${n.el}>${walk(n.children)}</${n.el}>`;
				i++;
			} else if (dom[i] === `fail:${n.boundary}`) {
				i++;
				if (p.boundaries[n.boundary].kind === 'failed') s += `<i>f${n.boundary}</i>`;
			} else if (dom[i] === `pend:${n.boundary}`) {
				i++;
				s += `<i>p${n.boundary}</i>`;
			} else {
				s += walk(n.children);
			}
		}
		return s;
	};
	const s = walk(p.template);
	if (i !== dom.length) throw new Error('DOM tokens do not match the template');
	return s;
}

const Q_LINES = (anyCombos) => [
	'\tconst pending = [];',
	'\tconst all = [];',
	'',
	'\tfunction q(j, request, sig) {',
	'\t\tconst key = `${j}:${request}`;',
	'\t\tconst signal = sig ? getAbortSignal() : null;',
	...(anyCombos
		? [
				'\t\t// signals that user code makes from the signal of the evaluation (Row08Dom.lean)',
				'\t\tconst user = sig ? new AbortController() : null;',
				'\t\tconst dep = sig ? AbortSignal.any([signal]) : null;',
				'\t\tconst mix = sig ? AbortSignal.any([signal, user.signal]) : null;'
			]
		: []),
	'\t\treturn new Promise((resolve, reject) => {',
	`\t\t\tconst call = { key, resolve, reject, signal${anyCombos ? ', user, dep, mix' : ''} };`,
	'\t\t\tpending.push(call);',
	'\t\t\tall.push(call);',
	'\t\t});',
	'\t}'
];

function component(p, name, { anyCombos = false } = {}) {
	const nAD = p.asyncs.filter((a) => a.script).length;
	const lines = ['<script>', "\timport { getAbortSignal } from 'svelte';", ''];
	p.sources.forEach((v, i) => lines.push(`\tlet s${i} = $state(${v});`));
	p.deriveds.forEach((e, k) => lines.push(`\tlet d${k} = $derived(${js(e)});`));
	lines.push('', ...Q_LINES(anyCombos), '');
	lines.push(
		`\tglobalThis.${name} = {`,
		'\t\tupdate(writes) {',
		'\t\t\tfor (const [i, v] of writes) {',
		...p.sources.map((_, i) => `\t\t\t\t${i ? 'else ' : ''}if (i === ${i}) s${i} = v;`),
		'\t\t\t}',
		'\t\t},',
		'\t\tpending,',
		'\t\tall,',
		'\t\tresolve(key, value) {',
		'\t\t\tconst calls = pending.filter((p) => p.key === key);',
		'\t\t\tfor (const p of calls) {',
		'\t\t\t\tpending.splice(pending.indexOf(p), 1);',
		'\t\t\t\tif (value < 0) p.reject(new Error(String(value)));',
		'\t\t\t\telse p.resolve(value);',
		'\t\t\t}',
		'\t\t\treturn calls.length;',
		'\t\t}',
		'\t};'
	);
	if (nAD > 0) lines.push('');
	for (let k = 0; k < nAD; k++) {
		const a = p.asyncs[k];
		lines.push(`\tlet a${k} = $derived(await q(${k}, ${js(a.expr)}${a.sig ? ', true' : ''}));`);
	}
	lines.push('</script>', '', markup(p, p.template), '');
	return lines.join('\n');
}

const HEADER = (what) => `import { defineTest } from '#harness';

// Generated by tools/gen-lean-async-row08b-tests.js from the row-08 models of the Lean model
// SvelteAsync (sec-annex-d-async-row08-nest, sec-annex-d-async-row08-destroy): ${what}`;

/** the actions of the inputs, with the observation after each */
const actions = (p, res) =>
	p.inputs.map((input, n) => {
		const o = res.steps[n];
		let action = null;
		if ('update' in input) action = { update: input.update };
		else if ('resolve' in input) action = { resolve: [`${input.resolve[0]}:${input.resolve[1]}`, input.resolve[2]] };
		else if (o.resolved) action = { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] };
		return { action, o };
	});


function failSteps(p, res, id) {
	const steps = [];
	if (!res.nestOk) throw new Error(`${id}: the template does not place a boundary under its parent`);
	const check = (o) => {
		if (!o.ok) throw new Error(`${id}: destroyed work left, against row08_fail_withdrawn`);
		if (o.marksOk === false) throw new Error(`${id}: marks shown are not the visible marks, against row08_nest_dom`);
	};
	check(res.mount);
	if (res.mount.uncaught) return null;
	let prev = res.mount;
	for (const { action, o } of actions(p, res)) {
		check(o);
		// the root has failed: the rejection is thrown out of the flush (async.error.no-boundary)
		if (o.uncaught) break;
		// an update while a run of an open batch read a derived with a value other than its committed
		// value (sec-annex-e-async)
		if (action !== null && 'update' in action && prev.sharedDer) break;
		prev = o;
		if (o.resolved && o.resolved[2] < -1000000000) break;
		// a merge into a batch included in the view of a batch that stays open: when that batch
		// evaluates its expressions again is not specified (sec-annex-d-async-row08b-findings)
		if (o.heldBatch || o.asyncOverlap || o.asyncOverlapPre || o.superseded || o.depsDiffer || o.mergeView) break;
		if (action !== null) {
			const h = html(p, o.dom);
			const step = { action, html: h, failed: [...h.matchAll(/<i>f(\d+)<\/i>/g)].map((m) => Number(m[1])).sort() };
			if (o.sigs) step.sigs = o.sigs;
			Object.defineProperty(step, 'o', { value: o, enumerable: false });
			steps.push(step);
		}
	}
	return steps;
}

/** the keys of runs of destroyed expressions that the model started and the test never settled */
function destroyedPending(p, res, steps) {
	const open = new Set();
	const add = (o) => {
		for (const [j, req] of o.pending) open.add(`${j}:${req}`);
	};
	add(res.mount);
	for (const step of steps) {
		if (step.action.resolve) open.delete(step.action.resolve[0]);
		add(step.o);
	}
	const last = steps.length > 0 ? steps[steps.length - 1].o : res.mount;
	return [...open].filter((k) => last.destroyed.includes(Number(k.split(':')[0])));
}

/** the requirements on boundaries that a test exercises: the kinds of the failed boundaries, and an
 * error that a boundary without handler passed to an enclosing boundary (a boundary fails at a step
 * after the rejection of an expression whose nearest boundary does not handle errors and whose
 * innermost handler it is) */
function boundarySpec(p, res, steps) {
	const ids = new Set();
	const handler = (C) => (C === 0 || p.boundaries[C].handles ? C : handler(p.boundaries[C].parent));
	const rejected = new Set();
	let prev = res.mount.failed;
	for (const step of steps) {
		if (step.action.resolve && step.action.resolve[1] < 0) rejected.add(Number(step.action.resolve[0].split(':')[0]));
		for (const B of step.o.failed) {
			ids.add('svelte-boundary.remove-content');
			ids.add(p.boundaries[B].kind === 'failed' ? 'svelte-boundary.failed' : 'svelte-boundary.onerror-only');
			if (prev.includes(B)) continue;
			for (const j of rejected) {
				const C = p.asyncs[j].boundary;
				if (C !== B && handler(C) === B) for (const id of ['svelte-boundary.no-handler', 'svelte-boundary.able', 'svelte-boundary.nested']) ids.add(id);
			}
		}
		prev = step.o.failed;
	}
	return [...ids].sort();
}

const END_TEST = `
		// the runs of expressions inside a failed boundary that are still pending: their outcomes change
		// nothing (async.expr.destroyed)
		const last = steps.length > 0 ? steps[steps.length - 1] : { html: mount, failed: mountFailed };
		const keys = [...new Set(api.pending.map((c) => c.key))].filter((key) => destroyed.includes(Number(key.split(':')[0])));
		if (destroyedKeys.length > 0) assert.ok(keys.length > 0, 'a run of an expression inside a failed boundary is pending');
		for (const [k, key] of keys.entries()) {
			api.resolve(key, k % 2 ? -7 : 7);
			await settle();
			assert.deepEqual(failedShown(), last.failed, 'after settling ' + key + ': failed boundaries');
			assert.htmlEqual(target.innerHTML, last.html, 'after settling ' + key + ': DOM');
		}`;

function nestTest(p, res, name, steps) {
	const dkeys = destroyedPending(p, res, steps);
	return `${HEADER('`steps` are the inputs of the model (`async-row08b`, mode `nest`; a negative outcome is\n// a rejection), with the DOM after each and the failed boundaries that show their failed snippet\n// (`failed`), the boundary that handles an error being the nearest one and a failed boundary\n// destroying the content of the boundaries it encloses. The test settles only work that is not\n// inside a failed boundary.')}
const steps = ${JSON.stringify(steps)};
const mount = ${JSON.stringify(html(p, res.mount.dom))};
const mountFailed = ${JSON.stringify([...html(p, res.mount.dom).matchAll(/<i>f(\d+)<\/i>/g)].map((m) => Number(m[1])).sort())};
const destroyedKeys = ${JSON.stringify(dkeys)};
const destroyed = ${JSON.stringify((steps.length ? steps[steps.length - 1].o : res.mount).destroyed)};

export default defineTest({
	spec: ${JSON.stringify(['async.error.boundary', 'sec-svelte-boundary', 'sec-createboundarycontent', 'async.pending.destroyed-work', ...boundarySpec(p, res, steps), ...(dkeys.length ? ['async.expr.destroyed'] : [])])},
	description: 'Generated from the row-08 models of the Lean model of asynchronous reactivity, with the failed boundaries taken from the nesting of the template: an error goes to the innermost enclosing boundary that has a failed snippet or onerror; after every input, a boundary shows its failed snippet (nothing with onerror only) exactly when it has failed and is not inside another failed boundary or inside content that shows a pending snippet, and an await expression shows its committed value exactly when it is not inside a failed boundary and its content is shown; settling the runs of destroyed expressions changes nothing',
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
			assert.deepEqual(failedShown(), step.failed, label + ': failed boundaries');
			assert.htmlEqual(target.innerHTML, step.html, label + ': DOM');
		}${END_TEST}
	}
});
`;
}

function destroyTest(p, res, name, steps) {
	const dkeys = destroyedPending(p, res, steps);
	return `${HEADER('`steps` are the inputs of the model (`async-row08b`, mode `destroy`; a negative\n// outcome is a rejection), with the DOM after each, the failed boundaries that show their failed\n// snippet, and every evaluation that requested a signal as [expression, request, signal aborted,\n// AbortSignal.any([signal]) aborted, inside a failed boundary] in the model\'s world.')}
const steps = ${JSON.stringify(steps)};
const mount = ${JSON.stringify(html(p, res.mount.dom))};
const mountSigs = ${JSON.stringify(res.mount.sigs)};
const mountFailed = ${JSON.stringify([...html(p, res.mount.dom).matchAll(/<i>f(\d+)<\/i>/g)].map((m) => Number(m[1])).sort())};
const destroyedKeys = ${JSON.stringify(dkeys)};
const destroyed = ${JSON.stringify((steps.length ? steps[steps.length - 1].o : res.mount).destroyed)};

export default defineTest({
	spec: ${JSON.stringify(['async.abort.destroy', 'async.abort.rerun', 'async.abort.reason', 'async.error.boundary', 'sec-getabortsignal', ...boundarySpec(p, res, steps), ...(dkeys.length ? ['async.expr.destroyed'] : [])])},
	description: 'Generated from the row-08 models of the Lean model of asynchronous reactivity: the signal that getAbortSignal() returns to an await expression is aborted, with an Error reason, when the evaluation is replaced and when the expression is destroyed because its boundary failed, and at no other time; AbortSignal.any([signal]) follows it; after every input the DOM is the one the model shows',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		const failedShown = () => [...target.querySelectorAll('i')].map((x) => x.textContent).filter((t) => /^f\\d+$/.test(t)).map((t) => Number(t.slice(1))).sort();
		const check = (label, sigs) => {
			const model = new Map();
			for (const s of sigs) {
				const key = s[0] + ':' + s[1];
				if (!model.has(key)) model.set(key, []);
				model.get(key).push(s.slice(2));
			}
			for (const c of api.all) {
				if (c.signal) assert.ok(model.has(c.key), label + ': ' + c.key + ' requested a signal that the model does not request');
			}
			for (const [key, evals] of model) {
				const calls = api.all.filter((c) => c.signal && c.key === key);
				assert.equal(calls.length, evals.length, label + ': ' + key + ' calls of getAbortSignal()');
				for (const [k, c] of calls.entries()) {
					const l = label + ': ' + key + ' #' + k + (evals[k][2] ? ' (destroyed)' : '');
					// an evaluation of an expression inside a failed boundary has its signal aborted
					if (evals[k][2]) assert.ok(c.signal.aborted, l + ' signal of destroyed content aborted');
					assert.equal(c.signal.aborted, evals[k][0], l + ' signal.aborted');
					if (c.signal.aborted) assert.ok(c.signal.reason instanceof Error, l + ' signal.reason is an Error');
					assert.equal(c.dep.aborted, evals[k][1], l + ' AbortSignal.any([signal]).aborted');
				}
			}
		};
		await settle();
		assert.htmlEqual(target.innerHTML, mount, 'mount');
		check('mount', mountSigs);
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			if (action.update) api.update(action.update);
			else api.resolve(...action.resolve);
			await settle();
			const label = \`step \${n}: \${JSON.stringify(action)}\`;
			assert.deepEqual(failedShown(), step.failed, label + ': failed boundaries');
			assert.htmlEqual(target.innerHTML, step.html, label + ': DOM');
			check(label, step.sigs);
		}${END_TEST}
	}
});
`;
}

// ---------------------------------------------------------------------------------------------

const r = rng(seed * 104729 + 31);
const pad = (k) => String(k).padStart(3, '0');
const sd = String(seed).padStart(2, '0');

const cand = (kind, k, sig) => {
	const p = gen(r, { sig, rootFree: true, deep: kind === 'nest' });
	p.inputs = p.inputs.map((i) => ('pick' in i && r() < 0.3 ? { reject: i.pick } : i));
	p.mode = kind;
	return { id: `${kind}-${sd}-${pad(k)}`, p };
};
const nestCands = Array.from({ length: count * 12 }, (_, k) => cand('nest', k, false));
const destroyCands = Array.from({ length: count * 12 }, (_, k) => cand('destroy', k, true));
const nestRes = runModel('lean-async-row08b-run.lean', nestCands.map((x) => x.p));
const destroyRes = runModel('lean-async-row08b-run.lean', destroyCands.map((x) => x.p));

fs.rmSync(out, { recursive: true, force: true });
fs.mkdirSync(out, { recursive: true });
const write = (id, main, test, program) => {
	const dir = path.join(out, id);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), main);
	fs.writeFileSync(path.join(dir, 'test.js'), test);
	fs.writeFileSync(path.join(dir, 'program.json'), JSON.stringify(program) + '\n');
};
const nameOf = (id) => `__formal_async_row08b_${id.replace(/-/g, '_')}`;
let n = 0;

let kept = 0;
nestCands.forEach(({ id, p }, k) => {
	if (kept >= count) return;
	const steps = failSteps(p, nestRes[k], id);
	// kept when a boundary fails inside a template with nested boundaries
	if (steps === null || !steps.some((s) => s.o.failed.length > 0)) return;
	kept++;
	write(id, component(p, nameOf(id)), nestTest(p, nestRes[k], nameOf(id), steps), p);
	n++;
});

kept = 0;
let destroyedSigs = 0;
destroyCands.forEach(({ id, p }, k) => {
	if (kept >= count) return;
	const steps = failSteps(p, destroyRes[k], id);
	// kept when the signal of an evaluation of a destroyed expression is aborted
	if (steps === null || !steps.some((s) => s.sigs.some((x) => x[2] && x[4]))) return;
	kept++;
	destroyedSigs++;
	write(id, component(p, nameOf(id), { anyCombos: true }), destroyTest(p, destroyRes[k], nameOf(id), steps), p);
	n++;
});

const all = [...nestRes, ...destroyRes];
const bad = all.filter((res) => !res.nestOk || [res.mount, ...res.steps].some((o) => !o.ok || o.marksOk === false)).length;
const uncaught = all.filter((res) => [res.mount, ...res.steps].some((o) => o.uncaught)).length;
console.log(`wrote ${n} tests to ${path.relative(root, out)} (${bad} of ${all.length} candidates against nestOk, ok or marksOk; ${uncaught} candidates reach an uncaught error, where the tests stop; ${destroyedSigs} destroy tests abort a signal of destroyed content)`);
