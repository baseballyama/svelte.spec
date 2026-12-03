#!/usr/bin/env node
// Generates conformance tests from the row-08 models of the Lean model of asynchronous reactivity
// (SvelteAsync, files Row08*.lean; spec/93-annex-d-formal/09-async.md, sec-annex-d-async-row08).
//
//   node tools/gen-lean-async-row08-tests.js [--count 20] [--seed 1] [--out DIR]
//
// The models run through `svelte-model async-row08` and `svelte-model async-int` (or the front ends
// `tools/lean-async-row08-run.lean` and `tools/lean-async-int-run.lean`, through
// `lake env lean --run`, which are used here so that the executable is never older than the
// sources). Components are those of tools/gen-lean-async-ext-tests.js: `$state` sources, `$derived`
// deriveds, async deriveds in the script, `<svelte:boundary>` blocks and await expressions whose
// promises the test settles. Four kinds of tests:
//
// - `merge-scenario-*` and `merge-*`: the machine with step 3 of CommitBatch for evaluations with the
//   current value (Row08Merge.lean, `stepM`): an expression that calls `getAbortSignal()` and reads
//   an async derived that is pending in a later batch is evaluated by that batch with the current
//   value, which replaces the run of an earlier batch included in its view, so the two batches are
//   merged at once (sec-commitbatch step 3, async.abort.discard-outcome) and committed together.
//   After every input, the DOM is the model's. Random programs are kept only when such a merge
//   happens; the inputs compared stop at the flags of `async-int` that the model leaves to the
//   implementation (`heldBatch`, `asyncOverlap`, `depsDiffer`, `superseded`, `rebaseLit`) and after an
//   update made before the root content shows.
// - `fail-*`: failed boundaries with the destruction of their content (Row08Fail.lean, `zstep`):
//   some promises reject, every boundary has a `failed` snippet; after every input, the boundaries
//   that show it are the model's, the DOM is the model's (`domZ`, every failed boundary showing its
//   `failed` snippet, async.error.boundary), and the work inside a failed boundary is withdrawn: the
//   test never settles it, and the batches that waited for it are committed without it
//   (async.pending.destroyed-work, async.expr.destroyed). Withdrawal always completes
//   (`row08_fail_withdrawn`); `ok` is checked anyway.
// - `dom-*`: the signals of `getAbortSignal()` combined by user code with `AbortSignal.any`
//   (Row08Dom.lean, `async-row08` mode `dom`, the world `Dc`): after every input, the signal of each
//   evaluation, `AbortSignal.any([signal])` (`dep`) and `AbortSignal.any([signal, user.signal])`
//   (`mix`) are aborted, with the reasons, as in the model's world; the runtime's reason is an
//   `Error` (async.abort.reason); halfway, the test aborts every user controller with a string, which
//   changes no signal of an evaluation (`row08_dom_user_frame`). The assertions on `dep`, `mix` and
//   the user controller check the DOM implementation of the test environment together with svelte;
//   those on the signal itself and on the identity of the reasons check svelte.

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
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-async-row08')));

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
		execFileSync('lake', ['build', 'SvelteAsync.Row08Exe'], { cwd: lean, stdio: ['ignore', 'ignore', 'inherit'] });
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
function gen(r, { sig, rootFree = false, cond = true }) {
	const int = (n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const nD = int(3);
	const nAD = rootFree ? 0 : 1 + int(2);
	const nB = rootFree ? 1 + int(3) : int(3);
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
	for (let B = 1; B <= nB; B++) boundaries.push({ parent: int(B), pending: (rootFree && B === 1) || r() < (rootFree ? 0.6 : 0) });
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
			const snippets =
				(p.boundaries[n.boundary].pending ? `{#snippet pending()}<i>p${n.boundary}</i>{/snippet}` : '') +
				(p.failedSnippets ? `{#snippet failed()}<i>f${n.boundary}</i>{/snippet}` : '');
			return `<svelte:boundary>${markup(p, n.children)}${snippets}</svelte:boundary>`;
		})
		.join('');
}

/** the HTML of the model's DOM tokens (`fail:B`: boundary B shows its `failed` snippet, from `domZ`) */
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
				s += `<i>f${n.boundary}</i>`;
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

// Generated by tools/gen-lean-async-row08-tests.js from the row-08 models of the Lean model
// SvelteAsync (sec-annex-d-async-row08): ${what}`;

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

/** the inputs compared by `merge`: up to a flag of async-int, and before an update made before the root content shows */
function mergeSteps(p, res) {
	const steps = [];
	let prev = res.mount;
	let merged = false;
	for (const { action, o } of actions(p, res)) {
		if (action !== null && 'update' in action && (prev.held || prev.dom === null)) break;
		if (o.heldBatch || o.asyncOverlap || o.depsDiffer || o.superseded || o.rebaseLit) break;
		if (action !== null) steps.push({ action, html: html(p, o.dom), merged: o.curMerge });
		prev = o;
		// after a merge for an evaluation with the current value, up to the first commit, which
		// commits the merged batches together; later inputs are those of the extended machine
		if (merged && steps.length > 1 && steps.at(-1).html !== steps.at(-2).html) break;
		if (o.curMerge) merged = true;
	}
	return steps;
}

function mergeTest(p, res, name, steps) {
	return `${HEADER('`steps` are the inputs of the model (`async-row08`, mode `merge`), with the DOM\n// that the model shows after each and whether the input merged two batches for an evaluation with\n// the current value (`merged`).')}
const steps = ${JSON.stringify(steps)};
const mount = ${JSON.stringify(html(p, res.mount.dom))};

export default defineTest({
	spec: ['sec-commitbatch', 'async.abort.discard-outcome', 'async.batch.wait', 'async.batch.atomic'],
	description: 'Generated from the row-08 models of the Lean model of asynchronous reactivity: when a later batch evaluates, with the current value of a pending async derived, an expression that calls getAbortSignal() and has a run in an earlier batch included in its view, the earlier run is replaced and the two batches are merged at once and committed together; after every input the DOM is the one the model shows',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		await settle();
		assert.htmlEqual(target.innerHTML, mount, 'mount');
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			if (action.update) api.update(action.update);
			else api.resolve(...action.resolve);
			await settle();
			assert.htmlEqual(target.innerHTML, step.html, \`step \${n}: \${JSON.stringify(action)}\`);
		}
	}
});
`;
}

function failTest(p, res, name, steps) {
	return `${HEADER('`steps` are the inputs of the model (`async-row08`, mode `fail`; a negative outcome is\n// a rejection), with the DOM after each, every failed boundary showing its failed snippet, and the\n// failed boundaries that show it (`failed`). The test settles only work that is not inside a failed\n// boundary.')}
const steps = ${JSON.stringify(steps)};
const mount = ${JSON.stringify(html(p, res.mount.dom))};

export default defineTest({
	spec: ['async.error.boundary', 'async.pending.destroyed-work', 'async.expr.destroyed', 'async.batch.wait'],
	description: 'Generated from the row-08 models of the Lean model of asynchronous reactivity: a boundary shows its failed snippet once a rejection of one of its async expressions is committed, its content is destroyed, and the pending work inside it is withdrawn, so that batches that waited for it are committed without it; after every input the DOM is the one the model shows',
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
		}
	}
});
`;
}

function domTest(p, res, name, steps, mountSigs) {
	return `${HEADER('`steps` are the inputs of the model (`async-row08`, mode `dom`) with, after each, every\n// evaluation that requested a signal as [expression, request, signal aborted, dep aborted, dep\n// reason, mix aborted, mix reason, user aborted] in the world `Dc` (reasons: "Error" is the\n// runtime\'s reason, "user" the test\'s). Before the step marked `userBefore`, and after every later\n// input for new controllers, the test aborts every user controller with the reason "user".')}
const steps = ${JSON.stringify(steps)};
const mountSigs = ${JSON.stringify(mountSigs)};

export default defineTest({
	spec: ['async.abort.rerun', 'async.abort.reason', 'sec-getabortsignal'],
	description: 'Generated from the row-08 models of the Lean model of asynchronous reactivity: the signal of getAbortSignal() is aborted exactly when the model aborts the evaluation, with an Error reason; signals that user code makes from it with AbortSignal.any, alone or with the signal of a user controller, have the state and reason that the model gives in its world; aborting user controllers does not abort the signals of evaluations',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, tick }) {
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		let userAborted = false;
		const reason = (r, c) => (r === 'Error' ? c.signal.reason : r === '' ? undefined : r);
		const check = (label, sigs) => {
			const model = new Map();
			for (const s of sigs) {
				const key = s[0] + ':' + s[1];
				if (!model.has(key)) model.set(key, []);
				model.get(key).push(s.slice(2));
			}
			for (const [key, evals] of model) {
				const calls = api.all.filter((c) => c.signal && c.key === key);
				assert.equal(calls.length, evals.length, label + ': ' + key + ' calls of getAbortSignal()');
				for (const [k, c] of calls.entries()) {
					const l = label + ': ' + key + ' #' + k;
					const [aborted, depAborted, depReason, mixAborted, mixReason, userAb] = evals[k];
					assert.equal(c.signal.aborted, aborted, l + ' signal.aborted');
					if (aborted) assert.ok(c.signal.reason instanceof Error, l + ' signal.reason is an Error');
					assert.equal(c.dep.aborted, depAborted, l + ' AbortSignal.any([signal]).aborted');
					assert.equal(c.dep.reason, reason(depReason, c), l + ' AbortSignal.any([signal]).reason');
					assert.equal(c.mix.aborted, mixAborted, l + ' AbortSignal.any([signal, user]).aborted');
					assert.equal(c.mix.reason, reason(mixReason, c), l + ' AbortSignal.any([signal, user]).reason');
					assert.equal(c.user.signal.aborted, userAb, l + ' user signal');
				}
			}
		};
		await settle();
		check('mount', mountSigs);
		for (const [n, { action, sigs, userBefore }] of steps.entries()) {
			if (userBefore) {
				for (const c of api.all) if (c.user) c.user.abort('user');
				userAborted = true;
			}
			if (action.update) api.update(action.update);
			else api.resolve(...action.resolve);
			await settle();
			// controllers created after the user abort are aborted too
			if (userAborted) for (const c of api.all) if (c.user && !c.user.signal.aborted) c.user.abort('user');
			check(\`step \${n}: \${JSON.stringify(action)}\`, sigs);
		}
	}
});
`;
}

// ---------------------------------------------------------------------------------------------

const r = rng(seed * 7919 + 8);
const pad = (k) => String(k).padStart(3, '0');
const sd = String(seed).padStart(2, '0');

/** the scenario of Row08Merge.lean: `{s1} {await q(1, s1 + a0, signal)}` with `a0 = await q(0, s0)` */
const mergeScenarios = [
	{
		id: 'merge-scenario-current-value',
		p: {
			sources: [0, 0],
			deriveds: [],
			asyncs: [
				{ expr: { src: 0 }, sig: false, gate: [], boundary: 0, script: true },
				{ expr: { add: [{ src: 1 }, { asy: 0 }] }, sig: true, gate: [0], boundary: 0 }
			],
			boundaries: [{}],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ tag: { src: 1 } }), b({ await: 1 })] }],
			inputs: [{ pick: 0 }, { pick: 0 }, { update: [[1, 1]] }, { update: [[1, 2], [0, 5]] }, { resolve: [1, 1001, 3001] }, { resolve: [0, 5, 1005] }, { resolve: [1, 1007, 3007] }]
		}
	},
	{
		// the same program without getAbortSignal(): the earlier batch is committed with its own run
		id: 'merge-scenario-no-signal',
		p: {
			sources: [0, 0],
			deriveds: [],
			asyncs: [
				{ expr: { src: 0 }, sig: false, gate: [], boundary: 0, script: true },
				{ expr: { add: [{ src: 1 }, { asy: 0 }] }, sig: false, gate: [0], boundary: 0 }
			],
			boundaries: [{}],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ tag: { src: 1 } }), b({ await: 1 })] }],
			inputs: [{ pick: 0 }, { pick: 0 }, { update: [[1, 1]] }, { update: [[1, 2], [0, 5]] }, { resolve: [1, 1001, 3001] }, { resolve: [0, 5, 1005] }, { resolve: [1, 1007, 3007] }]
		}
	}
];

const mergeCands = Array.from({ length: count * 12 }, (_, k) => ({ id: `merge-${sd}-${pad(k)}`, p: { ...gen(r, { sig: true }), mode: 'merge' } }));
const failCands = Array.from({ length: count * 3 }, (_, k) => {
	const p = gen(r, { sig: false, rootFree: true });
	p.failedSnippets = true;
	p.inputs = p.inputs.map((i) => ('pick' in i && r() < 0.25 ? { reject: i.pick } : i));
	p.mode = 'fail';
	return { id: `fail-${sd}-${pad(k)}`, p };
});
const domCands = Array.from({ length: count * 4 }, (_, k) => ({ id: `dom-${sd}-${pad(k)}`, p: gen(r, { sig: true, cond: false }) }));

const mergeAll = [...mergeScenarios.map((x) => ({ ...x, p: { ...x.p, mode: 'merge' } })), ...mergeCands];
const mergeRes = runModel('lean-async-row08-run.lean', mergeAll.map((x) => x.p));
const failRes = runModel('lean-async-row08-run.lean', failCands.map((x) => x.p));
const domRes0 = runModel('lean-async-int-run.lean', domCands.map((x) => x.p));

fs.rmSync(out, { recursive: true, force: true });
fs.mkdirSync(out, { recursive: true });
const write = (id, main, test, program) => {
	const dir = path.join(out, id);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), main);
	fs.writeFileSync(path.join(dir, 'test.js'), test);
	fs.writeFileSync(path.join(dir, 'program.json'), JSON.stringify(program) + '\n');
};
const nameOf = (id) => `__formal_async_row08_${id.replace(/-/g, '_')}`;
let n = 0;

let kept = 0;
mergeAll.forEach(({ id, p }, k) => {
	const res = mergeRes[k];
	const steps = mergeSteps(p, res);
	const scenario = id.includes('scenario');
	if (!scenario && (kept >= count || !steps.some((s) => s.merged))) return;
	if (!scenario) kept++;
	write(id, component(p, nameOf(id)), mergeTest(p, res, nameOf(id), steps), p);
	n++;
});

kept = 0;
failCands.forEach(({ id, p }, k) => {
	if (kept >= count) return;
	const res = failRes[k];
	const steps = [];
	if (!res.mount.ok) throw new Error(`${id}: destroyed work left after mounting, against row08_fail_withdrawn`);
	for (const { action, o } of actions(p, res)) {
		// the inputs compared stop where withdrawal was not complete (`ok`) and at a rejection of
		// content that does not show yet (marked by the executable), whose timing the model does not
		// decide as the reference implementation does (sec-annex-d-async-row08)
		if (!o.ok) throw new Error(`${id}: destroyed work left after an input, against row08_fail_withdrawn`);
		if (o.resolved && o.resolved[2] < -1000000000) break;
		// and, as in tools/gen-lean-async-ext-tests.js, at the cases that the model leaves to the
		// implementation (sec-annex-d-async-ext-executable)
		if (o.heldBatch || o.asyncOverlap || o.superseded || o.depsDiffer) break;
		if (action !== null) {
			const h = html(p, o.dom);
			steps.push({ action, html: h, failed: [...h.matchAll(/<i>f(\d+)<\/i>/g)].map((m) => Number(m[1])).sort() });
		}
	}
	if (!steps.some((s) => s.failed.length > 0)) return;
	kept++;
	write(id, component(p, nameOf(id)), failTest(p, res, nameOf(id), steps), p);
	n++;
});

/** the inputs compared by `dom`: up to a flag of async-int, and before an update made before the root content shows */
function domSteps(p, res) {
	const steps = [];
	let prev = res.mount;
	for (const [n, { action, o }] of actions(p, res).entries()) {
		if (action !== null && 'update' in action && (prev.held || prev.dom === null)) break;
		if (o.unmerged || o.asyncOverlap || o.depsDiffer || o.heldBatch || o.blockedRep || o.superseded || o.rebaseLit) break;
		if (action !== null) steps.push({ input: n, action, sigs: o.sigs });
		prev = o;
	}
	return steps;
}

// the evaluations of the candidates that abort a signal, with the input before which the test
// aborts the user controllers (halfway through the compared inputs); then the model of Row08Dom.lean
const domPick = domCands
	.map(({ id, p }, k) => ({ id, p, steps: domSteps(p, domRes0[k]) }))
	.filter(({ steps }) => steps.length >= 2 && steps.some((s) => s.sigs.some((x) => x[2])))
	.slice(0, count)
	.map((x) => ({ ...x, userAt: x.steps[Math.floor(x.steps.length / 2)].input }));
const domRes = runModel('lean-async-row08-run.lean', domPick.map((x) => ({ ...x.p, mode: 'dom', userAt: x.userAt })));
domPick.forEach(({ id, p, userAt }, k) => {
	const res = domRes[k];
	const steps = domSteps(p, res).map(({ input, action, sigs }) => (input === userAt ? { action, sigs, userBefore: true } : { action, sigs }));
	write(id, component(p, nameOf(id), { anyCombos: true }), domTest(p, res, nameOf(id), steps, res.mount.sigs), p);
	n++;
});

const notOk = failRes.filter((res) => !res.mount.ok || res.steps.some((o) => !o.ok)).length;
const merges = mergeRes.filter((res) => res.steps.some((o) => o.curMerge)).length;
console.log(`wrote ${n} tests to ${path.relative(root, out)} (fail: ${notOk} of ${failRes.length} candidates left destroyed work; merge: ${merges} of ${mergeRes.length} candidates merge for an evaluation with the current value)`);
