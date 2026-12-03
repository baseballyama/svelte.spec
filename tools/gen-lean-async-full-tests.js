#!/usr/bin/env node
// Generates conformance tests from the extended Lean model of asynchronous reactivity
// (SvelteAsync, files Full*.lean; spec/93-annex-d-formal/09-async.md,
// sec-annex-d-async-full-tests).
//
//   node tools/gen-lean-async-full-tests.js [--count 40] [--seed 1] [--out DIR] [--clean] [--exact]
//
// Each test is a random component in async mode with `$state` sources, `$derived` deriveds, async
// deriveds `let aK = $derived(await q(K, request))` in the instance script, `<svelte:boundary>`
// blocks (nested, with or without a `pending` snippet `<i>pB</i>`) and await expressions
// `{await q(j, request)}` in the template, some of whose functions call `getAbortSignal()`. Every
// value is shown in its own `<b>` element. The model (`svelte-model async-full`, or
// `lake env lean --run tools/lean-async-full-run.lean` when the executable is not built) runs a
// random list of inputs (updates of sources and settlements of pending promises), and the test
// checks against the implementation what the theorems of the extended model prove
// (sec-annex-d-async-full-theorems):
//
// - the DOM after mounting is the one of the model: nothing while the root content has async work,
//   otherwise the root content with the `pending` snippets (async.initial.root-waits,
//   async.pending.initial);
// - after every input, the DOM is coherent: every value shown, in the root content and in every
//   boundary that shows its content, is the one computed from the source values shown, and the
//   other boundaries show their `pending` snippet (no torn reads: async.batch.atomic,
//   async.batch.wait, async.derived.value, async.pending.nearest);
// - once a boundary has shown its content, it does not show its `pending` snippet again
//   (async.pending.not-for-updates);
// - once every promise has settled, the DOM is the final DOM of the model (async.batch.commit).
//
// For each program a second test renders it on the server and hydrates it, with promises that
// settle by themselves: the server output is the one of the model (async.ssr.await-render,
// async.ssr.pending) and, after hydration, once everything has settled, the root content is kept and
// the DOM is the one of the model (async.hydrate.pending, async.hydrate.resolved). The order of
// script steps and the concurrency of server rendering (async.ssr.script, async.ssr.concurrent) are
// not observable in the output, so these tests do not cite them.
//
// With `--exact`, each client test also asserts the DOM that the model shows after every input.
// The model makes choices that the specification leaves open, so these assertions are not
// conformance requirements; the scenarios below always assert it.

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
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-async-full')));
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

/** a value in its own `<b>` element */
const b = (node) => ({ el: 'b', children: [node] });

function gen(r) {
	const int = (n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const nD = int(3);
	const nAD = int(3);
	const nB = 1 + int(3);
	const nAT = 1 + int(3);

	/** an expression over sources, the deriveds below `maxDer` and the async deriveds below `maxAsy` */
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
	// boundary 0 is the root; boundary B > 0 has an earlier parent
	const boundaries = [{}];
	for (let B = 1; B <= nB; B++) boundaries.push({ parent: int(B), pending: r() < 0.7 });
	const asyncs = [];
	for (let j = 0; j < nAD; j++) {
		asyncs.push({ expr: expr(nD, j, 2), sig: r() < 0.3, gate: Array.from({ length: j }, (_, g) => g), boundary: 0, script: true });
	}
	for (let j = 0; j < nAT; j++) {
		asyncs.push({ expr: expr(nD, nAD, 2), sig: r() < 0.3, gate: Array.from({ length: nAD }, (_, g) => g), boundary: int(nB + 1) });
	}
	// the content of each boundary: tags and awaits, then the child boundaries
	const content = boundaries.map(() => []);
	for (let i = 0; i < nS; i++) content[0].push(b({ tag: { src: i } }));
	const nTags = int(4);
	for (let k = 0; k < nTags; k++) content[int(nB + 1)].push(b({ tag: expr(nD, nAD, 1) }));
	asyncs.forEach((a, j) => {
		if (j >= nAD) content[a.boundary].push(b({ await: j }));
	});
	const tree = (B) => {
		const kids = [...content[B]];
		for (let C = 1; C <= nB; C++) if (boundaries[C].parent === B) kids.push({ boundary: C, children: [tree(C)] });
		return B === 0 ? kids : { el: 'div', children: kids };
	};
	const top = tree(0);
	// the root content: the values of the root in a paragraph, then the boundaries of the root
	const template = [{ el: 'p', children: top.filter((n) => 'el' in n) }, ...top.filter((n) => 'boundary' in n)];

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
	const nMount = int(asyncs.length + 1);
	for (let j = 0; j < nMount; j++) inputs.push({ pick: int(3) });
	const len = 5 + int(8);
	for (let k = 0; k < len; k++) inputs.push(r() < 0.4 ? { update: writes() } : { pick: int(4) });
	for (let k = 0; k < 8; k++) inputs.push({ pick: 0 });
	return { sources: Array(nS).fill(0), deriveds, asyncs, boundaries, template, inputs };
}

function runModel(programs) {
	const input = JSON.stringify(programs);
	const exe = path.join(lean, '.lake/build/bin/svelte-model');
	try {
		if (fs.existsSync(exe)) {
			const res = JSON.parse(execFileSync(exe, ['async-full'], { input, encoding: 'utf8', maxBuffer: 1 << 28 }));
			if (Array.isArray(res)) return res;
		}
	} catch {
		// fall back below
	}
	const res = execFileSync('lake', ['env', 'lean', '--run', '../../tools/lean-async-full-run.lean'], {
		cwd: lean,
		input,
		encoding: 'utf8',
		maxBuffer: 1 << 28
	});
	const json = JSON.parse(res);
	if (json.error) throw new Error(json.error);
	return json;
}

/** an expression as JavaScript */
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
			if ('await' in n) {
				const a = p.asyncs[n.await];
				return `{await q(${n.await}, ${js(a.expr)}${a.sig ? ', true' : ''})}`;
			}
			if ('el' in n) return `<${n.el}>${markup(p, n.children)}</${n.el}>`;
			const pending = p.boundaries[n.boundary].pending ? `{#snippet pending()}<i>p${n.boundary}</i>{/snippet}` : '';
			return `<svelte:boundary>${markup(p, n.children)}${pending}</svelte:boundary>`;
		})
		.join('');
}

/** the component; `ssr`: promises settle by themselves and no abort signal is used */
function component(p, name, ssr) {
	const nAD = p.asyncs.filter((a) => a.script).length;
	const lines = ['<script>'];
	if (!ssr) lines.push("\timport { getAbortSignal } from 'svelte';", '');
	p.sources.forEach((v, i) => lines.push(`\tlet s${i} = $state(${v});`));
	p.deriveds.forEach((e, k) => lines.push(`\tlet d${k} = $derived(${js(e)});`));
	lines.push('');
	if (ssr) {
		lines.push(
			'\tfunction q(j, request) {',
			'\t\treturn Promise.resolve().then(() => 1000 * (j + 1) + request);',
			'\t}'
		);
	} else {
		lines.push(
			'\tconst pending = [];',
			'\tconst calls = [];',
			'\tconst aborted = [];',
			'',
			'\tfunction q(j, request, signal) {',
			'\t\tconst key = `${j}:${request}`;',
			'\t\tcalls.push(key);',
			"\t\tif (signal) getAbortSignal().addEventListener('abort', () => aborted.push(key));",
			'\t\treturn new Promise((resolve) => pending.push({ key, resolve }));',
			'\t}',
			'',
			`\tglobalThis.${name} = {`,
			'\t\tupdate(writes) {',
			'\t\t\tfor (const [i, v] of writes) {',
			...p.sources.map((_, i) => `\t\t\t\t${i ? 'else ' : ''}if (i === ${i}) s${i} = v;`),
			'\t\t\t}',
			'\t\t},',
			'\t\tpending,',
			'\t\tcalls,',
			'\t\taborted,',
			'\t\tresolve(key, value) {',
			'\t\t\tfor (const p of pending.filter((p) => p.key === key)) {',
			'\t\t\t\tpending.splice(pending.indexOf(p), 1);',
			'\t\t\t\tp.resolve(value);',
			'\t\t\t}',
			'\t\t}',
			'\t};'
		);
	}
	if (nAD > 0) lines.push('');
	for (let k = 0; k < nAD; k++) {
		const a = p.asyncs[k];
		lines.push(`\tlet a${k} = $derived(await q(${k}, ${js(a.expr)}${a.sig && !ssr ? ', true' : ''}));`);
	}
	lines.push('</script>', '', markup(ssr ? { ...p, asyncs: p.asyncs.map((a) => ({ ...a, sig: false })) } : p, p.template), '');
	return lines.join('\n');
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

const RENDER = `// the HTML of the template for the source values \`s\`, with the boundaries of \`pending\` showing
// their pending snippet
const answer = (j, request) => 1000 * (j + 1) + request;
function render(s, pending) {
	const d = [];
	const a = [];
	const ev = (e) =>
		'src' in e ? s[e.src] : 'der' in e ? d[e.der] : 'asy' in e ? a[e.asy] : 'lit' in e ? e.lit
		: 'add' in e ? ev(e.add[0]) + ev(e.add[1]) : ev(e.ite[0]) ? ev(e.ite[1]) : ev(e.ite[2]);
	program.deriveds.forEach((e, k) => (d[k] = ev(e)));
	program.asyncs.forEach((x, j) => (a[j] = answer(j, ev(x.expr))));
	const walk = (nodes) =>
		nodes.map((n) =>
			'tag' in n ? String(ev(n.tag)) : 'await' in n ? String(a[n.await])
			: 'el' in n ? \`<\${n.el}>\${walk(n.children)}</\${n.el}>\`
			: pending.has(n.boundary) ? \`<i>p\${n.boundary}</i>\` : walk(n.children)).join('');
	return walk(program.template);
}`;

function clientTest(p, res, name, exact, extraSpec, extra) {
	const steps = p.inputs.map((input, n) => {
		const o = res.steps[n];
		let action;
		if ('update' in input) action = { update: input.update };
		else if ('resolve' in input) action = { resolve: [`${input.resolve[0]}:${input.resolve[1]}`, input.resolve[2]] };
		else action = o.resolved ? { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] } : null;
		return exact ? { action, html: html(o.dom) } : { action };
	});
	const used = steps.filter((s) => s.action !== null);
	const spec = new Set(['async.initial.root-waits', 'async.pending.initial', 'async.batch.atomic', 'async.batch.wait', 'async.batch.commit', 'async.derived.value']);
	if (p.boundaries.some((x, B) => B > 0 && x.pending)) spec.add('async.pending.nearest').add('async.pending.not-for-updates');
	if (p.asyncs.filter((a) => a.script).length > 1) spec.add('async.script.sequential');
	for (const x of extraSpec) spec.add(x);
	const program = { deriveds: p.deriveds, asyncs: p.asyncs.map((a) => ({ expr: a.expr })), template: p.template };
	const parents = p.boundaries.map((x) => x.parent ?? null);
	const snippets = p.boundaries.map((x, B) => B > 0 && !!x.pending);
	return `import { defineTest } from '#harness';

// Generated by tools/gen-lean-async-full-tests.js from the extended Lean model SvelteAsync
// (sec-annex-d-async-full-tests). The inputs are those of the model; \`mount\` and \`final\` are the
// DOM that the model shows after mounting and once every promise has settled.
const steps = ${JSON.stringify(used)};
const mount = ${JSON.stringify(html(res.mount.dom))};
const final = ${JSON.stringify(html(res.steps.at(-1).dom))};
const nS = ${p.sources.length};
const parents = ${JSON.stringify(parents)};
const snippets = ${JSON.stringify(snippets)};
const program = ${JSON.stringify(program)};
${RENDER}

export default defineTest({
	spec: ${JSON.stringify([...spec])},
	description: ${JSON.stringify(`Generated from the extended Lean model of asynchronous reactivity: the root content waits for its async work, every input leaves the DOM coherent (no torn reads across the root content and the boundaries that show their content), a boundary that showed its content does not show its pending snippet again${exact ? ', the DOM after every input is the one the model shows' : ''}, and once every promise has settled the DOM shows the final state of the model`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		const settle = async () => {
			for (let k = 0; k < 6; k++) await tick();
		};
		const shown = new Set();
		const check = (label) => {
			const now = target.innerHTML;
			const p = target.querySelector('p');
			if (p === null) {
				assert.htmlEqual(now, '', label + ': the root content is shown entirely or not at all');
				return;
			}
			const s = [...p.querySelectorAll('b')].slice(0, nS).map((x) => Number(x.textContent));
			const pending = new Set([...target.querySelectorAll('i')].map((x) => Number(x.textContent.slice(1))));
			assert.htmlEqual(now, render(s, pending), label + ': torn read');
			// boundaries whose content is shown
			const visible = (B) => B === 0 || (visible(parents[B]) && !pending.has(B));
			snippets.forEach((has, B) => {
				if (!has) return;
				if (visible(B)) shown.add(B);
				else if (pending.has(B) && shown.has(B)) assert.fail(label + ': boundary ' + B + ' shows its pending snippet again');
			});
		};
		await settle();
		assert.htmlEqual(target.innerHTML, mount, 'mount');
		check('mount');
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			if (action.update) api.update(action.update);
			else api.resolve(...action.resolve);
			const label = \`step \${n}: \${JSON.stringify(action)}\`;
			await settle();
			check(label);${exact ? '\n\t\t\tassert.htmlEqual(target.innerHTML, step.html, label);' : ''}
		}
		// settle every promise that is still pending, in the order in which it was created
		for (let k = 0; k < 500 && api.pending.length > 0; k++) {
			const key = api.pending[0].key;
			const [j, request] = key.split(':').map(Number);
			api.resolve(key, answer(j, request));
			await settle();
			check(\`settle \${key}\`);
		}
		assert.equal(api.pending.length, 0, 'settled');
		assert.htmlEqual(target.innerHTML, final, 'final state');${extra ? '\n' + extra : ''}
	}
});
`;
}

function ssrTest(p, res) {
	const spec = ['async.ssr.await-render', 'async.hydrate.resolved'];
	if (p.boundaries.some((x, B) => B > 0 && x.pending)) spec.push('async.ssr.pending', 'async.hydrate.pending');
	const server = html(res.server);
	const hydrated = html(res.hydrated);
	return `import { defineTest } from '#harness';

// Generated by tools/gen-lean-async-full-tests.js from the extended Lean model SvelteAsync
// (sec-annex-d-async-full-tests): \`ssrHtml\` is the server output of the model, and \`hydrated\` the
// DOM after hydration once every promise has settled. The promises settle by themselves.
const hydrated = ${JSON.stringify(hydrated)};

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: 'Generated from the extended Lean model of asynchronous reactivity: server rendering waits for the async work outside boundaries with a pending snippet and renders those snippets, and hydration keeps the server output, then shows the content of those boundaries',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	ssrHtml: ${JSON.stringify(server)},

	async test({ assert, target, tick }) {
		// the root content is hydrated, not created again; boundaries whose server output is their
		// pending snippet show their content once their own async work has settled, which can be at once
		const p = target.querySelector('p');
		assert.htmlEqual(p.outerHTML, ${JSON.stringify(server.slice(0, server.indexOf('</p>') + 4))}, 'hydrated root content');
		for (let k = 0; k < 10; k++) await tick();
		assert.htmlEqual(target.innerHTML, hydrated, 'after hydration');
		assert.equal(target.querySelector('p'), p, 'the server-rendered root content is kept');
	}
});
`;
}

/**
 * Programs of `SvelteAsync/FullExamples.lean` (sec-annex-d-async-full-examples), with the DOM after
 * every input asserted: on them the choices of the model are those of the specification.
 */
const A = (j, req) => 1000 * (j + 1) + req;
const scenarios = [
	{
		id: 'scenario-nested',
		spec: ['async.pending.nearest', 'async.pending.not-for-updates'],
		p: {
			sources: [0], deriveds: [],
			asyncs: [{ expr: { src: 0 } }, { expr: { src: 0 }, boundary: 1 }, { expr: { src: 0 }, boundary: 2 }],
			boundaries: [{}, { parent: 0, pending: true }, { parent: 1, pending: true }],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ await: 0 })] },
				{ boundary: 1, children: [{ el: 'div', children: [b({ await: 1 }), { boundary: 2, children: [{ el: 'div', children: [b({ await: 2 })] }] }] }] }],
			inputs: [{ resolve: [0, 0, A(0, 0)] }, { resolve: [1, 0, A(1, 0)] }, { resolve: [2, 0, A(2, 0)] }, { update: [[0, 1]] },
				{ resolve: [0, 1, A(0, 1)] }, { resolve: [2, 1, A(2, 1)] }, { resolve: [1, 1, A(1, 1)] }]
		}
	},
	{
		// an update while a boundary still shows its pending snippet: the root content is updated
		// once the work of the update in the root content settles, without waiting for the boundary
		// (async.pending.nearest: work inside the boundary does not delay the outer content; the runs
		// inside the boundary are not blocking pending work, sec-async-terms and CommitBatch step 4)
		id: 'scenario-update-while-boundary-pending',
		spec: ['async.pending.nearest', 'sec-commitbatch'],
		p: {
			sources: [0], deriveds: [],
			asyncs: [{ expr: { src: 0 } }, { expr: { src: 0 }, boundary: 1 }],
			boundaries: [{}, { parent: 0, pending: true }],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ await: 0 })] },
				{ boundary: 1, children: [{ el: 'div', children: [b({ await: 1 })] }] }],
			inputs: [{ resolve: [0, 0, A(0, 0)] }, { update: [[0, 7]] }, { resolve: [0, 7, A(0, 7)] }, { resolve: [1, 0, A(1, 0)] },
				{ resolve: [1, 7, A(1, 7)] }]
		}
	},
	{
		// async deriveds in the script, read by an await expression; the second step of the script
		// starts once the first has settled
		id: 'scenario-script-steps',
		spec: ['async.script.sequential', 'async.derived.value', 'async.derived.rerun', 'async.derived.independent'],
		p: {
			sources: [0, 0], deriveds: [],
			asyncs: [{ expr: { src: 0 }, script: true }, { expr: { src: 1 }, gate: [0], script: true }, { expr: { add: [{ asy: 0 }, { asy: 1 }] }, gate: [0, 1] }],
			boundaries: [{}],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ tag: { src: 1 } }), b({ tag: { asy: 0 } }), b({ await: 2 })] }],
			inputs: [{ resolve: [0, 0, A(0, 0)] }, { resolve: [1, 0, A(1, 0)] }, { resolve: [2, 3000, A(2, 3000)] },
				{ update: [[0, 1], [1, 1]] }, { resolve: [1, 1, A(1, 1)] }, { resolve: [0, 1, A(0, 1)] }, { resolve: [2, 3002, A(2, 3002)] }]
		},
		// the evaluations of the model, in order; the implementation may also evaluate the await
		// expression with the current value of an async derived that is pending in the batch
		// (sec-createasyncexpression), which the model does not do (sec-annex-d-async-full-simplifications)
		calls: ['0:0', '1:0', '2:3000', '0:1', '1:1', '2:3002']
	},
	{
		// an async derived that settles to its current value does not make its reader run again
		id: 'scenario-derived-equal',
		spec: ['async.derived.equal'],
		p: {
			sources: [0], deriveds: [],
			asyncs: [{ expr: { ite: [{ src: 0 }, { lit: 0 }, { lit: 0 }] }, script: true }, { expr: { asy: 0 }, gate: [0] }],
			boundaries: [{}],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ tag: { asy: 0 } }), b({ await: 1 })] }],
			inputs: [{ resolve: [0, 0, A(0, 0)] }, { resolve: [1, 1000, A(1, 1000)] }, { update: [[0, 4]] }, { resolve: [0, 0, A(0, 0)] }]
		},
		calls: ['0:0', '1:1000', '0:0']
	},
	{
		// getAbortSignal(): the second update evaluates the expression again; the signal of the run
		// of the first update is aborted and the first batch is merged into the second at once
		id: 'scenario-abort-merge',
		spec: ['async.abort.rerun', 'async.abort.discard-outcome', 'async.batch.merge'],
		p: {
			sources: [0], deriveds: [],
			asyncs: [{ expr: { src: 0 }, sig: true }],
			boundaries: [{}],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ await: 0 })] }],
			inputs: [{ resolve: [0, 0, A(0, 0)] }, { update: [[0, 1]] }, { update: [[0, 2]] }, { resolve: [0, 2, A(0, 2)] },
				{ resolve: [0, 1, A(0, 1)] }]
		},
		aborted: ['0:0', '0:1']
	},
	{
		// without getAbortSignal(), the batches are committed in turn
		id: 'scenario-no-abort',
		spec: ['async.batch.overlap'],
		p: {
			sources: [0], deriveds: [],
			asyncs: [{ expr: { src: 0 } }],
			boundaries: [{}],
			template: [{ el: 'p', children: [b({ tag: { src: 0 } }), b({ await: 0 })] }],
			inputs: [{ resolve: [0, 0, A(0, 0)] }, { update: [[0, 1]] }, { update: [[0, 2]] }, { resolve: [0, 1, A(0, 1)] },
				{ resolve: [0, 2, A(0, 2)] }]
		}
	}
];
const norm = (p) => ({
	...p,
	asyncs: p.asyncs.map((a) => ({ expr: a.expr, sig: a.sig ?? false, gate: a.gate ?? [], boundary: a.boundary ?? 0, script: a.script ?? false }))
});

const r = rng(seed);
const generated = Array.from({ length: count }, (_, k) => ({
	id: `gen-${String(seed).padStart(2, '0')}-${String(k).padStart(3, '0')}`,
	p: gen(r),
	exact: exactAll,
	spec: []
}));
const entries = [...scenarios.map((x) => ({ ...x, p: norm(x.p), exact: true })), ...generated];
const programs = entries.map((e) => e.p);
// settle pending runs until none is left, so that the last observation of the model is settled
let results = runModel(programs);
for (let round = 0; round < 20; round++) {
	const open = programs.filter((p, k) => results[k].steps.at(-1).pending.length > 0);
	if (open.length === 0) break;
	for (const p of open) for (let k = 0; k < 8; k++) p.inputs.push({ pick: 0 });
	results = runModel(programs);
}
for (const [k, res] of results.entries()) {
	if (res.steps.at(-1).pending.length > 0) throw new Error(`program ${entries[k].id} does not settle`);
}

if (clean && fs.existsSync(out)) {
	for (const d of fs.readdirSync(out)) if (d.startsWith('gen-') || d.startsWith('scenario-')) fs.rmSync(path.join(out, d), { recursive: true });
}
fs.mkdirSync(out, { recursive: true });
entries.forEach(({ id, p, exact, spec, calls, aborted }, k) => {
	const name = `__formal_async_full_${id.replace(/-/g, '_')}`;
	const extra = [
		calls ? `\t\tassert.deepEqual(api.calls.filter((c) => ${JSON.stringify(calls)}.includes(c)), ${JSON.stringify(calls)}, 'evaluations');` : '',
		aborted ? `\t\tassert.deepEqual(api.aborted, ${JSON.stringify(aborted)}, 'aborted signals');` : ''
	].filter(Boolean).join('\n');
	const dir = path.join(out, id);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), component(p, name, false));
	fs.writeFileSync(path.join(dir, 'test.js'), clientTest(p, results[k], name, exact, spec, extra));
	fs.writeFileSync(path.join(dir, 'program.json'), JSON.stringify(p) + '\n');
	const sdir = path.join(out, `${id}-ssr`);
	fs.mkdirSync(sdir, { recursive: true });
	fs.writeFileSync(path.join(sdir, 'main.svelte'), component(p, name, true));
	fs.writeFileSync(path.join(sdir, 'test.js'), ssrTest(p, results[k]));
});
console.log(`wrote ${entries.length * 2} tests to ${path.relative(root, out)} (${scenarios.length} scenarios, each also rendered on the server and hydrated)`);
