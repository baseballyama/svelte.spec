#!/usr/bin/env node
// Generates conformance tests from the row-08 model of the boundary tasks of the Lean model of
// asynchronous reactivity (SvelteAsync, files Row08Handle.lean and Row08HandleExe.lean;
// spec/93-annex-d-formal/09-async.md, sec-annex-d-async-row08-handle).
//
//   node tools/gen-lean-async-row08-handle-tests.js [--count 16] [--seed 1] [--out DIR] [--late]
//
// With `--late`, only tests that reach `lateHide` are kept (an input in which the boundary task of a
// failed boundary does nothing only because a boundary that failed in a later round of the same
// input encloses it; step 3.a is modelled with the failed boundaries at the end of the input).
//
// The model runs through `svelte-model async-row08-handle` (or the front end
// `tools/lean-async-row08-handle-run.lean`, through `lake env lean --run`, used here so that the
// executable is never older than the sources). Components are those of
// tools/gen-lean-async-row08b-tests.js mode `nest` (nested `<svelte:boundary>` blocks, some with a
// `pending` snippet, await expressions whose promises the test settles or rejects), where every
// boundary has ECMAScript values for its properties `onerror` and `failed`: a function or a
// snippet, or undefined (no attribute), `null`, `false` or `0`. A boundary is able to handle errors
// when one of them is truthy (svelte-boundary.able). The `failed` snippet renders the message of the
// error it receives and the type of its second argument; `onerror` records its call, the message
// of the error, the type of its second argument, and whether, at the time of the call, the content
// of the boundary is still in the DOM and its `failed` snippet already is.
//
// After every input, the test checks that the DOM is the model's (`domH`: the `failed` snippets with
// their arguments), and that the calls of `onerror` made during the input are the model's
// (`row08_handle_onerror`, `row08_handle_called`), each made once (`row08_handle_once`) after the
// content was removed and before the `failed` snippet was rendered (`row08_handle_order`,
// `row08_handle_render`). The inputs compared stop as in tools/gen-lean-async-row08b-tests.js, and
// also before an input after which a boundary that failed handles more than one expression whose
// committed outcome is a rejection (`multiErr`: which error it takes depends on the order in which
// the runtime meets them). An input in which the `onerror` of a boundary that is not undefined or
// null is not callable (`false`, `0`) is the last one compared: the call throws a TypeError, which
// is passed to the innermost enclosing boundary able to handle errors (`row08_handle_throw`); the
// test checks only that the `failed` snippet of the boundary is not rendered and, when that enclosing
// boundary has a function `onerror` and is not destroyed, that it receives a TypeError (the model
// does not follow the specification after it). When no boundary encloses it, the TypeError would be
// thrown out of the flush, and the test stops before that input.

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
const count = Number(opt('count', 16));
const seed = Number(opt('seed', 1));
const out = path.resolve(opt('out', path.join(root, 'tests/suite/90-formal-async-row08-handle')));
const onlyLate = args.includes('--late');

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
function runModel(programs) {
	if (!built) {
		execFileSync('lake', ['build', 'SvelteAsync.Row08HandleExe'], { cwd: lean, stdio: ['ignore', 'ignore', 'inherit'] });
		built = true;
	}
	const res = execFileSync('lake', ['env', 'lean', '--run', '../../tools/lean-async-row08-handle-run.lean'], {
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

// the values of `onerror` and `failed` of a boundary: able to handle errors when one is truthy
// (svelte-boundary.able); with `onerror={false}` or `onerror={0}` and a `failed` snippet, the
// boundary is able to handle errors and the call of `onerror` throws a TypeError
// (svelte-boundary.onerror-throws, `row08_handle_throw`)
const KINDS = [
	[0.28, { onerror: 'fn', failed: 'snippet' }],
	[0.13, { onerror: 'undefined', failed: 'snippet' }],
	[0.11, { onerror: 'fn', failed: 'undefined' }],
	[0.07, { onerror: 'fn', failed: 'false' }],
	[0.05, { onerror: 'fn', failed: 'null' }],
	[0.08, { onerror: 'null', failed: 'false' }],
	[0.05, { onerror: 'false', failed: '0' }],
	[0.05, { onerror: 'false', failed: 'snippet' }],
	[0.04, { onerror: '0', failed: 'snippet' }],
	[0.14, { onerror: 'undefined', failed: 'undefined' }]
];
const truthy = (v) => v === 'fn' || v === 'snippet';

/** a random program of `async-full` with nested boundaries (as tools/gen-lean-async-row08b-tests.js) */
function gen(r) {
	const int = (n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const nD = int(3);
	const nB = 2 + int(4);
	const nAT = 1 + int(3);
	const expr = (maxDer, depth) => {
		const leaf = () => {
			const x = r();
			if (maxDer > 0 && x < 0.55) return { der: int(maxDer) };
			return { src: int(nS) };
		};
		if (depth <= 0) return leaf();
		const k = r();
		if (k < 0.4) return leaf();
		if (k < 0.8) return { add: [expr(maxDer, depth - 1), expr(maxDer, depth - 1)] };
		if (k < 0.9) return { add: [expr(maxDer, depth - 1), { lit: 1 + int(5) }] };
		return { ite: [expr(maxDer, depth - 1), expr(maxDer, depth - 1), expr(maxDer, depth - 1)] };
	};
	const deriveds = Array.from({ length: nD }, (_, k) => expr(k, 2));
	const boundaries = [{}];
	for (let B = 1; B <= nB; B++) {
		const parent = int(B);
		const pending = B === 1 || r() < 0.6;
		let x = r();
		let props = KINDS[KINDS.length - 1][1];
		for (const [w, k] of KINDS) {
			if (x < w) {
				props = k;
				break;
			}
			x -= w;
		}
		boundaries.push({ parent, pending, ...props });
	}
	const unit = (B) => (B === 0 || boundaries[B].pending ? B : unit(boundaries[B].parent));
	const units = Array.from({ length: nB }, (_, k) => k + 1).filter((B) => unit(B) !== 0);
	const place = () => units[int(units.length)];
	const asyncs = [];
	for (let j = 0; j < nAT; j++) asyncs.push({ expr: expr(nD, 2), sig: false, gate: [], boundary: place() });
	const content = boundaries.map(() => []);
	for (let i = 0; i < nS; i++) content[0].push(b({ tag: { src: i } }));
	const nTags = int(3);
	for (let k = 0; k < nTags; k++) content[place()].push(b({ tag: expr(nD, 1) }));
	asyncs.forEach((a, j) => content[a.boundary].push(r() < 0.4 ? { el: 'span', children: [b({ await: j })] } : b({ await: j })));
	const tree = (B) => {
		const kids = [...content[B]];
		for (let C = 1; C <= nB; C++) if (boundaries[C].parent === B) kids.push({ boundary: C, children: [tree(C)] });
		return B === 0 ? kids : { el: 'div', b: B, children: kids };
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

const VALUE = { null: 'null', false: 'false', 0: '0' };

function markup(p, nodes) {
	return nodes
		.map((n) => {
			if ('tag' in n) return `{${js(n.tag)}}`;
			if ('await' in n) return `{await q(${n.await}, ${js(p.asyncs[n.await].expr)})}`;
			if ('el' in n) return `<${n.el}${n.b ? ` data-b="${n.b}"` : ''}>${markup(p, n.children)}</${n.el}>`;
			const B = n.boundary;
			const { onerror, failed, pending } = p.boundaries[B];
			let attrs = '';
			if (onerror === 'fn') attrs += ` onerror={(e, reset) => onerr(${B}, e, reset)}`;
			else if (onerror in VALUE) attrs += ` onerror={${VALUE[onerror]}}`;
			if (failed in VALUE) attrs += ` failed={${VALUE[failed]}}`;
			const snippets =
				(pending ? `{#snippet pending()}<i>p${B}</i>{/snippet}` : '') +
				(failed === 'snippet'
					? `{#snippet failed(e, reset)}<i data-f="${B}">f${B}:{e.message}:{typeof reset}</i>{/snippet}`
					: '');
			return `<svelte:boundary${attrs}>${markup(p, n.children)}${snippets}</svelte:boundary>`;
		})
		.join('');
}

/** the HTML of the model's DOM tokens (`fail:B`: boundary B has failed; its `failed` snippet, with
 * the argument of `snips`, when `failed` is a snippet, and nothing otherwise) */
function html(p, o) {
	const dom = o.dom;
	if (dom === null) return '';
	const args = new Map(o.snips.map(([B, v]) => [B, v]));
	let i = 0;
	const walk = (nodes) => {
		let s = '';
		for (const n of nodes) {
			if ('tag' in n || 'await' in n) s += dom[i++].slice(2);
			else if ('el' in n) {
				i++;
				s += `<${n.el}${n.b ? ` data-b="${n.b}"` : ''}>${walk(n.children)}</${n.el}>`;
				i++;
			} else if (dom[i] === `fail:${n.boundary}`) {
				i++;
				if (p.boundaries[n.boundary].failed === 'snippet') {
					if (!args.has(n.boundary)) throw new Error(`no argument for the failed snippet of ${n.boundary}`);
					s += `<i data-f="${n.boundary}">f${n.boundary}:${args.get(n.boundary)}:function</i>`;
				} else if (args.has(n.boundary)) throw new Error(`argument for a boundary without failed snippet`);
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

function component(p, name) {
	const lines = ['<script>'];
	p.sources.forEach((v, i) => lines.push(`\tlet s${i} = $state(${v});`));
	p.deriveds.forEach((e, k) => lines.push(`\tlet d${k} = $derived(${js(e)});`));
	lines.push(
		'',
		'\tconst pending = [];',
		'\tconst calls = [];',
		'',
		'\tfunction q(j, request) {',
		'\t\tconst key = `${j}:${request}`;',
		'\t\treturn new Promise((resolve, reject) => pending.push({ key, resolve, reject }));',
		'\t}',
		'',
		'\t// a call of `onerror`: the boundary, the message of the error, the type of the second argument,',
		'\t// whether the content of the boundary is still in the DOM, whether its failed snippet is',
		'\tfunction onerr(B, e, reset) {',
		'\t\tcalls.push([B, e.message, typeof reset, document.querySelector(`[data-b="${B}"]`) !== null, document.querySelector(`[data-f="${B}"]`) !== null, e instanceof TypeError]);',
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
		'\t\tresolve(key, value) {',
		'\t\t\tconst hits = pending.filter((p) => p.key === key);',
		'\t\t\tfor (const p of hits) {',
		'\t\t\t\tpending.splice(pending.indexOf(p), 1);',
		'\t\t\t\tif (value < 0) p.reject(new Error(String(value)));',
		'\t\t\t\telse p.resolve(value);',
		'\t\t\t}',
		'\t\t\treturn hits.length;',
		'\t\t}',
		'\t};',
		'</script>',
		'',
		markup(p, p.template),
		''
	);
	return lines.join('\n');
}

/** the actions of the inputs, with the observation after each */
const actions = (p, res) =>
	p.inputs.map((input, n) => {
		const o = res.steps[n];
		let action = null;
		if ('update' in input) action = { update: input.update };
		else if (o.resolved) action = { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] };
		return { action, o };
	});

const onerrors = (o) => o.log.filter((e) => e[0] === 'onerror').map((e) => [e[1], String(e[2])]).sort((x, y) => x[0] - y[0]);

function steps(p, res, id) {
	const out = [];
	if (!res.nestOk) throw new Error(`${id}: the template does not place a boundary under its parent`);
	const check = (o) => {
		if (!o.ok) throw new Error(`${id}: destroyed work left, against row08_fail_withdrawn`);
		if (o.marksOk === false) throw new Error(`${id}: marks shown are not the visible marks, against row08_nest_dom`);
		if (!o.agree) throw new Error(`${id}: the machines disagree, against hstep_z`);
	};
	check(res.mount);
	if (res.mount.uncaught || res.mount.log.length > 0) return null;
	let prev = res.mount;
	for (const { action, o } of actions(p, res)) {
		check(o);
		// the root has failed: the rejection is thrown out of the flush (async.error.no-boundary)
		if (o.uncaught) break;
		// which error a boundary takes when it handles several rejections of the same input
		if (o.multiErr) break;
		if (action !== null && 'update' in action && prev.sharedDer) break;
		prev = o;
		if (o.resolved && o.resolved[2] < -1000000000) break;
		if (o.heldBatch || o.asyncOverlap || o.asyncOverlapPre || o.superseded || o.depsDiffer || o.mergeView) break;
		// a call of a non-callable `onerror` throws (row08_handle_throw): the last input compared
		const thrown = o.log.filter((e) => e[0] === 'throwOn');
		if (thrown.length > 0) {
			if (action === null || thrown.some((e) => e[2] === 0)) break;
			const failedNow = new Set(o.failed);
			const destroyed = (C) => C !== 0 && (failedNow.has(C) || destroyed(p.boundaries[C].parent));
			const step = {
				action,
				noSnippet: thrown.map((e) => e[1]),
				typeError: [...new Set(thrown.map((e) => e[2]))].filter(
					(T) => p.boundaries[T].onerror === 'fn' && !destroyed(T)
				)
			};
			Object.defineProperty(step, 'o', { value: o, enumerable: false });
			out.push(step);
			break;
		}
		if (action !== null) {
			const step = { action, html: html(p, o), onerror: onerrors(o) };
			Object.defineProperty(step, 'o', { value: o, enumerable: false });
			out.push(step);
		} else if (o.log.length > 0) throw new Error(`${id}: actions without an input`);
	}
	return out;
}

/** the requirements a test exercises, from the kinds of the boundaries that fail */
function spec(p, st) {
	const ids = new Set(['async.error.boundary', 'sec-boundaryhandleerrornow', 'sec-boundaryfail', 'svelte-boundary.remove-content', 'svelte-boundary.able']);
	const handler = (C) => (C === 0 || truthy(p.boundaries[C].onerror) || truthy(p.boundaries[C].failed) ? C : handler(p.boundaries[C].parent));
	for (const s of st) {
		for (const e of s.o.log) {
			if (e[0] === 'throwOn') ids.add('svelte-boundary.onerror-throws');
			if (e[0] === 'onerror') ids.add('svelte-boundary.onerror');
			if (e[0] === 'render') ids.add('svelte-boundary.failed');
			if (e[0] === 'remove') {
				const B = e[1];
				const k = p.boundaries[B];
				if (k.failed !== 'snippet') ids.add(k.failed === 'undefined' ? 'svelte-boundary.onerror-only' : 'svelte-boundary.failed-falsy');
				if (p.asyncs.some((a) => a.boundary !== B && handler(a.boundary) === B)) {
					ids.add('svelte-boundary.nested');
					ids.add('svelte-boundary.no-handler');
				}
			}
		}
	}
	return [...ids].sort();
}

function test(p, res, name, st) {
	return `import { defineTest } from '#harness';

// Generated by tools/gen-lean-async-row08-handle-tests.js from the row-08 model of the boundary tasks
// of the Lean model SvelteAsync (sec-annex-d-async-row08-handle): \`steps\` are the inputs of the model
// (\`async-row08-handle\`; a negative outcome is a rejection, an Error whose message is the outcome),
// with the DOM after each, where a failed boundary whose \`failed\` property is a snippet shows it
// with the message of the error it took, and the calls of \`onerror\` of the input as
// [boundary, message], in the order of the boundaries.
const steps = ${JSON.stringify(st)};
const mount = ${JSON.stringify(html(p, res.mount))};

export default defineTest({
	spec: ${JSON.stringify(spec(p, st))},
	description: 'Generated from the row-08 model of the boundary tasks of the Lean model of asynchronous reactivity: a boundary is able to handle errors when its onerror or failed property is truthy; the innermost such boundary takes a rejection; its content is removed, then onerror, when it is not undefined or null, is called once with the error and a reset function, then the failed snippet, when failed is truthy, is rendered with the same error and a reset function; nothing is rendered when failed is falsy',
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
		assert.deepEqual(api.calls, [], 'mount: onerror');
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			const before = api.calls.length;
			if (action.update) api.update(action.update);
			else api.resolve(...action.resolve);
			await settle();
			const label = \`step \${n}: \${JSON.stringify(action)}\`;
			const calls = api.calls.slice(before);
			if (step.noSnippet) {
				// the call of a non-callable onerror throws a TypeError: no failed snippet, and the
				// innermost enclosing boundary able to handle errors takes the TypeError
				for (const B of step.noSnippet)
					assert.equal(target.querySelector(\`[data-f="\${B}"]\`), null, label + ': no failed snippet of ' + B);
				for (const T of step.typeError)
					assert.ok(calls.some((c) => c[0] === T && c[5] === true), label + ': onerror of ' + T + ' receives a TypeError');
				break;
			}
			assert.deepEqual(calls.map((c) => [c[0], c[1]]).sort((x, y) => x[0] - y[0]), step.onerror, label + ': onerror calls');
			for (const c of calls) {
				assert.equal(c[2], 'function', label + ': onerror of ' + c[0] + ' receives a reset function');
				assert.equal(c[3], false, label + ': the content of ' + c[0] + ' is removed before onerror');
				assert.equal(c[4], false, label + ': the failed snippet of ' + c[0] + ' is rendered after onerror');
			}
			assert.htmlEqual(target.innerHTML, step.html, label + ': DOM');
		}
	}
});
`;
}

// ---------------------------------------------------------------------------------------------

const r = rng(seed * 7919 + 17);
const pad = (k) => String(k).padStart(3, '0');
const sd = String(seed).padStart(2, '0');

const cands = Array.from({ length: count * 12 }, (_, k) => {
	const p = gen(r);
	p.inputs = p.inputs.map((i) => ('pick' in i && r() < 0.35 ? { reject: i.pick } : i));
	return { id: `handle-${sd}-${pad(k)}`, p };
});
const res = runModel(cands.map((x) => x.p));

fs.rmSync(out, { recursive: true, force: true });
fs.mkdirSync(out, { recursive: true });
const nameOf = (id) => `__formal_async_row08_handle_${id.replace(/-/g, '_')}`;
let n = 0;
const lateTests = [];
const thrownTests = [];
let calls = 0;
let falsy = 0;
cands.forEach(({ id, p }, k) => {
	if (n >= count) return;
	const st = steps(p, res[k], id);
	// kept when a boundary fails
	if (st === null || !st.some((s) => s.o.log.some((e) => e[0] === 'remove'))) return;
	if (onlyLate && !st.some((s) => s.o.lateHide)) return;
	const dir = path.join(out, id);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), component(p, nameOf(id)));
	fs.writeFileSync(path.join(dir, 'test.js'), test(p, res[k], nameOf(id), st));
	fs.writeFileSync(path.join(dir, 'program.json'), JSON.stringify(p) + '\n');
	n++;
	if (st.some((s) => s.o.lateHide)) lateTests.push(id);
	if (st.some((s) => s.noSnippet)) thrownTests.push(id);
	calls += st.reduce((a, s) => a + (s.onerror ? s.onerror.length : 0), 0);
	if (st.some((s) => s.o.log.some((e) => e[0] === 'remove' && p.boundaries[e[1]].failed !== 'snippet'))) falsy++;
});
const multi = res.filter((x) => [x.mount, ...x.steps].some((o) => o.multiErr)).length;
const late = res.filter((x) => [x.mount, ...x.steps].some((o) => o.lateHide)).length;
const thrownAll = res.filter((x) => [x.mount, ...x.steps].some((o) => o.log.some((e) => e[0] === 'throwOn'))).length;

const uncaught = res.filter((x) => [x.mount, ...x.steps].some((o) => o.uncaught)).length;
console.log(`wrote ${n} tests to ${path.relative(root, out)} (${calls} onerror calls compared, ${falsy} tests where a boundary without failed snippet fails, ${thrownTests.length} that end with a throwing onerror, ${lateTests.length} with lateHide${lateTests.length ? ': ' + lateTests.join(' ') : ''}; of ${res.length} candidates, ${multi} reach multiErr, ${uncaught} an uncaught error, where the tests stop, ${thrownAll} a throwing onerror and ${late} lateHide)`);
