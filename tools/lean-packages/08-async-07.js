#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-07) for blocks that create and destroy
 * async content, from the Lean model formal/lean/SvelteAsync/Pkg08Async07*.lean (`svelte-model
 * pkg-08-async-07`). Each program is a template with `{#if}`, `{#each}`, `{#await}` and boundaries and a
 * list of inputs (updates and settlements); the model gives the DOM, the evaluations that start, the
 * signals that are aborted and the runs of the effects after each input, and the server render.
 *
 *   node tools/lean-packages/08-async-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { FAMILIES, SERVER } from './lib/08-async-07-programs.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '08-async-07';
const OUT = path.join(ROOT, 'tests', 'suite', `90-formal-pkg-${KEY}`);
const MODEL = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/** @param {any} input */
function runModel(input) {
	const out = execFileSync(MODEL, [`pkg-${KEY}`], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 });
	return JSON.parse(out);
}

/** The JavaScript source of an expression. @param {any} e @returns {string} */
function js(e) {
	if ('lit' in e) return String(e.lit);
	if ('src' in e) return `s${e.src}`;
	if ('der' in e) return `d${e.der}`;
	if ('loc' in e) return `it${e.loc}`;
	return `(${js(e.add[0])} + ${js(e.add[1])})`;
}

/**
 * The markup of a template. `depth` is the number of enclosing items; `{loc: 0}` is the innermost one.
 * @param {any[]} nodes @param {number} depth @returns {string}
 */
function markup(nodes, depth) {
	/** @param {any} e @returns {any} */
	const at = (e) => ('loc' in e ? { loc: depth - 1 - e.loc } : 'add' in e ? { add: e.add.map(at) } : e);
	/** An empty else clause is left out (sec-annex-f-each-empty-else). @param {any[]} e */
	const orElse = (e) => (e.length ? `{:else}${markup(e, depth)}` : '');
	/** @param {any} n */
	const call = (n) => `await q(${n.id}, ${js(at(n.req))}${n.sig ? ', true' : ''})`;
	return nodes
		.map((n) => {
			if ('tag' in n) return `<b>{${js(at(n.tag))}}</b>`;
			// the request and the signal are those of a derived that only the async expression reads; for the model,
			// the derived is part of the expression
			if (n.aexp?.derived)
				return `{@const own${n.aexp.id} = own(${js(at(n.aexp.req))})}<u>{await q(${n.aexp.id}, own${n.aexp.id}.request, own${n.aexp.id}.signal)}</u>`;
			if ('aexp' in n) return `<u>{${call(n.aexp)}}</u>`;
			if ('if' in n) return `{#if ${js(at(n.if))}}${markup(n.then, depth)}${orElse(n.else)}{/if}`;
			if ('each' in n)
				return `{#each items(${js(at(n.each))}) as it${depth}${n.keyed ? ` (it${depth})` : ''}}${markup(n.body, depth + 1)}${orElse(n.else)}{/each}`;
			if ('awb' in n)
				return `{#await ${call(n.awb)}${n.awb.bare ? ' then v}' : '}<i>pending</i>{:then v}'}<i>then {v}</i>{:catch e}<i>catch {e.message}</i>{/await}`;
			if ('boundary' in n)
				return `<svelte:boundary><div>${markup(n.children, depth)}</div>${n.pending ? '{#snippet pending()}<i>p</i>{/snippet}' : ''}</svelte:boundary>`;
			if ('effect' in n) return `<Effect id={${n.effect}} v={${js(at(n.value))}} />`;
			if ('count' in n) return '<s>{$effect.pending()}</s>';
			throw new Error(JSON.stringify(n));
		})
		.join('');
}

/** @param {string} name @param {any} p */
function source(name, p) {
	const text = markup(p.template, 0);
	return [
		'<script>',
		`\timport { getAbortSignal${p.unmount ? ', unmount' : ''} } from 'svelte';`,
		...(text.includes('<Effect') ? ["\timport Effect from './Effect.svelte';"] : []),
		'',
		...p.sources.map((/** @type {number} */ v, /** @type {number} */ i) => `\tlet s${i} = $state(${v});`),
		...(p.deriveds ?? []).map((/** @type {any} */ e, /** @type {number} */ i) => `\tlet d${i} = $derived(${js(e)});`),
		'',
		'\t// every evaluation of an async expression: [expression, request], and its promise',
		'\tconst calls = [];',
		'',
		'\tfunction q(id, request, sig = false) {',
		`\t\tconst signal = ${text.includes('own(') ? 'sig === true ? getAbortSignal() : sig' : 'sig ? getAbortSignal() : null'};`,
		'\t\treturn new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject, signal }));',
		'\t}',
		...(text.includes('own(') ? ['', '\t// the value of a derived that requests its own signal', '\tconst own = (request) => ({ request, signal: getAbortSignal() });'] : []),
		'',
		"\t// the digits of n: a collection with one item for each",
		"\tconst items = (n) => (n ? [...String(n)].map(Number) : []);",
		'',
		`\tglobalThis.${global(name)} = {`,
		'\t\tcalls,',
		...(p.unmount ? ['\t\tunmount,'] : []),
		'\t\tupdate(writes) {',
		'\t\t\tfor (const [i, v] of writes) {',
		...p.sources.map((/** @type {number} */ _, /** @type {number} */ i) => `\t\t\t\tif (i === ${i}) s${i} = v;`),
		'\t\t\t}',
		'\t\t}',
		'\t};',
		'</script>',
		'',
		text,
		''
	].join('\n');
}

const EFFECT = `<script>
	let { id, v } = $props();
	$effect(() => {
		console.log(id + ':' + v);
	});
</script>
`;

/** @param {string} name */
const global = (name) => `__formal_pkg_08_async_07_${name.replaceAll('-', '_')}`;

const HEADER = `// Generated by tools/lean-packages/${KEY}.js from the Lean model of blocks with async content
// (formal/lean/SvelteAsync/Pkg08Async07*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @param {any} v */
const q = (v) => JSON.stringify(v);

/**
 * The markup that the DOM tokens of the model stand for. `bare`: the await blocks have no pending branch, and show
 * nothing instead of it.
 * @param {any[] | null} toks @param {boolean} [bare]
 */
function html(toks, bare = false) {
	return (toks ?? [])
		.map((t) => {
			if (t === 'open') return '<div>';
			if (t === 'close') return '</div>';
			if (t === 'snippet') return '<i>p</i>';
			if ('tag' in t) return `<b>${t.tag}</b>`;
			if ('val' in t) return `<u>${t.val}</u>`;
			if ('count' in t) return `<s>${t.count}</s>`;
			if ('await' in t) return bare && t.await === 'pending' ? '' : `<i>${t.await}</i>`;
			throw new Error(JSON.stringify(t));
		})
		.join('');
}

/** Whether the await blocks of a program have no pending branch (all of them or none). @param {any} p */
const isBare = (p) => JSON.stringify(p.template).includes('"bare":true');

/** @param {any} s @param {boolean} [bare] */
const obs = (s, bare) => ({ html: html(s.dom, bare), calls: s.calls.map(String).sort(), aborted: s.aborted.map(String).sort(), effects: [...s.effects].sort() });

/** The end of a test that unmounts the component: then every promise rejects. @param {any} s */
const unmountCheck = (s) => `
		await api.unmount(instance);
		await check('unmount', ${q(obs(s))});
		for (const call of api.calls) call.reject(new Error('after unmount'));
		await check('outcomes after unmount', { html: '', calls: [], aborted: [], effects: [] });`;

/** @param {any} f @param {string} name @param {any} p @param {any} res */
function clientTest(f, name, p, res) {
	return `${HEADER}
/**
 * After the mount and after each input: the DOM, the evaluations \`[expression, request]\` that started (their
 * order is implementation-defined), the evaluations \`[expression, request, n]\` whose signal was aborted, and
 * the runs \`id:value\` of the \`$effect\`s, sorted. An input is an update \`[source, value][]\`, or the settlement
 * \`[expression, request, n, value]\` of the promise of the n-th evaluation; a negative value is a rejection.
 */
const mount = ${q(obs(res.mount, isBare(p)))};
const steps = [
${res.steps.map((/** @type {any} */ s, /** @type {number} */ i) => `\t${q({ ...p.inputs[i], ...obs(s, isBare(p)) })}`).join(',\n')}
];

export default defineTest({
	spec: ${q(f.spec)},
	description: ${q(p.description + ' (generated from the Lean model)')},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs${p.unmount ? ', instance' : ''} }) {
		const api = globalThis.${global(name)};
		const same = (key) => api.calls.filter((c) => String(c.key) === String(key));
		const nth = (call) => same(call.key).indexOf(call);
		let started = 0;
		const aborted = new Set();
		const check = async (label, expected) => {
			for (let k = 0; k < 8; k++) await tick();
			assert.htmlEqual(target.innerHTML, expected.html, label + ': DOM');
			assert.deepEqual(api.calls.slice(started).map((c) => String(c.key)).sort(), expected.calls, label + ': evaluations');
			started = api.calls.length;
			const now = api.calls.filter((c) => c.signal?.aborted && !aborted.has(c));
			for (const c of now) aborted.add(c);
			assert.deepEqual(now.map((c) => String([...c.key, nth(c)])).sort(), expected.aborted, label + ': aborted signals');
			assert.deepEqual(logs.splice(0).sort(), expected.effects, label + ': effects');
		};
		await check('mount', mount);
		for (const [n, step] of steps.entries()) {
			if (step.update) api.update(step.update);
			else {
				const [id, request, n, value] = step.settle;
				const call = same([id, request])[n];
				if (value < 0) call.reject(new Error(String(value)));
				else call.resolve(value);
			}
			await check('step ' + n + ': ' + JSON.stringify(step.update ?? step.settle), step);
		}${p.unmount ? unmountCheck(res.unmount) : ''}
	}
});
`;
}

/** @param {any} p */
function serverSource(p) {
	return [
		'<script>',
		'\tlet { q } = $props();',
		...p.sources.map((/** @type {number} */ v, /** @type {number} */ i) => `\tlet s${i} = $state(${v});`),
		"\tconst items = (n) => (n ? [...String(n)].map(Number) : []);",
		'</script>',
		'',
		markup(p.template, 0),
		''
	].join('\n');
}

/** @param {any} p @param {any} res */
function serverTest(p, res) {
	return `${HEADER}
/** The evaluations \`[expression, request]\`. The promises of the \`stuck\` expressions never settle. */
const started = ${q(res.calls.map(String).sort())};
const stuck = ${q(p.stuck)};
const calls = [];

export default defineTest({
	spec: ${q(p.spec)},
	description: ${q(p.description + ' (generated from the Lean model)')},
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	props: {
		q(id, request) {
			calls.push([id, request]);
			return stuck.includes(id) ? new Promise(() => {}) : Promise.resolve(1000 + request);
		}
	},
	html: ${q(html(res.dom, isBare(p)))},

	testServer({ assert }) {
		assert.deepEqual(calls.map(String).sort(), started, 'evaluations');
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
const programs = FAMILIES.flatMap((f) => f.programs.map((/** @type {any} */ p, /** @type {number} */ i) => ({ f, p, name: `${f.name}-${String(i).padStart(2, '0')}` })));
for (const [i, res] of runModel(programs.map(({ p }) => ({ mode: 'client', ...p }))).entries()) {
	const { f, p, name } = programs[i];
	files.set(`${name}/main.svelte`, source(name, p));
	if (files.get(`${name}/main.svelte`)?.includes('<Effect')) files.set(`${name}/Effect.svelte`, EFFECT);
	files.set(`${name}/test.js`, clientTest(f, name, p, res));
}
for (const [i, res] of runModel(SERVER.map((p) => ({ mode: 'server', ...p }))).entries()) {
	const p = SERVER[i];
	const name = `server-${String(i).padStart(2, '0')}`;
	files.set(`${name}/main.svelte`, serverSource(p));
	files.set(`${name}/test.js`, serverTest(p, res));
}

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${programs.length + SERVER.length} tests`);
}
