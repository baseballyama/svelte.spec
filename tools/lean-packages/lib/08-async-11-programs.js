/**
 * Components and tests for programs of `svelte-model pkg-08-async-11` (tools/lean-packages/08-async-11.js).
 */

/** An expression: `['src', i]`, `['nod', k]`, `['lit', n]`, `['add' | 'mul', a, b]`, `['ite', c, a, b]`. @typedef {any[]} Expr */

/**
 * A program. The nodes are the reactions in the order of their creation:
 * - `sync`: `$derived.by` in the script, or `{@const}` inside a block;
 * - `asy`: `$derived(await q(...))` in the script or `{@const ... = await q(...)}`, or `{await q(...)}` with `as: 'await'`;
 * - `block`: `{#if ...}`; the nodes with `par: [block, 1]` are its content, those with `[block, 0]` its `{:else}` branch;
 * - `eff`: an effect, `as: 'user' | 'pre' | 'text'`.
 * With `sig` the evaluation calls `getAbortSignal()`.
 * @typedef {{ sources: number[], nodes: any[], inputs: any[] }} Program
 */

/** @param {Expr} e @returns {string} */
function js(e) {
	switch (e[0]) {
		case 'src': return `s${e[1]}`;
		case 'nod': return `n${e[1]}`;
		case 'lit': return String(e[1]);
		case 'add': return `(${js(e[1])} + ${js(e[2])})`;
		case 'mul': return `(${js(e[1])} * ${js(e[2])})`;
		default: return `(${js(e[1])} ? ${js(e[2])} : ${js(e[3])})`;
	}
}

/** The forms of the evaluations: `ev` for synchronous ones, `q` for async ones. */
const ev = (/** @type {any} */ n, /** @type {number} */ i) => `ev(${i}, () => ${js(n.expr)}${n.sig ? ', getAbortSignal()' : ''})`;
const q = (/** @type {any} */ n, /** @type {number} */ i) => `q(${i}, ${js(n.expr)}${n.sig ? ', getAbortSignal()' : ''})`;

/** The component of a program. @param {Program} p @param {string} api @returns {string} */
export function component(p, api) {
	const names = [...(p.inputs.some((i) => i.fork) ? ['fork'] : []), ...(p.nodes.some((n) => n.sig) ? ['getAbortSignal'] : [])];
	const content = (/** @type {number} */ b, /** @type {number} */ x, /** @type {string} */ tab) =>
		p.nodes.flatMap((n, i) => {
			const own = n.par ? n.par[0] === b && n.par[1] === x : b < 0;
			if (!own) return [];
			if (n.kind === 'sync') return b < 0 ? [] : [`${tab}{@const n${i} = ${ev(n, i)}}`];
			if (n.kind === 'asy') return n.as === 'await' ? [`${tab}<b>{await ${q(n, i)}}</b>`] : b < 0 ? [] : [`${tab}{@const n${i} = await ${q(n, i)}}`];
			if (n.kind === 'eff') return n.as === 'text' ? [`${tab}<u>{${ev(n, i)}}</u>`] : [];
			const alt = content(i, 0, tab + '\t');
			return [`${tab}{#if ${n.sig ? ev(n, i) : js(n.expr)}}`, ...content(i, 1, tab + '\t'), ...(alt.length ? [`${tab}{:else}`, ...alt] : []), `${tab}{/if}`];
		});
	return [
		'<script>',
		...(names.length ? [`\timport { ${names.join(', ')} } from 'svelte';`, ''] : []),
		...p.sources.map((v, i) => `\tlet s${i} = $state(${v});`),
		'',
		'\t// the evaluations with their signals and, for async ones, the function that settles them',
		'\tconst evals = [];',
		'\tfunction ev(node, value, signal) {',
		'\t\tconst e = { node, signal, value: value() };',
		'\t\tevals.push(e);',
		'\t\treturn e.value;',
		'\t}',
		'\tconst q = (node, value, signal) => new Promise((resolve) => evals.push({ node, signal, value, resolve }));',
		'',
		'\tfunction write(ws) {',
		'\t\tfor (const [i, v] of ws) {',
		...p.sources.map((_, i) => `\t\t\tif (i === ${i}) s${i} = v;`),
		'\t\t}',
		'\t}',
		`\tglobalThis.${api} = { evals, write${names.includes('fork') ? ', fork: (ws) => fork(() => write(ws))' : ''} };`,
		'',
		...p.nodes.flatMap((n, i) => {
			if (n.par) return [];
			if (n.kind === 'sync') return [`\tconst n${i} = $derived.by(() => ${ev(n, i)});`];
			if (n.kind === 'asy' && n.as !== 'await') return [`\tconst n${i} = $derived(await ${q(n, i)});`];
			if (n.kind === 'eff' && n.as !== 'text') return [`\t$effect${n.as === 'pre' ? '.pre' : ''}(() => void ${ev(n, i)});`];
			return [];
		}),
		'</script>',
		'',
		`<p>`,
		...content(-1, 1, '\t'),
		'</p>',
		''
	].join('\n');
}

/** The nodes whose value the component shows. */
export const visible = (/** @type {any} */ n) => (n.kind === 'asy' && n.as === 'await') || (n.kind === 'eff' && n.as === 'text');

const key = (/** @type {any[]} */ s) => `${s[0]}:${s[2]}`;

/**
 * The steps of the test: what the model says after the mount (the inputs up to the first content) and after every
 * later input. @param {Program} p @param {any[]} res @returns {any[]}
 */
export function steps(p, res) {
	/** @type {any[]} */
	const out = [];
	/** @type {any} */
	let acc = { settle: [], started: [], aborted: [] };
	for (const [k, r] of res.entries()) {
		const inp = k === 0 ? {} : p.inputs[k - 1];
		const logged = (/** @type {any[]} */ s) => p.nodes[s[0]].sig || p.nodes[s[0]].kind === 'asy' || p.nodes[s[0]].kind === 'eff';
		if ('pick' in inp && r.input) acc.settle.push([`${r.input[0]}:${r.input[2]}`, r.input[3]]);
		else if (k > 0 && !('pick' in inp)) acc.input = inp;
		acc.started.push(...r.starts.filter(logged).map(key));
		acc.aborted.push(...r.aborts.map(key));
		if (!r.shown) continue;
		const { settle, started, aborted, input } = acc;
		// in the mount, the script creates one async derived after the other
		if (out.length === 0) settle.sort((/** @type {any} */ a, /** @type {any} */ b) => parseInt(a[0]) - parseInt(b[0]));
		out.push({ ...(input ?? {}), ...(settle.length ? { settle } : {}), shown: r.values.filter((/** @type {any} */ v, /** @type {number} */ i) => v !== null && visible(p.nodes[i])).join(' '), started: started.sort(), aborted: aborted.sort() });
		acc = { settle: [], started: [], aborted: [] };
	}
	return out;
}

/** The test of a program. @param {{ spec: string[], description: string }} f @param {any[]} list @param {string} api @returns {string} */
export function test(f, list, api) {
	const has = (/** @type {string} */ s) => list.some((x) => s in x);
	return `// Generated by tools/lean-packages/08-async-11.js from the Lean model of the evaluations of reactions
// (formal/lean/SvelteAsync/Pkg08Async11*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * The first step is the mount. \`settle\`: the evaluations that settle, as \`node:value\`, with their outcomes;
 * \`shown\`: the values in the document; \`started\`, \`aborted\`: the evaluations that have started, those of deriveds
 * only if they have a signal, and those whose signal has been aborted.
 */
const steps = [
${list.map((s) => `\t${JSON.stringify(s)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(f.spec)},
	description: ${JSON.stringify(`${f.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],${f.isolate ? '\n\tisolate: true, // batches that other tests leave in the reference change the outcome of the commit' : ''}
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${api};
		const reported = new Set();
		let seen = 0;
		const key = (e) => \`\${e.node}:\${e.value}\`;${has('fork') ? '\n\t\tconst forks = [];' : ''}
		for (const [n, step] of steps.entries()) {
			const label = 'step ' + n;${has('update') ? '\n\t\t\tif (step.update) api.write(step.update);' : ''}${has('fork') ? '\n\t\t\tif (step.fork) forks.push(api.fork(step.fork));' : ''}${has('commit') ? "\n\t\t\tif ('commit' in step) forks[step.commit].commit().catch(() => {});" : ''}${has('discard') ? "\n\t\t\tif ('discard' in step) forks[step.discard].discard();" : ''}
			for (let k = 0; k < 8; k++) await tick();
			for (const [name, value] of step.settle ?? []) {
				const e = api.evals.findLast((e) => key(e) === name && e.resolve);
				assert.ok(e, label + ': pending evaluation ' + name);
				e.resolve(value);
				e.resolve = undefined;
				for (let k = 0; k < 8; k++) await tick();
			}
			const shown = [...target.querySelectorAll('b, u')].map((x) => x.textContent).join(' ');
			assert.equal(shown, step.shown, label + ': shown');
			const started = api.evals.slice(seen).filter((e) => e.signal || ${JSON.stringify(f.logged)}.includes(e.node));
			seen = api.evals.length;
			assert.deepEqual(started.map(key).sort(), step.started, label + ': started');
			const aborted = api.evals.filter((e) => e.signal?.aborted && !reported.has(e));
			for (const e of aborted) {
				reported.add(e);
				assert.ok(e.signal.reason instanceof Error, label + ': reason');
			}
			assert.deepEqual(aborted.map(key).sort(), step.aborted, label + ': aborted');
		}
		// leave no open batch behind${has('fork') ? '\n\t\tfor (const f of forks) f.discard();' : ''}
		for (let e; (e = api.evals.find((e) => e.resolve)); ) {
			e.resolve(e.value);
			e.resolve = undefined;
			for (let k = 0; k < 4; k++) await tick();
		}
	}
});
`;
}
