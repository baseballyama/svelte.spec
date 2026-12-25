#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-03) for the calls of transition
 * functions from the Lean model: `svelte-model transition-calls`
 * (formal/lean/SvelteRender/Pkg13Transitions03*.lean).
 *
 * A scenario is a template of elements with transition directives in if, each and key blocks, with state
 * variables (conditions, collections, function references, values of parameters), deriveds of the root
 * component and deriveds of a component whose content is one element, transition functions (which return
 * configurations, deferred configurations, or throw), and steps: flushes that write variables and animation
 * frames. The component and the input of the model are written from the same description.
 *
 * After each step the test compares the calls of transition functions (the element, the
 * function, the number of arguments, the second and third argument, whether the element is in the document,
 * and for an object whether it is new and empty) and of deferred configurations, which come after them (their order among themselves is
 * implementation-defined, Annex E), the transition events
 * of each element with their clock times, and the elements in the document.
 *
 * Families: hand-written scenarios, one or two for each requirement (see SCENARIOS), and random-*: random
 * templates and steps.
 *
 *   node tools/lean-packages/13-transitions-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-13-transitions-03';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/**
 * @typedef {{ in?: boolean, out?: boolean, global?: boolean, fn: number, par?: number }} Dir
 * @typedef {{ el: number, dirs: Dir[], kids?: Node_[], own?: boolean } | { if: number, var: number, kids: Node_[] } | { each: number, var: number, body: Node_[] } | { key: number, var: number, kids: Node_[] }} Node_
 * @typedef {{ lit: number[] } | { src: number } | { der: number } | { loc: number } | { add: [Exp, Exp] }} Exp
 * @typedef {{ kind: 'fn' | 'val' | 'cond' | 'list', init: number[] }} Var
 * @typedef {{ name: string, spec: string[], description: string, prog: Node_[], vars: Var[], raws: any[], fns: any[][], pars?: Exp[], globs?: Exp[], locs?: Exp[], steps: any[], boundary?: boolean, warnings?: string[] }} Scenario
 */

// ---- values and expressions ----------------------------------------------------------------------
/** `[]` is undefined, `[0]` null, `[n + 1]` the number n, any other list an array. @param {number[]} v */
const jsVal = (v) => (v.length === 0 ? 'undefined' : v.length > 1 ? JSON.stringify(v) : v[0] === 0 ? 'null' : String(v[0] - 1));
/** The value of a variable in the component. @param {Var} v @param {number[]} x */
const jsVar = (v, x) => (v.kind === 'fn' ? `f${x[0]}` : v.kind === 'cond' ? String(x.length > 0) : v.kind === 'list' ? JSON.stringify(x) : jsVal(x));
/** @param {Exp} e @param {string} g @returns {string} */
function jsExp(e, g) {
	if ('lit' in e) return jsVal(e.lit);
	if ('src' in e) return `${g}v${e.src}`;
	if ('der' in e) return `${g}d${e.der}`;
	if ('loc' in e) return `l${e.loc}`;
	return `${jsExp(e.add[0], g)} + ${jsExp(e.add[1], g)}`;
}
/** @param {Exp} e @returns {number[]} */
const locsOf = (e) => ('loc' in e ? [e.loc] : 'add' in e ? e.add.flatMap(locsOf) : []);

const EVENTS = ['introstart', 'introend', 'outrostart', 'outroend'].map((e) => `on${e}={event}`).join(' ');

/** The component of a scenario. @param {Scenario} s @returns {Record<string, string>} */
function sources(s) {
	/** @type {Record<string, string>} */
	const out = {};
	/** @param {Dir} d @param {string} g */
	const directive = (d, g) =>
		`${d.in && d.out ? 'transition' : d.in ? 'in' : 'out'}:${g}v${d.fn}${d.global ? '|global' : ''}${d.par === undefined ? '' : `={${jsExp(/** @type {Exp[]} */ (s.pars)[d.par], g)}}`}`;
	/** @param {Node_[]} ns @param {string} path @param {string} tab @returns {string} */
	const nodes = (ns, path, tab) =>
		ns
			.map((n) => {
				const kids = (/** @type {Node_[]} */ k, /** @type {string} */ p) => (k.length ? `\n${nodes(k, p, tab + '\t')}\n${tab}` : '');
				if ('el' in n) {
					const id = path ? `{\`e${n.el}${path}\`}` : `"e${n.el}"`;
					if (n.own) {
						// the element is the content of a component of its own, with the deriveds that its parameters read
						const used = [...new Set(n.dirs.flatMap((d) => (d.par === undefined ? [] : locsOf(/** @type {Exp[]} */ (s.pars)[d.par]))))];
						out[`E${n.el}.svelte`] =
							`<script>\n\timport { event } from './trace.js';\n\n\tlet { id, g } = $props();\n` +
							used.map((l) => `\tconst l${l} = $derived(${jsExp(/** @type {Exp[]} */ (s.locs)[l], 'g.')});\n`).join('') +
							`</script>\n\n<p {id} ${n.dirs.map((d) => directive(d, 'g.')).join(' ')} ${EVENTS}>own</p>\n`;
						return `${tab}<E${n.el} id=${id} {g} />`;
					}
					return `${tab}<div id=${id} ${n.dirs.map((d) => directive(d, '')).join(' ')} ${EVENTS}>${kids(n.kids ?? [], path)}</div>`;
				}
				if ('if' in n) return `${tab}{#if v${n.var}}${kids(n.kids, path)}{/if}`;
				if ('key' in n) return `${tab}{#key v${n.var}}${kids(n.kids, `${path}-\${v${n.var}_()}`)}{/key}`;
				return `${tab}{#each v${n.var} as k${n.each} (k${n.each})}${kids(n.body, `${path}-\${k${n.each}}`)}{/each}`;
			})
			.join('\n');
	const body = nodes(s.prog, '', s.boundary ? '\t\t' : '\t');
	const sets = s.steps.filter((t) => t.set);
	const own = Object.keys(out).map((f) => f.replace('.svelte', ''));
	out['main.svelte'] = `<script>
	import { event, ${s.fns.map((_, i) => `f${i}`).join(', ')} } from './trace.js';
${own.map((c) => `\timport ${c} from './${c}.svelte';\n`).join('')}
${s.vars.map((v, i) => `	let v${i} = $state.raw(${jsVar(v, v.init)});`).join('\n')}
${(s.globs ?? []).map((e, i) => `	const d${i} = $derived(${jsExp(e, '')});`).join('\n')}
${own.length ? `	const g = {\n${[...s.vars.map((_, i) => `v${i}`), ...(s.globs ?? []).map((_, i) => `d${i}`)].map((n) => `\t\tget ${n}() {\n\t\t\treturn ${n};\n\t\t}`).join(',\n')}\n\t};` : ''}
</script>

${sets.map((t) => `<button onclick={() => { ${t.set.map((/** @type {[number, number[]]} */ [v, x]) => `v${v} = ${jsVar(s.vars[v], x)};`).join(' ')} }}>set</button>`).join('\n')}

<output>
${s.boundary ? `	<svelte:boundary>\n${body}\n		{#snippet failed()}failed{/snippet}\n	</svelte:boundary>` : body}
</output>
`;
	/** @param {any} c @param {number} i */
	const raw = (c, i) => {
		if (c === null) return i % 2 ? 'null' : 'undefined';
		const props = ['delay', 'duration'].map((k) => (c[k] !== undefined ? `${k}: ${c[k]}` : i % 2 ? `${k}: undefined` : ''));
		if (c.easing) props.push(`easing: easing.${c.easing}`);
		if (c.css) props.push('css: (/** @type {number} */ t) => `opacity: ${t}`');
		return `{ ${props.filter(Boolean).join(', ')} }`;
	};
	out['trace.js'] = `import * as easing from 'svelte/easing';

/** @param {string} line */
const log = (line) => console.log(line);

/** The configurations. @type {any[]} */
const configs = [
${s.raws.map((c, i) => `	${raw(c, i)}`).join(',\n')}
];

/** The objects that transition functions got as second argument. */
const seen = new Set();

/** @param {any} p */
function show(p) {
	if (typeof p !== 'object' || p === null || Array.isArray(p)) return p === undefined ? 'undefined' : JSON.stringify(p);
	const text = (seen.has(p) ? 'old' : 'new') + ' ' + JSON.stringify(p) + (Object.getPrototypeOf(p) === Object.prototype ? '' : ' of another class');
	seen.add(p);
	p.used = true;
	return text;
}

/**
 * The transition function \`f\`: what it returns for each number (the first result for any other value).
 * @param {number} f @param {any[]} results
 */
const make = (f, results) =>
	/** @param {any[]} args */
	(...args) => {
		const [node, p, options] = args;
		log(\`call \${node.id} f\${f} \${args.length} \${show(p)} \${JSON.stringify(options)} \${node.isConnected}\`);
		const r = (typeof p === 'number' ? results[p] : undefined) ?? results[0];
		if (r === 'throw') throw new Error('thrown by the transition function');
		if (typeof r === 'number') return configs[r];
		return (/** @type {any[]} */ ...args) => {
			log(\`deferred \${node.id} \${args.length} \${JSON.stringify(args[0])}\`);
			return configs[r[args[0].direction]];
		};
	};

${s.fns.map((rs, i) => `export const f${i} = make(${i}, ${JSON.stringify(rs.map((r) => (r.throws ? 'throw' : 'plain' in r ? r.plain : r)))});`).join('\n')}

/** @param {Event} e */
export const event = (e) => log(\`event \${/** @type {Element} */ (e.currentTarget).id} \${performance.now()} \${e.type}\`);
`;
	return out;
}

// ---- the model -----------------------------------------------------------------------------------
/** @param {Scenario} s @param {boolean} intro */
const input = (s, intro) => ({
	prog: s.prog,
	raws: s.raws,
	fns: s.fns,
	pars: s.pars ?? [],
	globs: s.globs ?? [],
	locs: s.locs ?? [],
	env: s.vars.map((v, i) => [i, v.init]),
	intro,
	steps: s.steps
});

/**
 * The expected lines of a step. `seen` are the objects that earlier calls got as second argument.
 * @param {any} op @param {any} step @param {Set<number>} seen
 */
function expected(op, step, seen) {
	/** @param {any} a */
	const arg = (a) => {
		if (Array.isArray(a)) return a.length > 1 ? JSON.stringify(a) : jsVal(a);
		const text = `${seen.has(a.id) ? 'old' : 'new'} ${JSON.stringify(Object.fromEntries(a.props))}`;
		seen.add(a.id);
		return text;
	};
	const calls = op.calls.map((/** @type {any} */ c) =>
		c[0] === 'deferred'
			? `deferred ${c[1]} 1 {"direction":"${c[2]}"}`
			: `call ${c[1]} f${c[2]} 3 ${arg(c[3])} {"direction":"${c[4]}"} ${c[5]}`
	);
	/** @type {Record<string, string[]>} */
	const events = {};
	const times = new Set();
	for (const [l, t, e] of op.events) {
		if (e.startsWith('tick')) continue;
		// the animations of the harness round their durations to milliseconds
		if (String(t).includes('/')) throw new Error(`a time is not an integer: ${t}`);
		(events[l] ??= []).push(`${t} ${e}`);
		times.add(Number(t));
	}
	const ticks = step?.until === undefined ? undefined : [...new Set([...times, step.until])].sort((a, b) => a - b);
	// the order of the calls of one flush is implementation-defined (Annex E), but the deferred configurations
	// are called after the requests of the flush
	const phase = (/** @type {boolean} */ d) => calls.filter((/** @type {string} */ l) => l.startsWith('deferred ') === d).sort();
	if (calls.join() !== [...calls].sort((/** @type {string} */ a, /** @type {string} */ b) => Number(a.startsWith('deferred ')) - Number(b.startsWith('deferred '))).join()) throw new Error('a transition function is called after a deferred configuration');
	return { ...(ticks ? { ticks } : step ? { set: true } : {}), calls: phase(false), deferred: phase(true), events, present: op.present, ...(op.failed ? { failed: true } : {}) };
}

// ---- scenarios -----------------------------------------------------------------------------------
/** @param {number} fn @param {number} [par] @returns {Dir} */
const both = (fn, par) => ({ in: true, out: true, fn, ...(par === undefined ? {} : { par }) });
/** @param {number} fn @param {number} [par] @returns {Dir} */
const only = (fn, par) => ({ in: true, fn, ...(par === undefined ? {} : { par }) });
/** @param {number} fn @param {number} [par] @returns {Dir} */
const outro = (fn, par) => ({ out: true, fn, ...(par === undefined ? {} : { par }) });
/** @param {number} n @param {Dir[]} dirs @param {Node_[]} [kids] @returns {Node_} */
const el = (n, dirs, kids) => ({ el: n, dirs, kids: kids ?? [] });
/** @param {number} n @param {Dir[]} dirs @returns {Node_} */
const own = (n, dirs) => ({ el: n, dirs, own: true });
const cond = (/** @type {boolean} */ b) => /** @type {Var} */ ({ kind: 'cond', init: b ? [1] : [] });
const val = (/** @type {number[]} */ v) => /** @type {Var} */ ({ kind: 'val', init: v });
const fn = (/** @type {number} */ f) => /** @type {Var} */ ({ kind: 'fn', init: [f] });
const list = (/** @type {number[]} */ v) => /** @type {Var} */ ({ kind: 'list', init: v });
const LINEAR = { duration: 100, easing: 'linear', css: true };
const ON = [1];

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'arguments',
		spec: ['transition.fn.arguments', 'transition.fn.params-default', 'transition.fn.timing', 'transition.fn.fresh'],
		description: 'The three arguments of a transition function, for each kind of directive and for parameters that are absent, undefined, null, a number and an array',
		vars: [cond(false), fn(0), val([]), val([0]), val([3]), val([4, 5])],
		pars: [{ src: 2 }, { src: 3 }, { src: 4 }, { src: 5 }, { lit: [] }, { lit: [0] }, { lit: [1] }],
		raws: [LINEAR],
		fns: [[{ plain: 0 }]],
		prog: [{ if: 1, var: 0, kids: [both(1), only(1), outro(1)].flatMap((d, i) => [undefined, 0, 1, 2, 3, 4, 5, 6].map((p, j) => el(10 * i + j + 1, [p === undefined ? d : { ...d, par: p }]))) }],
		steps: [{ set: [[0, ON]] }, { until: 100 }, { set: [[0, []]] }, { until: 200 }]
	},
	{
		name: 'lazy',
		spec: ['transition.name.lazy', 'transition.params.lazy', 'transition.fn.fresh'],
		description: 'The function reference (a variable or a member expression) and the parameters are evaluated when a transition is requested, with the values written before and in the same flush',
		vars: [cond(true), fn(0), val([1]), cond(false)],
		pars: [{ src: 2 }],
		raws: [LINEAR, { duration: 40 }, { duration: 60 }],
		fns: [[{ plain: 0 }, { plain: 1 }, { plain: 2 }], [{ plain: 1 }, { plain: 2 }, { plain: 0 }], [{ plain: 2 }]],
		prog: [
			{ if: 1, var: 0, kids: [el(1, [both(1, 0)]), el(2, [outro(1, 0)]), el(3, [only(1, 0), outro(1)]), own(5, [both(1, 0)])] },
			{ if: 2, var: 3, kids: [el(4, [only(1, 0)])] }
		],
		steps: [{ until: 100 }, { set: [[1, [1]]] }, { set: [[2, [2]]] }, { set: [[0, []], [2, [3]], [3, ON]] }, { until: 300 }, { set: [[1, [2]], [0, ON]] }, { until: 400 }, { set: [[1, [0]], [2, [1]], [0, []]] }, { until: 600 }]
	},
	{
		name: 'lazy-derived',
		spec: ['transition.params.lazy', 'transition.fn.timing'],
		description: 'A parameters expression that reads a derived that nothing has read before, of the root component and of the component whose content is being removed',
		vars: [cond(true), fn(0), val([1])],
		pars: [{ der: 1 }, { loc: 0 }, { add: [{ loc: 1 }, { src: 2 }] }],
		globs: [{ add: [{ src: 2 }, { lit: [2] }] }, { add: [{ der: 0 }, { der: 0 }] }],
		locs: [{ add: [{ src: 2 }, { lit: [11] }] }, { add: [{ der: 1 }, { src: 2 }] }],
		raws: [LINEAR],
		fns: [[{ plain: 0 }]],
		prog: [{ if: 1, var: 0, kids: [el(1, [outro(1, 0)]), own(2, [outro(1, 1)]), own(3, [outro(1, 2)]), own(4, [only(1, 1)])] }],
		steps: [{ until: 100 }, { set: [[2, [3]]] }, { set: [[0, []], [2, [6]]] }, { until: 300 }, { set: [[0, ON]] }, { until: 500 }, { set: [[2, [8]]] }, { set: [[0, []]] }, { until: 700 }]
	},
	{
		name: 'derived-paused',
		spec: ['transition.params.lazy', 'derived.inert.paused'],
		description: 'A parameters expression of removed content that reads a derived of that content which an earlier transition read: the derived keeps its last value while its owner is paused',
		warnings: ['derived_inert', 'derived_inert', 'derived_inert'],
		vars: [cond(false), fn(0), val([1])],
		pars: [{ loc: 0 }],
		locs: [{ add: [{ src: 2 }, { lit: [2] }] }],
		raws: [LINEAR],
		fns: [[{ plain: 0 }]],
		prog: [{ if: 1, var: 0, kids: [own(1, [both(1, 0)]), own(2, [only(1, 0), outro(1, 0)])] }],
		steps: [
			{ set: [[0, ON]] }, { until: 100 }, { set: [[2, [3]]] }, { set: [[0, []]] }, { until: 150 },
			{ set: [[0, ON], [2, [4]]] }, { until: 300 }, { set: [[2, [5]]] }, { set: [[0, []]] }, { until: 500 }
		]
	},
	{
		name: 'defaults',
		spec: ['transition.config.defaults', 'transition.run.zero'],
		description: 'Configurations that are undefined, null, empty or partial: without delay and duration the transition starts and finishes in the flush that requests it',
		vars: [cond(false), fn(0)],
		pars: [0, 1, 2, 3, 4, 5, 6, 7].map((i) => ({ lit: [i + 1] })),
		raws: [null, null, {}, {}, { css: true }, { delay: 50 }, { duration: 60 }, { delay: 20, duration: 40, css: true }],
		fns: [[0, 1, 2, 3, 4, 5, 6, 7].map((i) => ({ plain: i })), [0, 1, 2, 3, 4, 5, 6, 7].map((i) => ({ in: i, out: 7 - i }))],
		prog: [0, 1, 2, 3, 4, 5, 6, 7].map((i) => ({ if: i + 1, var: 0, kids: [el(i + 1, [both(1, i)])] })),
		steps: [{ set: [[0, ON]] }, { until: 200 }, { set: [[0, []]] }, { until: 400 }, { set: [[1, [1]], [0, ON]] }, { until: 600 }, { set: [[0, []]] }, { until: 800 }]
	},
	{
		name: 'reuse',
		spec: ['transition.fn.reuse', 'transition.fn.fresh', 'transition.fn.deferred-each-run'],
		description: 'Reversals of transitions in progress do not call the transition function, whatever has been written since; a deferred configuration is called again; after the end of an intro the function is called again',
		vars: [cond(false), fn(0), val([1]), fn(1)],
		pars: [{ src: 2 }],
		raws: [LINEAR, { duration: 40 }, { duration: 200 }],
		fns: [[{ plain: 0 }, { plain: 1 }], [{ in: 0, out: 2 }, { in: 1, out: 0 }], [{ plain: 2 }]],
		prog: [{ if: 1, var: 0, kids: [el(1, [both(1, 0)]), el(2, [both(3, 0)])] }],
		steps: [
			{ set: [[0, ON]] }, { until: 50 }, { set: [[0, []], [1, [2]], [2, [2]]] }, { until: 60 }, { set: [[0, ON]] }, { until: 66 }, { set: [[0, []]] }, { until: 76 }, { set: [[0, ON]] }, { until: 200 },
			{ set: [[0, []], [2, [1]]] }, { until: 210 }, { set: [[0, ON], [3, [2]], [2, [2]]] }, { until: 500 }, { set: [[0, []]] }, { until: 800 }
		]
	},
	{
		name: 'reuse-one-way',
		spec: ['transition.fn.arguments', 'transition.fn.timing', 'transition.fn.deferred-each-run'],
		description: 'An element with separate in and out directives calls the function of its in directive again when its content is shown again during the outro',
		vars: [cond(false), fn(0), val([1])],
		pars: [{ src: 2 }],
		raws: [LINEAR],
		fns: [[{ plain: 0 }], [{ in: 0, out: 0 }]],
		prog: [{ if: 1, var: 0, kids: [el(1, [only(1, 0), outro(1, 0)])] }],
		steps: [{ set: [[0, ON]] }, { until: 40 }, { set: [[0, []], [2, [2]]] }, { until: 60 }, { set: [[0, ON], [2, [3]], [1, [1]]] }, { until: 90 }, { until: 400 }, { set: [[1, [0]]] }]
	},
	{
		name: 'group-reuse',
		spec: ['transition.fn.reuse', 'transition.outro.each-group-resume'],
		description: 'An each item whose outro has finished, but which waits for its outro group, reuses its configuration when it is selected again',
		vars: [list([1, 2, 3]), fn(0), val([1])],
		pars: [{ src: 2 }],
		raws: [LINEAR, { duration: 40 }],
		fns: [[{ plain: 0 }, { plain: 1 }]],
		prog: [{ each: 1, var: 0, body: [el(1, [both(1, 0)]), el(2, [outro(1)])] }],
		steps: [{ until: 100 }, { set: [[2, [2]]] }, { set: [[0, [3]]] }, { until: 145 }, { set: [[2, [1]], [0, [1, 3]]] }, { until: 170 }, { until: 400 }, { set: [[0, []]] }, { until: 600 }]
	},
	{
		name: 'deferred',
		spec: ['transition.fn.deferred', 'transition.fn.deferred-each-run', 'transition.fn.timing'],
		description: 'Deferred configurations are called after all the transition functions of the flush, before flushSync() returns, with the direction in or out, and their results are the configurations of the runs',
		vars: [cond(false), cond(true), fn(0), fn(1), fn(2)],
		raws: [LINEAR, { duration: 60 }, { delay: 20, duration: 40, css: true }, null],
		fns: [[{ in: 0, out: 1 }], [{ plain: 0 }], [{ in: 3, out: 2 }]],
		pars: [],
		prog: [
			{ if: 1, var: 1, kids: [el(1, [both(2)]), el(2, [outro(3)]), el(3, [outro(4)])] },
			{ if: 2, var: 0, kids: [el(4, [both(2)]), el(5, [only(3)]), el(6, [only(4), outro(2)])] }
		],
		steps: [{ until: 100 }, { set: [[0, ON], [1, []]] }, { until: 130 }, { set: [[0, []], [1, ON]] }, { until: 300 }, { set: [[1, []]] }, { until: 500 }]
	},
	{
		name: 'aborted',
		spec: ['transition.fn.deferred', 'transition.fn.deferred-each-run', 'transition.outro.nested-global-resume'],
		description: 'A flush selects content again and closes a block nested in it: the intros of the nested elements are requested, and the deferred configuration is not called for a run whose element is destroyed before the microtask, but for both runs of an element that waits for its outro',
		vars: [cond(false), cond(false), cond(false), fn(0), fn(1)],
		raws: [LINEAR, { duration: 60 }],
		fns: [[{ plain: 0 }], [{ in: 0, out: 1 }]],
		prog: [{
			if: 1, var: 0, kids: [
				el(1, [both(3)]),
				{ if: 2, var: 1, kids: [el(2, [{ ...only(4), global: true }])] },
				{ if: 3, var: 2, kids: [el(3, [{ ...both(4), global: true }])] }
			]
		}],
		steps: [{ set: [[0, ON], [1, ON], [2, ON]] }, { until: 200 }, { set: [[0, []]] }, { until: 240 }, { set: [[0, ON], [1, []], [2, []]] }, { until: 500 }]
	},
	{
		name: 'not-requested',
		spec: ['transition.fn.timing', 'transition.name.lazy'],
		description: 'Transition functions are not called for elements that are created and removed without a transition of theirs',
		vars: [cond(true), cond(true), fn(0)],
		raws: [LINEAR],
		fns: [[{ plain: 0 }]],
		prog: [{ if: 1, var: 0, kids: [el(1, [only(2)]), { if: 2, var: 1, kids: [el(2, [both(2)]), el(3, [only(2)]), el(4, [{ ...outro(2), global: true }])] }] }],
		steps: [{ until: 100 }, { set: [[0, []]] }, { until: 200 }, { set: [[0, ON]] }, { until: 400 }, { set: [[1, []]] }, { until: 420 }, { set: [[0, []]] }, { until: 600 }]
	},
	{
		name: 'throws',
		spec: ['transition.fn.timing', 'transition.fn.error', 'transition.fn.deferred'],
		description: 'After an exception of a transition function its content is destroyed, and the deferred configurations of that content are not called',
		boundary: true,
		vars: [cond(false), fn(0), val([1])],
		pars: [{ lit: [1] }, { lit: [2] }],
		raws: [LINEAR],
		fns: [[{ in: 0, out: 0 }, { throws: true }]],
		prog: [{ if: 1, var: 0, kids: [el(1, [both(1, 0)]), el(2, [both(1, 1)]), el(3, [both(1, 0)])] }],
		steps: [{ set: [[0, ON]] }, { until: 100 }]
	},
	{
		name: 'key-each',
		spec: ['transition.fn.arguments', 'transition.params.lazy', 'transition.fn.reuse', 'transition.fn.fresh'],
		description: 'Calls of transition functions in key and each blocks',
		vars: [{ kind: 'val', init: [2] }, list([1, 2]), fn(0), val([1])],
		pars: [{ src: 3 }],
		raws: [LINEAR, { duration: 60 }],
		fns: [[{ plain: 0 }, { in: 1, out: 1 }]],
		prog: [{ key: 1, var: 0, kids: [el(1, [both(2, 0)])] }, { each: 2, var: 1, body: [el(2, [both(2, 0)])] }],
		steps: [{ set: [[1, [2, 3]]] }, { until: 30 }, { set: [[3, [2]], [0, [3]], [1, [1, 2, 3]]] }, { until: 50 }, { set: [[0, [2]], [1, []]] }, { until: 200 }, { set: [[0, [4]]] }, { until: 400 }]
	}
];

// ---- random scenarios ----------------------------------------------------------------------------
/** @param {number} seed */
function rng(seed) {
	let a = seed;
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
/** @param {number} seed @returns {Scenario} */
function random(seed) {
	const r = rng(seed);
	const n = (/** @type {number} */ k) => Math.floor(r() * k);
	let id = 0;
	// v0, v1: conditions; v2: a list; v3, v4: functions; v5, v6: values
	/** @returns {Dir[]} */
	const dirs = () => {
		const d = () => ({ fn: 3 + n(2), ...(n(4) ? { par: n(4) } : {}), ...(n(3) ? {} : { global: true }) });
		const k = n(4);
		return k === 0 ? [{ in: true, ...d() }] : k === 1 ? [{ out: true, ...d() }] : k === 2 ? [{ in: true, out: true, ...d() }] : [{ in: true, ...d() }, { out: true, ...d() }];
	};
	/** @param {number} depth @returns {Node_[]} */
	const nodes = (depth) => [
		n(3) ? el(++id, dirs()) : own(++id, dirs()),
		...(depth === 0 ? [] : n(2) ? [/** @type {Node_} */ ({ each: ++id, var: 2, body: nodes(depth - 1) })] : [/** @type {Node_} */ ({ if: ++id, var: 1, kids: nodes(depth - 1) })])
	];
	const values = [[], [0], [1], [2], [3]];
	/** @type {any[]} */
	const steps = [];
	let now = 0;
	/** @type {Record<number, number[]>} */
	const state = { 0: [], 1: ON, 2: [1, 2] };
	for (let i = 0; i < 9; i++) {
		/** @type {[number, number[]][]} */
		const set = [];
		const first = n(3);
		for (const v of [0, 1, 2].filter((v) => v === first || n(3) === 0)) {
			if (v < 2) set.push([v, (state[v] = state[v].length ? [] : ON)]);
			else set.push([2, (state[2] = [[], [1], [2], [1, 2], [2, 3], [1, 2, 3]][n(6)])]);
		}
		if (n(2)) set.push([3 + n(2), [n(3)]]);
		if (n(2)) {
			// v6 is an operand of a sum: always a number
			const v = 5 + n(2);
			set.push([v, values[v === 5 ? n(5) : 2 + n(3)]]);
		}
		// every condition and collection is written: the reference plays intros of a block that never changes when its
		// enclosing content is selected again
		if (i === 0) for (const v of [0, 1, 2]) if (!set.some(([w]) => w === v)) set.push([v, (state[v] = v === 2 ? [1, 2] : ON)]);
		steps.push({ set }, { until: (now += [10, 20, 50, 130][n(4)]) });
	}
	return {
		name: `random-${seed}`,
		spec: ['transition.fn.arguments', 'transition.fn.params-default', 'transition.fn.reuse', 'transition.fn.fresh', 'transition.fn.deferred', 'transition.fn.deferred-each-run', 'transition.fn.timing', 'transition.name.lazy', 'transition.params.lazy', 'transition.config.defaults'],
		description: 'A random template with transitions and random steps',
		vars: [cond(false), cond(true), list([1, 2]), fn(0), fn(1), val([]), val([2])],
		pars: [{ src: 5 }, { src: 6 }, { der: 0 }, { add: [{ src: 6 }, { der: 0 }] }],
		globs: [{ add: [{ src: 6 }, { lit: [2] }] }],
		// no nullish configuration: the reference does not keep one for the next transition of a manager
		raws: [LINEAR, { duration: 50 }, {}, { delay: 30, duration: 50, css: true }],
		fns: [[{ plain: 0 }, { plain: 1 }, { plain: 2 }], [{ in: 0, out: 1 }, { plain: 1 }, { in: 3, out: 0 }], [{ plain: 0 }, { in: 1, out: 2 }]],
		prog: [{ if: ++id, var: 0, kids: nodes(2) }, ...nodes(1)],
		steps
	};
}
/** Seeds; a scenario with a clock time that is not an integer is skipped. @type {number[]} */
const SEEDS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20];
const RANDOM = 16;

// ---- the tests -----------------------------------------------------------------------------------
/** @param {Scenario[]} ss */
function observe(ss) {
	const inputs = ss.flatMap((s) => [input(s, true), input(s, false)]);
	const outs = JSON.parse(execFileSync(BIN, ['transition-calls'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));
	return ss.map((s, i) => {
		const get = (/** @type {any} */ o) => {
			if (o.error || !o.ops) throw new Error(`${s.name}: ${JSON.stringify(o)}`);
			const seen = new Set();
			return o.ops.map((/** @type {any} */ op, /** @type {number} */ k) => expected(op, k ? s.steps[k - 1] : undefined, seen));
		};
		return { s, client: () => get(outs[2 * i]), hydrate: () => get(outs[2 * i + 1]) };
	});
}
if (new Set(SCENARIOS.map((s) => s.name)).size !== SCENARIOS.length) throw new Error('two scenarios have the same name');
let randoms = 0;
for (const { s, client, hydrate } of observe([...SCENARIOS, ...SEEDS.map(random)])) {
	const rand = s.name.startsWith('random-');
	if (rand && randoms === RANDOM) break;
	let c, h;
	try {
		[c, h] = [client(), hydrate()];
	} catch (e) {
		if (rand && String(e).includes('is not an integer')) continue;
		throw e;
	}
	if (rand) randoms++;
	const src = sources(s);
	// a key block's elements are named by its key when they are created
	src['main.svelte'] = src['main.svelte'].replace(/\$\{(v\d+)_\(\)\}/g, (_, v) => `\${untrack(() => ${v} + 1)}`);
	if (src['main.svelte'].includes('untrack(')) src['main.svelte'] = src['main.svelte'].replace("<script>\n", "<script>\n\timport { untrack } from 'svelte';\n");
	for (const [f, text] of Object.entries(src)) files.set(`${s.name}/${f}`, text);
	const same = JSON.stringify(c) === JSON.stringify(h);
	files.set(
		`${s.name}/test.js`,
		`// Generated by tools/lean-packages/13-transitions-03.js from the Lean model
// (formal/lean/SvelteRender/Pkg13Transitions03.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** What the mount and each step do: the calls of transition functions and then of deferred configurations (sorted), the
 *  events of each element with their clock times, and the elements in the document afterwards.
 *  @type {any[]} */
const client = ${JSON.stringify(c, null, '\t')};
/** @type {any[]} */
const hydrate = ${same ? 'client' : JSON.stringify(h, null, '\t')};

export default defineTest({
	spec: ${JSON.stringify(s.spec)},
	description: ${JSON.stringify(`${s.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],${s.warnings ? `\n	runtimeWarnings: ${JSON.stringify(s.warnings)},` : ''}

	test({ target, assert, flushSync, raf, logs, mode }) {
		const buttons = target.querySelectorAll('button');
		let sets = 0;
		let start = 0;
		for (const [i, step] of (mode === 'hydrate' ? hydrate : client).entries()) {
			if (step.set) {
				buttons[sets++].click();
				flushSync();
			} else for (const t of step.ticks ?? []) raf.tick(t);
			const lines = logs.slice(start).map(String);
			start = logs.length;
			const at = 'step ' + i + ': ';
			const calls = lines.filter((l) => !l.startsWith('event '));
			const n = step.calls.length;
			assert.deepEqual(calls.slice(0, n).sort(), step.calls, at + 'calls of transition functions');
			assert.deepEqual(calls.slice(n).sort(), step.deferred, at + 'calls of deferred configurations, after them');
			/** @type {Record<string, string[]>} */
			const events = {};
			for (const l of lines) {
				const m = /^event (\\S+) (.*)$/.exec(l);
				if (m) (events[m[1]] ??= []).push(m[2]);
			}
			assert.deepEqual(events, step.events, at + 'events');
			assert.deepEqual([...target.querySelectorAll('output [id]')].map((e) => e.id).sort(), step.present, at + 'elements');
			assert.equal(target.querySelector('output')?.textContent?.includes('failed'), step.failed === true, at + 'failed');
		}
	}
});
`
	);
}

// ---- write or check ------------------------------------------------------------------------------
/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = walk(OUT).map((f) => path.relative(OUT, f).split(path.sep).join('/')).filter((f) => !f.split('/').includes('_output'));
const stale = present.filter((f) => !files.has(f));
if (check) {
	const wrong = [...files].filter(([f, text]) => !present.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f);
	for (const f of [...wrong, ...stale]) console.error(`out of date: ${KEY}/${f}`);
	if (wrong.length || stale.length) process.exit(1);
} else {
	for (const f of stale) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
}
console.log(`${KEY}: ${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests${check ? ' are up to date' : ''}`);
