#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-11) for the transition runs of destroyed content
 * (transition.stop) from the Lean model: `svelte-model transition-stop`
 * (formal/lean/SvelteRender/Pkg13Transitions11*.lean).
 *
 * A scenario is a template of elements with transition directives in if and keyed each blocks, with configurations
 * that have `css` and `tick`, and steps: flushes that write variables, and animation frames. In every scenario, content is
 * destroyed while runs of its transitions play or wait. With `unmount`, the component is unmounted after the steps, and
 * animation frames follow at the times given (the machine step `unmount` of Pkg13Transitions11Reqs.lean).
 *
 * After each step the test compares, for each directive of each element, in order and with the clock time, the
 * start and end events and the calls of `tick` and `css`; which elements are in the document; the opacity that the runs give to
 * each of them; and that the runs of the elements that have been removed give them none.
 *
 * Families: hand-written scenarios (see SCENARIOS); defect-*: a run that a waiting run was to replace is in progress when its content is destroyed,
 * which the reference does not abort (Annex F, sec-annex-f-stop-waiting-reversal), so these tests are expected failures; and
 * random-* and unmount-random-*: random templates and steps without such a run; the latter end with `unmount`.
 *
 *   node tools/lean-packages/13-transitions-11.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-13-transitions-11';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/**
 * @typedef {{ in?: boolean, out?: boolean, global?: boolean, fn: number }} Dir
 * @typedef {{ el: number, dirs: Dir[], kids?: Node_[] } | { if: number, var: number, kids: Node_[] } | { each: number, var: number, body: Node_[] }} Node_
 * @typedef {{ delay?: number, duration?: number, css?: boolean, tick?: boolean }} Raw
 * @typedef {{ kind: 'cond' | 'list', init: number[] }} Var
 * @typedef {{ name: string, spec: string[], description: string, prog: Node_[], vars: Var[], raws: Raw[], fns: { deferred?: boolean, cfgs: number[] }[], steps: ({ set: [number, number[]][] } | { frame: number })[], unmount?: number[] }} Scenario
 */

/** The value of a variable in the component. @param {Var} v @param {number[]} x */
const jsVar = (v, x) => (v.kind === 'cond' ? String(x.length > 0) : JSON.stringify(x));

/** The component around the one of a scenario that is unmounted. */
const MAIN = `<script>
	import { mount, unmount } from 'svelte';
	import App from './App.svelte';

	/** @type {HTMLElement} */
	let section;
	/** @type {any} */
	let app;

	export const start = () => {
		app = mount(App, { target: section, intro: true });
	};
	export const stop = () => unmount(app);
</script>

<section bind:this={section}></section>
`;

/** The component of a scenario. The function of a directive is the variable `fn` of the model. @param {Scenario} s */
function sources(s) {
	/** @param {Node_[]} ns @param {string} suffix @param {string} tab @returns {string} */
	const nodes = (ns, suffix, tab) =>
		ns
			.map((n) => {
				const kids = (/** @type {Node_[]} */ k, /** @type {string} */ p) => (k.length ? `\n${nodes(k, p, tab + '\t')}\n${tab}` : '');
				if ('el' in n) {
					const attrs = [suffix ? `id={\`e${n.el}${suffix}\`}` : `id="e${n.el}"`];
					for (const d of n.dirs) attrs.push(`${d.in && d.out ? 'transition' : d.in ? 'in' : 'out'}:f${d.fn}${d.global ? '|global' : ''}`);
					if (n.dirs.length) attrs.push(...['introstart', 'introend', 'outrostart', 'outroend'].map((e) => `on${e}={${n.dirs.some((d) => d.in && d.out) ? 'event_both' : 'event'}}`));
					return `${tab}<div ${attrs.join(' ')}>${kids(n.kids ?? [], suffix)}</div>`;
				}
				if ('if' in n) return `${tab}{#if v${n.var}}${kids(n.kids, suffix)}{/if}`;
				return `${tab}{#each v${n.var} as k${n.each} (k${n.each})}${kids(n.body, `${suffix}-\${k${n.each}}`)}{/each}`;
			})
			.join('\n');
	const body = nodes(s.prog, '', '\t');
	/** @type {string[]} */
	const names = [...new Set([...body.matchAll(/(?:in|out|transition):(f\d+)|\{(event\w*)\}/g)].map((m) => m[1] ?? m[2]))].sort();
	const sets = s.steps.flatMap((t) => ('set' in t ? [t.set] : []));
	const raw = (/** @type {Raw} */ c, /** @type {number} */ i) => {
		const props = [];
		if (c.delay !== undefined) props.push(`delay: ${c.delay}`);
		if (c.duration !== undefined) props.push(`duration: ${c.duration}`);
		if (c.css) props.push('css: css(key)');
		if (c.tick) props.push('tick: tick(key)');
		return `\t/* ${i} */ (/** @type {string} */ key) => ({ ${props.join(', ')} })`;
	};
	return {
		...(s.unmount && { 'main.svelte': MAIN }),
		[s.unmount ? 'App.svelte' : 'main.svelte']: `<script>
	import { ${names.join(', ')} } from './trace.js';

${s.vars.map((v, i) => `	let v${i} = $state.raw(${jsVar(v, v.init)});`).join('\n')}
</script>

${sets.map((set) => `<button onclick={() => { ${set.map(([v, x]) => `v${v} = ${jsVar(s.vars[v], x)};`).join(' ')} }}>set</button>`).join('\n')}

<output>
${body}
</output>
`,
		'trace.js': `/** Every line has the element and its directive, the clock time, and what happens. @param {string} key @param {any[]} rest */
const log = (key, ...rest) => console.log(JSON.stringify([key, performance.now(), ...rest]));

/** @param {string} key */
const css = (key) => (/** @type {number[]} */ ...args) => {
	log(key, 'css', ...args);
	return \`opacity: \${args[0]}\`;
};
/** @param {string} key */
const tick = (key) => (/** @type {number[]} */ ...args) => log(key, 'tick', ...args);

/** The configurations. @type {((key: string) => any)[]} */
const configs = [
${s.raws.map(raw).join(',\n')}
];

/**
 * A transition function that returns the configuration \`i\`, or a function that returns it.
 * @param {number} i @param {boolean} deferred
 */
const make = (i, deferred) => (/** @type {Element} */ node, /** @type {any} */ _, /** @type {{ direction: string }} */ { direction }) => {
	const key = \`\${node.id} \${direction}\`;
	log(key, 'call');
	return deferred ? () => configs[i](key) : configs[i](key);
};

${s.fns.map((f, i) => `export const f${i} = make(${f.cfgs[0]}, ${Boolean(f.deferred)});`).join('\n')}

/** The events of an element with in: and out: directives. @param {Event} e */
export const event = (e) => log(\`\${/** @type {Element} */ (e.currentTarget).id} \${e.type.startsWith('intro') ? 'in' : 'out'}\`, e.type);
/** The events of an element with a transition: directive. @param {Event} e */
export const event_both = (e) => log(\`\${/** @type {Element} */ (e.currentTarget).id} both\`, e.type);
`
	};
}

// ---- the model -----------------------------------------------------------------------------------
/** The model reads the function of a directive from a variable: the variables after those of the scenario. @param {Scenario} s */
const input = (s) => {
	const n = s.vars.length;
	/** @param {Node_[]} ns @returns {any[]} */
	const nodes = (ns) =>
		ns.map((x) =>
			'el' in x
				? { el: x.el, dirs: x.dirs.map((d) => ({ ...d, fn: n + d.fn })), kids: nodes(x.kids ?? []) }
				: 'if' in x ? { ...x, kids: nodes(x.kids) } : { ...x, body: nodes(x.body) }
		);
	return { prog: nodes(s.prog), raws: s.raws, texts: s.raws.map((c) => (c.css ? ['opacity: ', { t: 1 }] : [])), fns: s.fns, env: [...s.vars.map((v, i) => [i, v.init]), ...s.fns.map((_, i) => [n + i, [i]])], intro: true, steps: s.steps, ...(s.unmount && { unmount: s.unmount }) };
};

/** @param {any} x */
const num = (x) => {
	const [a, b] = String(x).split('/').map(Number);
	return b === undefined ? a : a / b;
};
/** A clock time or duration: the animations of the harness round their durations to milliseconds. @param {any} x */
const int = (x) => {
	if (String(x).includes('/')) throw new Error(`a time is not an integer: ${x}`);
	return Number(x);
};
const DIRS = ['in', 'out', 'both'];

/**
 * The expected entries of each step, for each directive of each element.
 * @param {Scenario} s @param {any} out
 */
function expected(s, out) {
	if (out.failed) throw new Error(`${s.name}: failed`);
	/** The step of the start of each run, and its end if it has css. @type {Record<number, { step: number, end?: number }>} */
	const began = {};
	/**
	 * The fake animations of the harness advance and finish in the order in which they were created (the test gives
	 * them a `currentTime` that is up to date, as Web Animations do). Web Animations dispatch finish events in the order of their times; scenarios in which
	 * this matters for run `r`, which starts at `at` in step `i` and replaces run `c`, are not used.
	 * @param {number} at @param {number} i @param {number} r @param {number} c @param {any[]} op
	 */
	const harnessOrder = (at, i, r, c, op) => {
		const b = began[c];
		if (!b || b.step === i) return;
		if (op.some(([q, , n, k]) => q === c && (n === 'finish' || (n === 'tick' && k === 'final')))) throw new Error(`a run ends in the frame in which its replacement starts: run ${c} at ${at}`);
		if (ended.has(c)) return;
		if (b.end !== undefined && b.end <= at) throw new Error(`a run is due to end in the frame in which its replacement starts: run ${c} at ${at}`);
	};
	/** @type {Set<number>} */
	const ended = new Set();
	/** The instance of the element of each run. @type {Record<number, number>} */
	const owner = {};
	const instance = (/** @type {number} */ i, /** @type {string} */ label) => out.elements[i]?.find((/** @type {any[]} */ e) => e[0] === label)?.[1];
	/** The elements with an in: and an out: directive: the fake animations write the inline style, so that one that has finished does not hide one that plays. */
	const split = new Set([...JSON.stringify(s.prog).matchAll(/"el":(\d+),"dirs":\[\{[^\]]*\},\{/g)].map((m) => `e${m[1]}`));
	// after the unmount: the model says that nothing happens and that nothing is in the document
	const after = (out.unmounted ?? []).map((/** @type {any} */ u, /** @type {number} */ i) => {
		if (u.entries || u.elements.length) throw new Error('something happens after the unmount');
		return { ...(i ? { frame: /** @type {number[]} */ (s.unmount)[i - 1] } : { unmount: true }), logs: {}, elements: {} };
	});
	if (after.length !== (s.unmount ? s.unmount.length + 1 : 0)) throw new Error('the steps after the unmount are missing');
	const before = out.ops.map((/** @type {any[]} */ op, /** @type {number} */ i) => {
		/** @type {Record<string, any[]>} */
		const logs = {};
		const step = i ? s.steps[i - 1] : undefined;
		for (const [r, t, name, ...rest] of op) {
			const run = out.runs[r];
			const key = `${run.el} ${DIRS[run.dir]}`;
			const at = int(t);
			if (name === 'request') {
				owner[r] = instance(i, run.el) ?? instance(i - 1, run.el);
				continue;
			}
			if (![i, i - 1].some((k) => out.elements[k]?.some((/** @type {any[]} */ e) => e[1] === owner[r]))) throw new Error('a run acts after its element has been destroyed');
			if (name === 'begin' || name === 'finish') {
				if (rest[0]) (logs[key] ??= []).push([at, rest[0]]);
				if (name === 'begin') {
					began[r] = { step: i };
					if (run.cp !== null) harnessOrder(at, i, r, run.cp, op);
				}
			} else if (name === 'keys') {
				const duration = (s.raws[run.cfg].duration ?? 0) * num(rest[2]);
				if (Math.abs(duration - Math.round(duration)) > 1e-9) throw new Error(`a duration is not an integer: ${duration}`);
				began[r].end = at + Math.round(duration);
				(logs[key] ??= []).push([at, 'keyframes', num(rest[0]), num(rest[1])]);
			} else {
				(logs[key] ??= []).push([at, name, num(rest[1]), num(rest[2])]);
			}
		}
		for (const [r, , name, k] of op) if (name === 'finish' || (name === 'tick' && k === 'final')) ended.add(r);
		const labels = out.elements[i].map((/** @type {any[]} */ e) => e[0]);
		if (new Set(labels).size !== labels.length) throw new Error('two elements have the same id');
		const opacity = Object.fromEntries(out.styles[i].map((/** @type {any[]} */ [label, values]) => [label, values.length ? num(values[0][1]) : null]));
		const elements = Object.fromEntries(out.elements[i].map((/** @type {any[]} */ [label, id]) => [label, [id, ...(opacity[label] === null || !split.has(label.split('-')[0]) ? [opacity[label]] : [])]]));
		return { ...(step ? ('set' in step ? { set: true } : { frame: step.frame }) : {}), logs, elements };
	});
	return [...before, ...after];
}

// ---- scenarios -----------------------------------------------------------------------------------
/** @param {number} fn @returns {Dir} */
const both = (fn) => ({ in: true, out: true, fn });
/** @param {number} fn @returns {Dir} */
const only = (fn) => ({ in: true, fn });
/** @param {number} fn @returns {Dir} */
const outro = (fn) => ({ out: true, fn });
/** @param {number} n @param {Dir[]} dirs @param {{ kids?: Node_[] }} [rest] @returns {Node_} */
const el = (n, dirs, rest) => ({ el: n, dirs, ...rest });
/** The directives with the modifier `global`. @param {Dir[]} dirs @returns {Dir[]} */
const everywhere = (...dirs) => dirs.map((d) => ({ ...d, global: true }));
const cond = (/** @type {boolean} */ b) => /** @type {Var} */ ({ kind: 'cond', init: b ? [1] : [] });
const list = (/** @type {number[]} */ v) => /** @type {Var} */ ({ kind: 'list', init: v });
const ON = [1];
/** @type {number[]} */
const OFF = [];
/** @param {number[]} ts */
const frames = (...ts) => ts.map((frame) => ({ frame }));
/** A function for each configuration. @param {Raw[]} raws */
const plain = (raws) => raws.map((_, i) => ({ cfgs: [i] }));
/** @param {Raw} r @returns {Raw} */
const full = (r) => ({ ...r, css: true, tick: true });

const NESTED = (/** @type {Node_[]} */ ...kids) => /** @type {Node_[]} */ ([{ if: 1, var: 0, kids: [el(1, [], { kids: [{ if: 2, var: 1, kids }] })] }]);

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'play',
		spec: ['transition.stop'],
		description: 'A block is removed without waiting while intros and outros of nested content play: their styles are removed, and nothing calls tick or dispatches an event afterwards',
		vars: [cond(true), cond(false), cond(true)],
		raws: [full({ duration: 100 }), full({ duration: 300 }), { duration: 200, css: true }, { duration: 200, tick: true }],
		fns: plain([{}, {}, {}, {}]),
		prog: [
			{ if: 1, var: 0, kids: [
				el(1, [], { kids: [
					{ if: 2, var: 1, kids: [el(2, [both(0)]), el(3, [only(1)]), el(4, [only(1), outro(1)]), el(5, [both(2)]), el(6, [both(3)])] },
					{ if: 3, var: 2, kids: [el(7, [both(1)]), el(8, [outro(1)]), el(9, [outro(2)])] }
				] })
			] }
		],
		steps: [...frames(10), { set: [[1, ON], [2, OFF]] }, ...frames(30, 60), { set: [[0, OFF]] }, ...frames(70, 110, 400, 1000)]
	},
	{
		name: 'wait',
		spec: ['transition.stop'],
		description: 'A block is removed without waiting while intros and outros of nested content wait for their delays, also those of deferred configurations: none of them starts',
		vars: [cond(true), cond(false), cond(true)],
		raws: [full({ delay: 60, duration: 100 }), full({ delay: 60 }), full({ delay: 200, duration: 10 })],
		fns: [...plain([{}, {}, {}]), { deferred: true, cfgs: [0] }],
		prog: [
			{ if: 1, var: 0, kids: [
				el(1, [], { kids: [
					{ if: 2, var: 1, kids: [el(2, [both(0)]), el(3, [only(1)]), el(4, [only(2)]), el(5, [both(3)])] },
					{ if: 3, var: 2, kids: [el(6, [both(0)]), el(7, [outro(1)]), el(8, [outro(2)]), el(9, [outro(3)])] }
				] })
			] }
		],
		steps: [...frames(10), { set: [[1, ON], [2, OFF]] }, ...frames(30, 60), { set: [[0, OFF]] }, ...frames(70, 90, 130, 300, 1000)]
	},
	{
		name: 'same-flush',
		spec: ['transition.stop'],
		description: 'Content is removed, and the block around it in the next flush, before any frame: runs that have just been requested do nothing, and the styles that intros have during their delay are removed',
		vars: [cond(true), cond(true)],
		raws: [full({ delay: 40, duration: 100 }), full({ duration: 100 })],
		fns: [...plain([{}, {}]), { deferred: true, cfgs: [0] }, { deferred: true, cfgs: [1] }],
		prog: NESTED(el(3, [both(0)]), el(4, [both(1)]), el(5, [both(2)]), el(6, [both(3)]), el(7, [only(0), outro(1)])),
		steps: [
			...frames(500), { set: [[1, OFF]] }, { set: [[0, OFF]] }, ...frames(510, 540, 700),
			{ set: [[0, ON]] }, { set: [[1, ON]] }, { set: [[0, OFF]] }, ...frames(710, 740, 900)
		]
	},
	{
		name: 'reversed',
		spec: ['transition.stop'],
		description: 'A block is removed without waiting while runs that have replaced others play, and while one run waits to replace one that plays: both are aborted',
		vars: [cond(true), cond(false)],
		raws: [full({ duration: 100 }), full({ delay: 40, duration: 200 }), full({ duration: 400 })],
		fns: [...plain([{}, {}, {}]), { deferred: true, cfgs: [1] }],
		prog: NESTED(el(3, [both(0)]), el(4, [both(1)]), el(5, [both(2)]), el(6, [both(3)]), el(7, [only(1), outro(1)])),
		steps: [
			{ set: [[1, ON]] }, ...frames(50, 80), { set: [[1, OFF]] }, ...frames(90, 100), { set: [[0, OFF]] }, ...frames(110, 120, 130, 300, 1000),
			{ set: [[0, ON]] }, { set: [[1, ON]] }, ...frames(1050, 1080), { set: [[1, OFF]] }, ...frames(1130), { set: [[1, ON]] }, ...frames(1140), { set: [[0, OFF]] }, ...frames(1150, 1180, 2000)
		]
	},
	{
		name: 'each',
		spec: ['transition.stop'],
		description: 'A block that waits for its own outro contains items that come and go: at the end of this outro it is destroyed, and the runs of the items and of nested blocks are aborted in the middle of the frame',
		vars: [cond(true), list([1, 2, 3])],
		raws: [full({ duration: 100 }), full({ duration: 400 }), full({ delay: 100, duration: 100 })],
		fns: plain([{}, {}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), { each: 2, var: 1, body: [el(2, [both(1)]), el(3, [only(1), outro(2)])] }] }],
		steps: [...frames(500), { set: [[1, [2, 4]]] }, ...frames(520), { set: [[0, OFF]] }, ...frames(560, 619, 620, 640, 2000)]
	},
	{
		name: 'global',
		spec: ['transition.stop'],
		description: 'Items are destroyed when their global and local outros have finished; the intros of in: directives beside them, which are still in progress, are aborted then',
		vars: [list([1, 2])],
		raws: [full({ duration: 100 }), full({ duration: 1000 }), full({ delay: 600, duration: 100 })],
		fns: plain([{}, {}, {}]),
		prog: [{ each: 1, var: 0, body: [el(1, [only(1), outro(0)]), el(2, [only(2)], { kids: [{ if: 3, var: 0, kids: [el(4, everywhere(only(1), outro(0)))] }] })] }],
		steps: [{ set: [[0, [1, 2, 3, 4]]] }, ...frames(50), { set: [[0, [1, 3]]] }, ...frames(100, 149, 150, 160), { set: [[0, []]] }, ...frames(259, 260, 270, 700, 2000)]
	},
	{
		name: 'defect-replaced',
		spec: ['transition.stop'],
		description: 'Content that is destroyed after two and three reversals within the delay: also the first run, which the waiting runs were to replace and which still plays, is aborted',
		vars: [cond(true), cond(false)],
		raws: [full({ delay: 100, duration: 1000 }), { delay: 100, duration: 1000, css: true }, { delay: 100, duration: 1000, tick: true }],
		fns: plain([{}, {}, {}]),
		prog: NESTED(el(3, [both(0)]), el(4, [both(1)]), el(5, [both(2)])),
		steps: [{ set: [[1, ON]] }, ...frames(100, 200), { set: [[1, OFF]] }, ...frames(210), { set: [[1, ON]] }, ...frames(220), { set: [[1, OFF]] }, ...frames(230), { set: [[0, OFF]] }, ...frames(240, 310, 330, 1100, 2000)]
	},
	{
		name: 'defect-replaced-outro',
		spec: ['transition.stop'],
		description: 'Content whose outro still plays when a second waiting outro is to replace a waiting intro, in items of an each block of a block that is removed: the first outro is aborted too',
		vars: [cond(true), list([1, 2])],
		raws: [full({ delay: 100, duration: 1000 })],
		fns: plain([{}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [], { kids: [{ each: 2, var: 1, body: [el(3, [both(0)])] }] })] }],
		steps: [...frames(2000), { set: [[1, [2]]] }, ...frames(2100, 2200), { set: [[1, [1, 2]]] }, ...frames(2210), { set: [[1, [2]]] }, ...frames(2220), { set: [[0, OFF]] }, ...frames(2230, 2310, 2330, 3100, 4000)]
	},
	{
		name: 'unmount',
		spec: ['transition.stop'],
		description: 'A component is unmounted while intros and outros of its content play or wait for their delays: their styles are removed, and nothing calls tick or dispatches an event afterwards',
		vars: [cond(true), cond(true), list([1, 2])],
		raws: [full({ duration: 100 }), full({ delay: 60, duration: 200 }), full({ duration: 400 })],
		fns: [...plain([{}, {}, {}]), { deferred: true, cfgs: [1] }],
		prog: [
			{ if: 1, var: 0, kids: [el(1, [both(2)]), el(2, [outro(1)]), el(3, [both(1)]), el(4, [both(3)]), { if: 2, var: 1, kids: [el(5, [both(2)]), el(6, [only(1), outro(1)])] }] },
			{ each: 3, var: 2, body: [el(7, [both(2)]), el(8, [only(1), outro(0)])] }
		],
		steps: [...frames(50, 80), { set: [[1, OFF], [2, [2, 3]]] }, ...frames(90, 100), { set: [[0, OFF]] }, ...frames(120)],
		unmount: [130, 180, 240, 500, 1000]
	},
	{
		name: 'unmount-same-flush',
		spec: ['transition.stop'],
		description: 'A component is unmounted before any frame, just after intros and outros have been requested: none of them starts later',
		vars: [cond(true), cond(false)],
		raws: [full({ delay: 40, duration: 100 }), full({ duration: 100 })],
		fns: [...plain([{}, {}]), { deferred: true, cfgs: [0] }],
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [outro(1)]), el(3, [both(2)])] }, { if: 2, var: 1, kids: [el(4, [both(0)]), el(5, [only(1)]), el(6, [both(2)])] }],
		steps: [...frames(500), { set: [[0, OFF], [1, ON]] }],
		unmount: [510, 540, 700]
	},
	{
		name: 'defect-unmount',
		spec: ['transition.stop'],
		description: 'A component is unmounted after two and three reversals within the delay: also the first run, which the waiting runs were to replace and which still plays, is aborted',
		vars: [cond(false), cond(false)],
		raws: [full({ delay: 100, duration: 1000 }), { delay: 100, duration: 1000, css: true }, { delay: 100, duration: 1000, tick: true }],
		fns: plain([{}, {}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)]), el(3, [both(2)])] }, { if: 2, var: 1, kids: [el(4, [both(0)])] }],
		steps: [{ set: [[0, ON], [1, ON]] }, ...frames(100, 200), { set: [[0, OFF], [1, OFF]] }, ...frames(210), { set: [[0, ON], [1, ON]] }, ...frames(220), { set: [[0, OFF]] }, ...frames(230)],
		unmount: [240, 310, 330, 1100, 2000]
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
/** Durations and frames at multiples of 10, so that every run is due at a frame. @param {number} seed @returns {Scenario} */
function random(seed) {
	const r = rng(seed);
	const n = (/** @type {number} */ k) => Math.floor(r() * k);
	let id = 0;
	/** @returns {Dir[]} */
	const dirs = () => {
		const ds = [[both(n(4))], [only(n(4)), outro(n(4))], [both(n(4))], [outro(n(4))], [only(n(4))]][n(5)];
		return n(2) ? everywhere(...ds) : ds;
	};
	/** @param {number} depth @returns {Node_[]} */
	const nodes = (depth) => [el(++id, dirs()), el(++id, dirs(), { kids: depth ? [{ if: ++id, var: 1, kids: nodes(0) }] : [] })];
	/** @type {Scenario['steps']} */
	const steps = [];
	/** @type {number[][]} */
	const state = [OFF, ON, [1, 2]];
	let now = 0;
	for (let i = 0; i < 9; i++) {
		const v = i ? n(3) : 0;
		const lists = [[], [1], [2], [1, 2], [2, 3], [3, 1, 2]];
		state[v] = v === 2 ? lists[n(6)] : state[v].length ? OFF : ON;
		/** @type {[number, number[]][]} */
		const set = [[v, state[v]]];
		if (i && v !== 1 && n(3) === 0) set.push([1, (state[1] = state[1].length ? OFF : ON)]);
		steps.push({ set });
		for (let k = [1, 2, 3, 5, 14][n(5)]; k; k--) steps.push({ frame: (now += 10) });
	}
	return {
		name: `random-${seed}`,
		spec: ['transition.stop'],
		description: 'A random template with transitions and random steps that destroy content while its transitions run',
		vars: [cond(false), cond(true), list([1, 2])],
		raws: [full({ duration: 100 }), full({ delay: 20, duration: 100 }), full({ duration: 200 }), full({ delay: 30 })],
		fns: [{ cfgs: [0] }, { cfgs: [1], deferred: n(2) === 0 }, { cfgs: [2], deferred: n(2) === 0 }, { cfgs: [3] }],
		prog: [{ if: ++id, var: 0, kids: nodes(1) }, { each: ++id, var: 2, body: [el(++id, dirs())] }],
		steps
	};
}
/** A random scenario that ends with an unmount in place of its last step. @param {number} seed @returns {Scenario} */
function random_unmount(seed) {
	const s = random(seed);
	const last = s.steps.findLastIndex((t) => 'set' in t);
	const steps = s.steps.slice(0, last);
	const now = Math.max(0, ...steps.map((t) => ('frame' in t ? t.frame : 0)));
	return {
		...s,
		name: `unmount-${s.name}`,
		description: 'A random template with transitions and random steps, after which the component is unmounted while transitions run',
		steps,
		unmount: [10, 30, 70, 150, 400].map((t) => now + t)
	};
}
/** Seeds; a scenario whose expected log depends on the order within a frame is skipped, and one that destroys fewer than 3 runs in progress. @type {number[]} */
const SEEDS = Array.from({ length: 120 }, (_, i) => i + 201);
const RANDOM = 10;
const UNMOUNT_SEEDS = Array.from({ length: 120 }, (_, i) => i + 401);
const UNMOUNT_RANDOM = 5;

// ---- the tests -----------------------------------------------------------------------------------
const TEST = (/** @type {Scenario} */ s, /** @type {any[]} */ steps, target = s.unmount ? 'section' : 'target') => `// Generated by tools/lean-packages/13-transitions-11.js from the Lean model
// (formal/lean/SvelteRender/Pkg13Transitions11*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * What the mount and each step do, for each directive of each element, in order: [time, event],
 * [time, 'tick', t, u], [time, 'css', t, u], or [time, 'keyframes', t1, target] for the calls of css of a
 * run that starts; and the elements that are in the document afterwards: a number for each node, and its opacity.
 * An element that has been removed has no opacity: its runs are aborted.
 * @type {any[]}
 */
const steps = [
${steps.map((x) => '\t' + JSON.stringify(x)).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(s.spec)},
	description: ${JSON.stringify(`${s.description} (generated from the Lean model; client only: hydration plays no intros)`)},
	kind: 'runtime',
	modes: ['client'],
${s.name.startsWith('defect-') ? '\tisolate: true, // a run that is not aborted would call tick in later tests\n' : ''}
	test({ target, ${s.unmount ? 'instance, ' : ''}assert, flushSync, raf, logs, window }) {
		const near = (/** @type {number} */ a, /** @type {number} */ b) => typeof a === 'number' && Math.abs(a - b) < 1e-9;
		const animate = window.Element.prototype.animate;
		// \`currentTime\` of the fake animations is that of the last update: a run that reads the progress of a run
		// whose animation was created later would get an old value. Web Animations compute it from the clock
		window.Element.prototype.animate = function (/** @type {any} */ keyframes, /** @type {any} */ options) {
			const animation = animate.call(this, keyframes, options);
			const own = Object.getOwnPropertyDescriptor(animation, 'currentTime');
			if (own && 'value' in own) {
				let value = own.value;
				const start = window.performance.now();
				Object.defineProperty(animation, 'currentTime', {
					configurable: true,
					get: () => (animation.playState === 'running' ? Math.min(window.performance.now() - start, Math.round(options.duration)) : value),
					set: (v) => (value = v)
				});
			}
			return animation;
		};
		try {
${s.unmount ? `			const section = /** @type {HTMLElement} */ (target.querySelector('section'));
			instance.start();
			flushSync();
` : ''}			const buttons = ${target}.querySelectorAll('button');
			let sets = 0;
			let start = 0;
			/** The node of each number. @type {Map<number, Element>} */
			const nodes = new Map();
			for (const [i, step] of steps.entries()) {
				if (step.set) {
					buttons[sets++].click();
					flushSync();
				} else if (step.frame !== undefined) raf.tick(step.frame);
${s.unmount ? `				else if (step.unmount) {
					instance.stop();
					flushSync();
				}
` : ''}				const lines = logs.slice(start).map((l) => JSON.parse(String(l)));
				start = logs.length;
				/** @type {Record<string, any[][]>} */
				const actual = {};
				for (const [key, ...entry] of lines) if (entry[1] !== 'call') (actual[key] ??= []).push(entry);
				const at = 'step ' + i + (step.frame === undefined ? '' : ' (frame at ' + step.frame + ')') + ', ';
				assert.deepEqual(Object.keys(actual).sort(), Object.keys(step.logs).sort(), at + 'directives that did something: ' + JSON.stringify(actual));
				for (const key of Object.keys(actual)) {
					const got = actual[key];
					const text = at + key + ': ' + JSON.stringify(got);
					let k = 0;
					for (const [time, name, ...args] of step.logs[key]) {
						if (name === 'keyframes') {
							const [t1, target] = args;
							let n = k;
							while (n < got.length && got[n][1] === 'css') n++;
							const calls = got.slice(k, n);
							k = n;
							assert.ok(calls.length >= 2, text + ': at least two keyframes');
							for (const [j, [t0, , t, u]] of calls.entries()) {
								const p = j / (calls.length - 1);
								const want = t1 + (target - t1) * p;
								assert.ok(t0 === time && near(t, want) && near(u, 1 - want), text + ': keyframe ' + j + ' expected [' + time + ', ' + want + ']');
							}
						} else {
							const entry = got[k++] ?? [];
							const want = JSON.stringify([time, name, ...args]);
							assert.ok(entry[0] === time && entry[1] === name && entry.length === args.length + 2, text + ': expected ' + want);
							assert.ok(args.every((/** @type {number} */ a, /** @type {number} */ j) => near(entry[j + 2], a)), text + ': expected ' + want);
						}
					}
					assert.equal(k, got.length, text + ': nothing else, expected ' + JSON.stringify(step.logs[key]));
				}
				const elements = [...${target}.querySelectorAll('output div')];
				assert.deepEqual(elements.map((e) => e.id).sort(), Object.keys(step.elements).sort(), at + 'elements');
				for (const element of elements) {
					const [id, opacity] = step.elements[element.id];
					if (!nodes.has(id)) {
						assert.ok(![...nodes.values()].includes(element), at + element.id + ' is a new element');
						nodes.set(id, element);
					}
					assert.ok(nodes.get(id) === element, at + element.id + ' is the same element as before');
					if (opacity === undefined) continue;
					const got = /** @type {HTMLElement} */ (element).style.opacity;
					// jsdom rounds numbers to 4 decimals
					assert.ok(opacity === null ? got === '' : got !== '' && Math.abs(Number(got) - opacity) < 1.01e-4, at + element.id + ' has the opacity "' + got + '", expected ' + opacity);
				}
				for (const node of nodes.values()) {
					if (!node.isConnected) assert.equal(/** @type {HTMLElement} */ (node).style.opacity, '', at + node.id + ' has been removed and has no styles of its runs');
				}
			}
		} finally {
			window.Element.prototype.animate = animate;
		}
	}
});
`;

const all = [...SCENARIOS, ...SEEDS.map(random), ...UNMOUNT_SEEDS.map(random_unmount)];
if (new Set(SCENARIOS.map((s) => s.name)).size !== SCENARIOS.length) throw new Error('two scenarios have the same name');
const outs = JSON.parse(execFileSync(BIN, ['transition-stop'], { input: JSON.stringify(all.map(input)), encoding: 'utf8', maxBuffer: 1 << 28 }));
if (!Array.isArray(outs)) throw new Error(JSON.stringify(outs));
const randoms = { random: 0, unmount: 0 };
for (const [i, s] of all.entries()) {
	const rand = s.name.startsWith('random-') ? 'random' : s.name.startsWith('unmount-random-') ? 'unmount' : undefined;
	if (rand && randoms[rand] === (rand === 'random' ? RANDOM : UNMOUNT_RANDOM)) continue;
	/** @type {any[]} */
	let steps;
	try {
		// the block of a variable that nothing writes is static: the reference plays its local intros when the unit around it is selected
		// again (Annex F, sec-annex-f-resume-static-block)
		if (rand && !s.steps.some((t) => 'set' in t && t.set.some(([v]) => v === 1))) throw new Error('the nested block is static');
		steps = expected(s, outs[i]);
		// the runs in progress that the destruction of their content aborts, and whether their manager held them
		const last = outs[i].unmounted?.[0].stopped ?? [];
		if (s.unmount && last.length < 3) throw new Error('the unmount aborts fewer than 3 runs');
		const stopped = [...outs[i].stopped.flat(), ...last];
		const defect = stopped.some((/** @type {any[]} */ [, held]) => !held);
		if (stopped.length < 3) throw new Error('fewer than 3 runs are destroyed');
		if (defect !== s.name.startsWith('defect-')) throw new Error(defect ? 'the reference does not abort a run that a waiting run was to replace' : 'every run is held');
	} catch (e) {
		if (rand) continue;
		throw new Error(`${s.name}: ${e}`, { cause: e });
	}
	if (rand) randoms[rand]++;
	for (const [f, text] of Object.entries(sources(s))) files.set(`${s.name}/${f}`, text);
	files.set(`${s.name}/test.js`, TEST(s, steps));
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
