#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-05) for the calls of `css` and `tick` and
 * the transition events of transition runs from the Lean model: `svelte-model transition-log`
 * (formal/lean/SvelteRender/Pkg13Transitions05*.lean).
 *
 * A scenario is a template of elements with transition and animate directives in if and keyed each blocks, with
 * configurations that have `css` and `tick`, and steps: flushes that write variables, and animation frames.
 *
 * After each step the test compares, for each directive of each element, in order and with the clock time: the
 * start and end events, every call of `tick` with both arguments, and the calls of `css`. The number of keyframes is
 * implementation-defined: the calls of `css` of a run that starts are compared with the progress at k / n for the
 * n + 1 calls that there are. The order between directives is not compared, except (`sync`) that a
 * run without delay and duration starts and finishes before anything else happens.
 *
 * Families: hand-written scenarios (see SCENARIOS) and random-*: random templates and steps.
 *
 *   node tools/lean-packages/13-transitions-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-13-transitions-05';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/**
 * @typedef {{ in?: boolean, out?: boolean, global?: boolean, fn: number }} Dir
 * @typedef {{ el: number, dirs: Dir[], anim?: number, kids?: Node_[] } | { if: number, var: number, kids: Node_[] } | { each: number, var: number, body: Node_[] }} Node_
 * @typedef {{ delay?: number, duration?: number, easing?: string, css?: boolean, tick?: boolean }} Raw
 * @typedef {{ kind: 'cond' | 'list', init: number[] }} Var
 * @typedef {{ name: string, spec: string[], description: string, prog: Node_[], vars: Var[], raws: Raw[], fns: { deferred?: boolean, cfgs: number[] }[], steps: ({ set: [number, number[]][] } | { frame: number })[], sync?: boolean }} Scenario
 */

/** The value of a variable in the component. @param {Var} v @param {number[]} x */
const jsVar = (v, x) => (v.kind === 'cond' ? String(x.length > 0) : JSON.stringify(x));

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
					if (n.anim !== undefined) attrs.push(`animate:a${n.anim}`);
					if (n.dirs.length) attrs.push(...['introstart', 'introend', 'outrostart', 'outroend'].map((e) => `on${e}={${n.dirs.some((d) => d.in && d.out) ? 'event_both' : 'event'}}`));
					return `${tab}<div ${attrs.join(' ')}>${kids(n.kids ?? [], suffix)}</div>`;
				}
				if ('if' in n) return `${tab}{#if v${n.var}}${kids(n.kids, suffix)}{/if}`;
				return `${tab}{#each v${n.var} as k${n.each} (k${n.each})}${kids(n.body, `${suffix}-\${k${n.each}}`)}{/each}`;
			})
			.join('\n');
	const body = nodes(s.prog, '', '\t');
	/** @type {string[]} */
	const names = [...new Set([...body.matchAll(/(?:in|out|transition|animate):([fa]\d+)|\{(event\w*)\}/g)].map((m) => m[1] ?? m[2]))].sort();
	const sets = s.steps.flatMap((t) => ('set' in t ? [t.set] : []));
	const raw = (/** @type {Raw} */ c, /** @type {number} */ i) => {
		const props = [];
		if (c.delay !== undefined) props.push(`delay: ${c.delay}`);
		if (c.duration !== undefined) props.push(`duration: ${c.duration}`);
		if (c.easing) props.push(`easing: easing.${c.easing}`);
		if (c.css) props.push('css: css(key)');
		if (c.tick) props.push('tick: tick(key)');
		return `\t/* ${i} */ (/** @type {string} */ key) => ({ ${props.join(', ')} })`;
	};
	const anims = [...new Set([...body.matchAll(/animate:a(\d+)/g)].map((m) => Number(m[1])))].sort((a, b) => a - b);
	return {
		'main.svelte': `<script>
	import { ${names.join(', ')} } from './trace.js';

${s.vars.map((v, i) => `	let v${i} = $state.raw(${jsVar(v, v.init)});`).join('\n')}
</script>

${sets.map((set) => `<button onclick={() => { ${set.map(([v, x]) => `v${v} = ${jsVar(s.vars[v], x)};`).join(' ')} }}>set</button>`).join('\n')}

<output>
${body}
</output>
`,
		'trace.js': `import * as easing from 'svelte/easing';

/** Every line has the element and its directive, the clock time, and what happens. @param {string} key @param {any[]} rest */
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
${anims.map((a) => `export const a${a} = (/** @type {Element} */ node) => configs[${a}](\`\${node.id} animate\`);`).join('\n')}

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
				? { el: x.el, dirs: x.dirs.map((d) => ({ ...d, fn: n + d.fn })), ...(x.anim === undefined ? {} : { anim: x.anim }), kids: nodes(x.kids ?? []) }
				: 'if' in x ? { ...x, kids: nodes(x.kids) } : { ...x, body: nodes(x.body) }
		);
	return { prog: nodes(s.prog), raws: s.raws, fns: s.fns, env: [...s.vars.map((v, i) => [i, v.init]), ...s.fns.map((_, i) => [n + i, [i]])], intro: true, steps: s.steps };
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
const DIRS = ['in', 'out', 'both', 'animate'];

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
		if (op.some(([q, , n, k]) => q === c && (n === 'finish' || (n === 'tick' && k === 'final')))) throw new Error('a run ends in the frame in which its replacement starts');
		if (ended.has(c)) return;
		if (b.end !== undefined && b.end <= at) throw new Error('a run is due to end in the frame in which its replacement starts');
	};
	/** @type {Set<number>} */
	const ended = new Set();
	return out.ops.map((/** @type {any[]} */ op, /** @type {number} */ i) => {
		/** @type {Record<string, any[]>} */
		const logs = {};
		const step = i ? s.steps[i - 1] : undefined;
		for (const [r, t, name, ...rest] of op) {
			const run = out.runs[r];
			const key = `${run.el} ${DIRS[run.dir]}`;
			const at = int(t);
			if (name === 'request') {
				continue;
			}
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
				(logs[key] ??= []).push([at, 'keyframes', num(rest[0]), num(rest[1]), s.raws[run.cfg].easing ?? null]);
			} else {
				(logs[key] ??= []).push([at, name, num(rest[1]), num(rest[2])]);
			}
		}
		for (const [r, , name, k] of op) if (name === 'finish' || (name === 'tick' && k === 'final')) ended.add(r);
		return { ...(step ? ('set' in step ? { set: true } : { frame: step.frame }) : {}), logs };
	});
}

// ---- scenarios -----------------------------------------------------------------------------------
/** @param {number} fn @returns {Dir} */
const both = (fn) => ({ in: true, out: true, fn });
/** @param {number} fn @returns {Dir} */
const only = (fn) => ({ in: true, fn });
/** @param {number} fn @returns {Dir} */
const outro = (fn) => ({ out: true, fn });
/** @param {number} n @param {Dir[]} dirs @param {{ anim?: number, kids?: Node_[] }} [rest] @returns {Node_} */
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

const DELAYS = [full({ duration: 100 }), full({ delay: 30, duration: 100 }), full({ delay: 50 }), full({ delay: 80, duration: 40 })];
const EASINGS = [undefined, 'linear', 'cubicInOut', 'quadOut', 'backIn', 'bounceOut'].map((easing) => full({ duration: 160, ...(easing ? { easing } : {}) }));
const REVERSED = [full({ duration: 100 }), full({ delay: 40, duration: 100 }), full({ duration: 100, easing: 'cubicInOut' })];
const ZERO = [full({}), full({ delay: 0, duration: 0 }), { css: true }, { tick: true }, full({ duration: 100 })];

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'delay',
		spec: ['transition.run.delay', 'transition.run.zero', 'transition.run.tick', 'transition.run.easing'],
		description: 'Runs with delays: no start event before the delay has elapsed, and a run that a late animation frame starts plays from the time of the frame',
		vars: [cond(false)],
		raws: DELAYS,
		fns: plain(DELAYS),
		prog: [{ if: 1, var: 0, kids: DELAYS.flatMap((_, i) => [el(2 * i + 1, [both(i)]), el(2 * i + 2, [only(i), outro((i + 1) % 4)])]) }],
		steps: [{ set: [[0, ON]] }, ...frames(1, 29, 30, 49, 64, 79, 85, 130, 400), { set: [[0, OFF]] }, ...frames(429, 430, 449, 450, 479, 480, 700)]
	},
	{
		name: 'tick',
		spec: ['transition.run.tick', 'transition.run.u', 'transition.events.order', 'transition.run.css-upfront'],
		description: 'tick is called once on each animation frame while a run plays, and once more with the final progress before the end event, at mount and later',
		vars: [cond(true)],
		raws: [full({ duration: 100 }), { duration: 60, tick: true }, { duration: 60, css: true }],
		fns: plain([{}, {}, {}]),
		prog: [
			{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [only(1), outro(0)]), el(3, [both(2)])] },
			el(4, [{ ...both(1) }])
		],
		steps: [...frames(0, 0, 15, 16, 59, 60, 61, 99, 100, 101), { set: [[0, OFF]] }, ...frames(101, 140, 141, 161, 200, 201, 300)]
	},
	{
		name: 'easing',
		spec: ['transition.run.easing', 'transition.run.u'],
		description: 'The progress is the easing of the elapsed fraction of the duration, for css and tick, intros and outros; without an easing it is the fraction',
		vars: [cond(false)],
		raws: EASINGS,
		fns: plain(EASINGS),
		prog: [{ if: 1, var: 0, kids: EASINGS.map((_, i) => el(i + 1, [i % 2 ? only(i) : both(i), ...(i % 2 ? [outro(i)] : [])])) }],
		steps: [{ set: [[0, ON]] }, ...frames(20, 40, 80, 128, 160), { set: [[0, OFF]] }, ...frames(200, 220, 288, 320)]
	},
	{
		name: 'reversal',
		spec: ['transition.run.easing', 'transition.events.deactivated', 'transition.events.order', 'transition.run.u'],
		description: 'A reversed run starts at the progress of the run that it replaces, takes a proportional part of the duration, and the replaced run dispatches no end event',
		vars: [cond(false), cond(false)],
		raws: REVERSED,
		fns: plain(REVERSED),
		prog: [
			{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)])] },
			{ if: 2, var: 1, kids: [el(3, [both(2)])] }
		],
		steps: [
			{ set: [[0, ON], [1, ON]] }, ...frames(20, 40, 50), { set: [[1, OFF]] }, ...frames(60), { set: [[0, OFF]] }, ...frames(70, 100, 110), { set: [[0, ON]] }, ...frames(115, 125, 150, 170, 300),
			{ set: [[0, OFF]] }, ...frames(350), { set: [[0, ON]] }, { set: [[0, OFF]] }, ...frames(370, 395, 400, 600)
		]
	},
	{
		name: 'reversal-waiting',
		spec: ['transition.events.deactivated', 'transition.run.delay', 'transition.events.order'],
		description: 'A run that is replaced during its delay, before or after it starts, dispatches no end event, and one that is replaced in the flush after its request does nothing more',
		vars: [cond(false)],
		raws: [full({ delay: 60, duration: 100 }), full({ delay: 20 })],
		fns: plain([{}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(10), { set: [[0, OFF]] }, ...frames(30, 72, 200), { set: [[0, ON]] }, { set: [[0, OFF]] }, { set: [[0, ON]] }, ...frames(230, 280, 500)]
	},
	{
		name: 'reversal-later',
		spec: ['transition.reverse.delay', 'transition.run.delay', 'transition.run.easing', 'transition.events.deactivated', 'transition.run.tick'],
		description: 'A run that starts after its replacement was requested plays during the delay of the replacement, which starts from the progress that it has reached; both directions, with and without a deferred configuration',
		vars: [cond(false)],
		raws: [full({ delay: 60, duration: 100 }), full({ delay: 60, duration: 100, easing: 'quadOut' })],
		fns: [{ cfgs: [0] }, { cfgs: [1] }, { deferred: true, cfgs: [0] }],
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)]), el(3, [both(2)])] }],
		steps: [
			{ set: [[0, ON]] }, ...frames(20), { set: [[0, OFF]] }, ...frames(60, 70, 80), { set: [[0, ON]] }, ...frames(90, 120, 140, 180, 400),
			{ set: [[0, OFF]] }, ...frames(410), { set: [[0, ON]] }, ...frames(460, 465, 470, 600)
		]
	},
	{
		name: 'in-out',
		spec: ['transition.events.deactivated', 'transition.events.order', 'transition.run.tick'],
		description: 'Elements with only an in: or only an out: directive and with both: content that is selected again aborts the outro, which calls tick(1, 0) and dispatches no end event, and an intro aborts the earlier intro',
		vars: [cond(false)],
		raws: [full({ duration: 100 }), full({ duration: 200 }), full({ delay: 70, duration: 100 })],
		fns: plain([{}, {}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [only(1), outro(0)]), el(2, [outro(0)]), el(3, [outro(2)]), el(4, [only(1)]), el(5, [outro(1)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(50), { set: [[0, OFF]] }, ...frames(60, 90), { set: [[0, ON]] }, ...frames(100, 160), { set: [[0, OFF]] }, ...frames(190, 235, 500)]
	},
	{
		name: 'zero',
		spec: ['transition.run.zero', 'transition.run.tick', 'transition.events.order', 'transition.config.defaults'],
		description: 'A run without delay and duration starts and finishes when it is requested: css is called with (0, 1) for an outro and not for an intro',
		sync: true,
		vars: [cond(false)],
		raws: ZERO,
		fns: plain(ZERO),
		prog: [{ if: 1, var: 0, kids: [el(5, [both(4)]), el(1, [both(0)]), el(2, [only(1), outro(1)]), el(3, [both(2)]), el(4, [both(3)]), el(6, [only(4), outro(0)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(0, 40, 200), { set: [[0, OFF]] }, ...frames(260, 400), { set: [[0, ON]] }, ...frames(500)]
	},
	{
		name: 'deferred',
		spec: ['transition.run.zero', 'transition.run.delay', 'transition.events.deactivated', 'transition.run.easing'],
		description: 'Runs with deferred configurations: without delay and duration they start and finish within the flush, and reversals are those of other runs',
		vars: [cond(false)],
		raws: [full({}), full({ delay: 20, duration: 100 }), full({ duration: 100 })],
		fns: [{ deferred: true, cfgs: [0] }, { deferred: true, cfgs: [1] }, { deferred: true, cfgs: [2] }],
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)]), el(3, [both(2)]), el(4, [only(2), outro(0)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(19, 20, 50), { set: [[0, OFF]] }, ...frames(60, 75), { set: [[0, ON]] }, ...frames(90, 100, 200, 400), { set: [[0, OFF]] }, ...frames(600)]
	},
	{
		name: 'same-flush',
		spec: ['transition.events.deactivated', 'transition.run.zero', 'transition.events.order', 'transition.run.tick'],
		description: 'Global transitions of content that one flush selects again and removes: an intro and the outro that replaces it are requested in the same flush. A deferred intro without delay and duration has finished when the deferred outro deactivates it; the other intros do nothing',
		vars: [cond(true), cond(true)],
		raws: [full({}), full({ duration: 100 }), full({ delay: 20 })],
		fns: [{ deferred: true, cfgs: [0] }, { deferred: true, cfgs: [1] }, { cfgs: [1] }, { cfgs: [0] }, { cfgs: [2] }, { deferred: true, cfgs: [2] }],
		prog: [{ if: 1, var: 0, kids: [{ if: 2, var: 1, kids: [0, 1, 2, 3, 4, 5].map((i) => el(i + 1, everywhere(both(i)))) }, el(7, [both(1)])] }],
		steps: [...frames(200), { set: [[0, OFF]] }, ...frames(240), { set: [[0, ON], [1, OFF]] }, ...frames(250, 270, 400), { set: [[1, ON]] }, ...frames(600), { set: [[0, OFF]] }, { set: [[0, ON], [1, OFF]] }, ...frames(610, 620, 800)]
	},
	{
		name: 'each-group',
		spec: ['transition.events.deactivated', 'transition.events.order', 'transition.run.easing', 'transition.outro.each-group-resume'],
		description: 'Items of an each block: an item whose outro has finished and that waits for its outro group is selected again, and one whose outro plays',
		vars: [list([1, 2, 3])],
		raws: [full({ duration: 100 })],
		fns: plain([{}]),
		prog: [{ each: 1, var: 0, body: [el(1, [both(0)])] }],
		steps: [
			...frames(100), { set: [[0, [2, 3]]] }, ...frames(150), { set: [[0, []]] }, ...frames(180, 210), { set: [[0, [3, 1, 2]]] }, ...frames(220, 250, 400), { set: [[0, [2]]] }, ...frames(430), { set: [[0, []]] },
			...frames(520), { set: [[0, [1, 2]]] }, ...frames(540, 700)
		]
	},
	{
		name: 'animate',
		spec: ['transition.run.tick', 'transition.run.easing', 'transition.run.u', 'transition.run.delay', 'transition.run.zero', 'animate.no-events'],
		description: 'The runs of animate: directives: progress from 0 to 1, a new run for an element that moves again, and no events',
		vars: [list([1, 2, 3, 4])],
		raws: [full({ delay: 20, duration: 100, easing: 'quadOut' }), full({ duration: 50 }), full({})],
		fns: plain([{}, {}]),
		prog: [{ each: 1, var: 0, body: [el(1, [both(1)], { anim: 0 })] }, { each: 2, var: 0, body: [el(2, [], { anim: 2 })] }],
		steps: [...frames(100), { set: [[0, [2, 1, 3, 4]]] }, ...frames(119, 120, 170), { set: [[0, [1, 2, 4, 3]]] }, ...frames(180, 195, 240, 245, 400), { set: [[0, [5, 1, 2]]] }, ...frames(410, 450, 500, 600)]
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
		const ds = [[both(n(4))], [only(n(4)), outro(n(4))], [both(n(4))], [outro(n(4))]][n(4)];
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
		spec: ['transition.run.delay', 'transition.run.tick', 'transition.run.easing', 'transition.run.u', 'transition.run.zero', 'transition.events.order', 'transition.events.deactivated'],
		description: 'A random template with transitions and random steps',
		vars: [cond(false), cond(true), list([1, 2])],
		raws: [full({ duration: 100 }), full({ delay: 20, duration: 100 }), full({}), full({ delay: 30 })],
		fns: [{ cfgs: [0] }, { cfgs: [1], deferred: n(2) === 0 }, { cfgs: [2], deferred: n(2) === 0 }, { cfgs: [3] }],
		prog: [{ if: ++id, var: 0, kids: nodes(1) }, { each: ++id, var: 2, body: [el(++id, dirs())] }],
		steps
	};
}
/** Seeds; a scenario whose expected log depends on the order within a frame is skipped. @type {number[]} */
const SEEDS = Array.from({ length: 24 }, (_, i) => i + 1);
const RANDOM = 10;

// ---- the tests -----------------------------------------------------------------------------------
const TEST = (/** @type {Scenario} */ s, /** @type {any[]} */ steps) => `// Generated by tools/lean-packages/13-transitions-05.js from the Lean model
// (formal/lean/SvelteRender/Pkg13Transitions05.lean, Annex D). Do not edit: regenerate.
import * as easing from 'svelte/easing';
import { defineTest } from '#harness';

/**
 * What the mount and each step do, for each directive of each element, in order: [time, event],
 * [time, 'tick', t, u], [time, 'css', t, u], or [time, 'keyframes', t1, target, easing] for the calls of css of a
 * run that starts.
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

	test({ target, assert, flushSync, raf, logs, window }) {
		const near = (/** @type {number} */ a, /** @type {number} */ b) => typeof a === 'number' && Math.abs(a - b) < 1e-9;
		const original = window.Element.prototype.getBoundingClientRect;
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
		// rows of height 10 in the order of the children that are in the flow
		window.Element.prototype.getBoundingClientRect = function () {
			const flow = [...(this.parentElement?.children ?? [])].filter((c) => /** @type {HTMLElement} */ (c).style.position !== 'absolute');
			const top = Math.max(0, flow.indexOf(this)) * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};
		try {
			const buttons = target.querySelectorAll('button');
			let sets = 0;
			let start = 0;
			for (const [i, step] of steps.entries()) {
				if (step.set) {
					buttons[sets++].click();
					flushSync();
				} else if (step.frame !== undefined) raf.tick(step.frame);
				const lines = logs.slice(start).map((l) => JSON.parse(String(l)));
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
							const [t1, target, ease] = args;
							let n = k;
							while (n < got.length && got[n][1] === 'css') n++;
							const calls = got.slice(k, n);
							k = n;
							assert.ok(calls.length >= 2, text + ': at least two keyframes');
							for (const [j, [t0, , t, u]] of calls.entries()) {
								const p = j / (calls.length - 1);
								const want = t1 + (target - t1) * (ease === null ? p : /** @type {any} */ (easing)[ease](p));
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
				}${s.sync ? `
				// a run without delay and duration starts and finishes before anything else happens
				for (const [j, [key, , name]] of lines.entries()) {
					if (name !== 'call' || !step.sync.includes(key)) continue;
					const n = actual[key].length;
					assert.ok(lines.slice(j + 1, j + 1 + n).every((l) => l[0] === key && l[2] !== 'call') && n > 0, at + key + ' is not synchronous: ' + JSON.stringify(lines));
				}` : ''}
			}
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
			window.Element.prototype.animate = animate;
		}
	}
});
`;

const all = [...SCENARIOS, ...SEEDS.map(random)];
if (new Set(SCENARIOS.map((s) => s.name)).size !== SCENARIOS.length) throw new Error('two scenarios have the same name');
const outs = JSON.parse(execFileSync(BIN, ['transition-log'], { input: JSON.stringify(all.map(input)), encoding: 'utf8', maxBuffer: 1 << 28 }));
if (!Array.isArray(outs)) throw new Error(JSON.stringify(outs));
let randoms = 0;
for (const [i, s] of all.entries()) {
	const rand = s.name.startsWith('random-');
	if (rand && randoms === RANDOM) break;
	/** @type {any[]} */
	let steps;
	try {
		steps = expected(s, outs[i]);
	} catch (e) {
		if (rand) continue;
		throw new Error(`${s.name}: ${e}`);
	}
	if (rand) randoms++;
	if (s.sync) {
		// the directives of the runs of each step that have neither delay nor duration
		for (const [k, op] of outs[i].ops.entries()) {
			steps[k].sync = op
				.filter((/** @type {any[]} */ e) => e[2] === 'request' && !outs[i].runs[e[0]].deferred && !s.raws[outs[i].runs[e[0]].cfg].delay && !s.raws[outs[i].runs[e[0]].cfg].duration)
				.map((/** @type {any[]} */ e) => `${outs[i].runs[e[0]].el} ${DIRS[outs[i].runs[e[0]].dir]}`);
		}
		if (!steps.some((x) => x.sync.length)) throw new Error(`${s.name}: no run without delay and duration`);
	}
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
