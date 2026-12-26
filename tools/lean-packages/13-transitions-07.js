#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-07) for the direction and the reversal of
 * transitions from the Lean model: `svelte-model transition-reversal`
 * (formal/lean/SvelteRender/Pkg13Transitions07*.lean).
 *
 * A scenario is a template of elements with transition directives in if and keyed each blocks, with configurations
 * that have `css` and `tick`, and steps: flushes that write variables, and animation frames.
 *
 * After each step the test compares, for each directive of each element, in order and with the clock time, the
 * start and end events and the calls of `tick` and `css`, as the tests of 13-transitions-05; which elements are in the
 * document, and that an element that the model keeps is the same node (content that is selected again is not
 * recreated); and the opacity that the runs give to each element, except in scenarios with an easing function.
 *
 * Families: hand-written scenarios (see SCENARIOS) and random-*: random templates and steps.
 *
 * The model has the runs that StopTransitions (sec-stoptransitions) leaves running, as the reference: a run that
 * another one waits to replace. This contradicts transition.stop, so a scenario in which a run acts after its element
 * has been destroyed is not used.
 *
 *   node tools/lean-packages/13-transitions-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-13-transitions-07';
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
	return { prog: nodes(s.prog), raws: s.raws, texts: s.raws.map((c) => (c.css ? ['opacity: ', { t: 1 }] : [])), fns: s.fns, env: [...s.vars.map((v, i) => [i, v.init]), ...s.fns.map((_, i) => [n + i, [i]])], intro: true, steps: s.steps };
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
		if (op.some(([q, , n, k]) => q === c && (n === 'finish' || (n === 'tick' && k === 'final')))) throw new Error(`a run ends in the frame in which its replacement starts: run ${c} at ${at}`);
		if (ended.has(c)) return;
		if (b.end !== undefined && b.end <= at) throw new Error(`a run is due to end in the frame in which its replacement starts: run ${c} at ${at}`);
	};
	/** @type {Set<number>} */
	const ended = new Set();
	/** The instance of the element of each run. @type {Record<number, number>} */
	const owner = {};
	const instance = (/** @type {number} */ i, /** @type {string} */ label) => out.elements[i]?.find((/** @type {any[]} */ e) => e[0] === label)?.[1];
	const styled = !s.raws.some((c) => c.easing);
	/** The elements with an in: and an out: directive: the fake animations write the inline style, so that one that has finished does not hide one that plays. */
	const split = new Set([...JSON.stringify(s.prog).matchAll(/"el":(\d+),"dirs":\[\{[^\]]*\},\{/g)].map((m) => `e${m[1]}`));
	return out.ops.map((/** @type {any[]} */ op, /** @type {number} */ i) => {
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
				(logs[key] ??= []).push([at, 'keyframes', num(rest[0]), num(rest[1]), s.raws[run.cfg].easing ?? null]);
			} else {
				(logs[key] ??= []).push([at, name, num(rest[1]), num(rest[2])]);
			}
		}
		for (const [r, , name, k] of op) if (name === 'finish' || (name === 'tick' && k === 'final')) ended.add(r);
		const labels = out.elements[i].map((/** @type {any[]} */ e) => e[0]);
		if (new Set(labels).size !== labels.length) throw new Error('two elements have the same id');
		const opacity = Object.fromEntries(out.styles[i].map((/** @type {any[]} */ [label, values]) => [label, values.length ? num(values[0][1]) : null]));
		const elements = Object.fromEntries(out.elements[i].map((/** @type {any[]} */ [label, id]) => [label, [id, ...(styled && (opacity[label] === null || !split.has(label.split('-')[0])) ? [opacity[label]] : [])]]));
		return { ...(step ? ('set' in step ? { set: true } : { frame: step.frame }) : {}), logs, elements };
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

const REVERSED = [full({ duration: 100 }), full({ delay: 30, duration: 100 }), full({ duration: 400 })];
/** The progress goes below 0 and above 1. */
const BACK = [{ duration: 400000, easing: 'backIn', tick: true }, { duration: 400000, easing: 'backOut', tick: true }, full({ duration: 1000, easing: 'cubicInOut' })];

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'direction',
		spec: ['transition.direction'],
		description: 'transition: plays an intro and an outro and reverses the one that runs, in: plays only intros, and out: only outros',
		vars: [cond(false)],
		raws: [full({ duration: 100 }), full({ duration: 200 })],
		fns: plain([{}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [only(0)]), el(3, [outro(0)]), el(4, [only(0), outro(1)]), el(5, [both(1)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(50), { set: [[0, OFF]] }, ...frames(60), { set: [[0, ON]] }, ...frames(80, 400), { set: [[0, OFF]] }, ...frames(500, 700)]
	},
	{
		name: 'intro-to-outro',
		spec: ['transition.reverse.intro-to-outro', 'transition.direction'],
		description: 'Content removed while its intro runs: the outro starts at the progress of the intro, takes this part of its duration after its delay, and there is no introend; also at the start and the end of the intro, and for an intro that waits',
		vars: [cond(false), cond(false), cond(false)],
		raws: REVERSED,
		fns: [...plain(REVERSED), { deferred: true, cfgs: [0] }],
		prog: [0, 1, 2].map((v) => ({ if: v + 1, var: v, kids: [0, 1, 2, 3].map((f) => el(10 * (v + 1) + f, [both(f)])) })),
		steps: [{ set: [[0, ON], [1, ON], [2, ON]] }, ...frames(10), { set: [[0, OFF]] }, ...frames(15, 60), { set: [[1, OFF]] }, ...frames(90, 95, 99), { set: [[2, OFF]] }, ...frames(100, 130, 190, 250, 600)]
	},
	{
		name: 'outro-to-intro',
		spec: ['transition.reverse.outro-to-intro', 'transition.direction'],
		description: 'Content selected again while its outro runs is the same element: the intro starts at the progress of the outro, takes the rest of its duration, and there is no outroend; also several times, and for an outro that waits',
		vars: [cond(true), cond(true)],
		raws: REVERSED,
		fns: [...plain(REVERSED), { deferred: true, cfgs: [1] }],
		prog: [
			{ if: 1, var: 0, kids: [...[0, 1, 2, 3].map((f) => el(f + 1, [both(f)])), el(5, [], { kids: [{ if: 6, var: 0, kids: [el(7, everywhere(both(0)))] }] })] },
			{ if: 2, var: 1, kids: [el(8, [both(2)]), el(9, [both(1)])] }
		],
		steps: [...frames(500), { set: [[0, OFF]] }, ...frames(530), { set: [[1, OFF]] }, ...frames(540), { set: [[0, ON]] }, ...frames(577), { set: [[1, ON]] }, ...frames(600), { set: [[0, OFF]] }, ...frames(605), { set: [[0, ON]] }, ...frames(620, 629, 640, 650, 700, 1200)]
	},
	{
		name: 'reverse-easing',
		spec: ['transition.reverse.intro-to-outro', 'transition.reverse.outro-to-intro'],
		description: 'A reversal of a run whose progress is below 0 or above 1: the duration is the configured one times the absolute value of the distance',
		vars: [cond(false)],
		raws: BACK,
		fns: plain(BACK),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)])] }, { if: 2, var: 0, kids: [el(3, [both(2)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(500, 200000), { set: [[0, OFF]] }, ...frames(200000, 210000, 235078, 235079, 600000, 700000), { set: [[0, ON]] }, ...frames(700500, 900000), { set: [[0, OFF]] }, ...frames(900001, 1000000, 1500000)]
	},
	{
		name: 'reverse-delay',
		spec: ['transition.reverse.delay'],
		description: 'The run that is reversed goes on during the delay of the run that replaces it, which starts from the progress reached at the end of the delay; it may start or come to its end during this delay',
		vars: [cond(false), cond(false)],
		raws: [full({ delay: 40, duration: 100 }), full({ delay: 40, duration: 200 }), full({ delay: 80, duration: 50 })],
		fns: [...plain([{}, {}, {}]), { deferred: true, cfgs: [1] }],
		prog: [
			{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)]), el(3, [both(3)])] },
			{ if: 2, var: 1, kids: [el(4, [both(2)]), el(5, [both(1)])] }
		],
		steps: [
			{ set: [[0, ON], [1, ON]] }, ...frames(20, 40, 60), { set: [[0, OFF]] }, ...frames(80, 85), { set: [[1, OFF]] }, ...frames(99, 100, 125), { set: [[0, ON]] }, ...frames(135, 160, 165), { set: [[1, ON]] },
			...frames(170, 200, 205, 230, 240, 245, 250, 600)
		]
	},
	{
		name: 'continue',
		spec: ['transition.inout.continue', 'transition.direction'],
		description: 'The intro of an in: directive goes on when its content is removed, alongside the outro of an out: directive, dispatches introend, and lasts until the content is destroyed',
		vars: [cond(false)],
		raws: [full({ duration: 100 }), full({ duration: 200 }), full({ delay: 30, duration: 100 })],
		fns: [...plain([{}, {}, {}]), { deferred: true, cfgs: [0] }],
		prog: [{ if: 1, var: 0, kids: [el(1, [only(0), outro(1)]), el(2, [only(1), outro(0)]), el(3, [only(0)]), el(4, [only(2)]), el(5, [only(3), outro(2)]), el(6, [outro(1)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(20), { set: [[0, OFF]] }, ...frames(29, 30, 60, 99, 100, 125, 130, 210, 220)]
	},
	{
		name: 'restart',
		spec: ['transition.inout.restart', 'transition.direction'],
		description: 'Content with in: and out: that is selected again while its outro runs: the outro is aborted, its styles are removed, tick is called with 1 and 0, and the intro starts again from 0; the element is not recreated',
		vars: [cond(false)],
		raws: [full({ duration: 100 }), full({ duration: 200 }), full({ delay: 30, duration: 100 }), { duration: 100, css: true }],
		fns: [...plain([{}, {}, {}, {}]), { deferred: true, cfgs: [1] }],
		prog: [{ if: 1, var: 0, kids: [el(1, [only(0), outro(1)]), el(2, [only(1), outro(1)]), el(3, [outro(1)]), el(4, [only(2)]), el(5, [only(2), outro(2)]), el(6, [outro(3)]), el(7, [only(4), outro(4)])] }],
		steps: [
			{ set: [[0, ON]] }, ...frames(50), { set: [[0, OFF]] }, ...frames(60, 90), { set: [[0, ON]] }, ...frames(100, 120, 189, 190, 400), { set: [[0, OFF]] }, ...frames(410), { set: [[0, ON]] }, { set: [[0, OFF]] }, ...frames(440),
			{ set: [[0, ON]] }, ...frames(470, 700)
		]
	},
	{
		name: 'other-flushes',
		spec: ['transition.reverse.delay', 'transition.reverse.intro-to-outro', 'transition.reverse.outro-to-intro', 'transition.inout.continue'],
		description: 'Flushes that change other content disturb neither the runs that play, nor those that wait to replace them, nor the intro of an in: directive of removed content; with configurations that have only css or only tick',
		vars: [cond(false), cond(false)],
		raws: [{ delay: 40, duration: 100, css: true }, { delay: 40, duration: 100, tick: true }, { duration: 200, css: true }, { duration: 200, tick: true }],
		fns: plain([{}, {}, {}, {}]),
		prog: [
			{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)]), el(3, [both(2)]), el(4, [both(3)]), el(5, [only(2), outro(3)]), el(6, [only(3), outro(2)])] },
			{ if: 2, var: 1, kids: [el(7, [both(2)]), el(8, [])] }
		],
		steps: [
			{ set: [[0, ON]] }, ...frames(20), { set: [[1, ON]] }, ...frames(40, 90), { set: [[0, OFF]] }, { set: [[1, OFF]] }, ...frames(110), { set: [[1, ON]] }, ...frames(130, 150), { set: [[1, OFF]] }, ...frames(160),
			{ set: [[0, ON]] }, { set: [[1, ON]] }, ...frames(180), { set: [[1, OFF]] }, ...frames(200, 230, 300, 700)
		]
	},
	{
		name: 'each',
		spec: ['transition.reverse.outro-to-intro', 'transition.reverse.intro-to-outro', 'transition.inout.restart', 'transition.inout.continue'],
		description: 'Items of an each block that are removed and selected again at different times keep their elements and reverse or restart their own transitions',
		vars: [list([1, 2])],
		raws: [full({ duration: 100 }), full({ duration: 200 })],
		fns: plain([{}, {}]),
		prog: [{ each: 1, var: 0, body: [el(1, [both(1)]), el(2, [only(0), outro(1)])] }],
		steps: [
			...frames(20), { set: [[0, [2, 3]]] }, ...frames(40, 60), { set: [[0, [3, 1]]] }, ...frames(90), { set: [[0, []]] }, ...frames(100), { set: [[0, [2, 1, 3]]] }, ...frames(130, 160), { set: [[0, [1]]] }, ...frames(180, 1000)
		]
	},
	{
		name: 'stop',
		spec: ['transition.stop'],
		description: 'Content that is destroyed without waiting while its intros, its outros, runs that wait and runs that have replaced others are in progress: nothing calls tick or dispatches an event afterwards',
		vars: [cond(true), cond(false), cond(true)],
		raws: [full({ duration: 100 }), full({ delay: 60, duration: 100 }), full({ duration: 300 })],
		fns: [...plain([{}, {}, {}]), { deferred: true, cfgs: [2] }],
		prog: [
			{ if: 1, var: 0, kids: [
				el(1, [], { kids: [
					{ if: 2, var: 1, kids: [el(2, [both(0)]), el(3, [both(1)]), el(4, [only(2), outro(2)]), el(5, [both(3)])] },
					{ if: 3, var: 2, kids: [el(6, [both(2)]), el(7, [outro(2)]), el(8, [outro(1)])] }
				] })
			] }
		],
		steps: [
			...frames(10), { set: [[1, ON]] }, ...frames(30), { set: [[2, OFF]] }, ...frames(50), { set: [[0, OFF]] }, ...frames(60, 100, 500),
			{ set: [[0, ON], [2, ON]] }, ...frames(520), { set: [[1, OFF]] }, ...frames(530), { set: [[1, ON]] }, ...frames(540, 660), { set: [[1, OFF]] }, { set: [[0, OFF]] }, ...frames(670, 700, 2000)
		]
	},
	{
		name: 'stop-each',
		spec: ['transition.stop'],
		description: 'The runs of items and of nested content are aborted when a block around them that waits for another outro is destroyed at the end of this outro',
		vars: [cond(true), list([1, 2, 3])],
		raws: [full({ duration: 100 }), full({ duration: 400 })],
		fns: plain([{}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), { each: 2, var: 1, body: [el(2, [both(1)]), el(3, [only(1), outro(1)])] }] }],
		steps: [...frames(500), { set: [[1, [2, 4]]] }, ...frames(520), { set: [[0, OFF]] }, ...frames(560, 619, 620, 640, 2000)]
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
		spec: ['transition.direction', 'transition.reverse.intro-to-outro', 'transition.reverse.outro-to-intro', 'transition.reverse.delay', 'transition.inout.continue', 'transition.inout.restart', 'transition.stop'],
		description: 'A random template with transitions and random steps',
		vars: [cond(false), cond(true), list([1, 2])],
		raws: [full({ duration: 100 }), full({ delay: 20, duration: 100 }), full({ duration: 200 }), full({ delay: 30 })],
		fns: [{ cfgs: [0] }, { cfgs: [1], deferred: n(2) === 0 }, { cfgs: [2], deferred: n(2) === 0 }, { cfgs: [3] }],
		prog: [{ if: ++id, var: 0, kids: nodes(1) }, { each: ++id, var: 2, body: [el(++id, dirs())] }],
		steps
	};
}
/** Seeds; a scenario whose expected log depends on the order within a frame is skipped. @type {number[]} */
const SEEDS = Array.from({ length: 60 }, (_, i) => i + 101);
const RANDOM = 10;

// ---- the tests -----------------------------------------------------------------------------------
const TEST = (/** @type {Scenario} */ s, /** @type {any[]} */ steps) => `// Generated by tools/lean-packages/13-transitions-07.js from the Lean model
// (formal/lean/SvelteRender/Pkg13Transitions07*.lean, Annex D). Do not edit: regenerate.
import * as easing from 'svelte/easing';
import { defineTest } from '#harness';

/**
 * What the mount and each step do, for each directive of each element, in order: [time, event],
 * [time, 'tick', t, u], [time, 'css', t, u], or [time, 'keyframes', t1, target, easing] for the calls of css of a
 * run that starts; and the elements that are in the document afterwards: a number for each node, and its opacity.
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
			/** The node of each number. @type {Map<number, Element>} */
			const nodes = new Map();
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
				}
				const elements = [...target.querySelectorAll('output div')];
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
const outs = JSON.parse(execFileSync(BIN, ['transition-reversal'], { input: JSON.stringify(all.map(input)), encoding: 'utf8', maxBuffer: 1 << 28 }));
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
		throw new Error(`${s.name}: ${e}`, { cause: e });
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
