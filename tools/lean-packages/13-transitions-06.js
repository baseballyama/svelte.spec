#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-06) for the styles that transition runs apply
 * from the Lean model: `svelte-model transition-styles` (formal/lean/SvelteRender/Pkg13Transitions06*.lean).
 *
 * A scenario is a template of elements with transition and animate directives in if and keyed each blocks, with
 * configurations whose `css` returns a text with numbers that depend on t and u, and steps: flushes that write
 * variables, and animation frames.
 *
 * After each step the test compares the value of each property in the inline style of each element, and, for each
 * directive of each element, the calls of `css` and `tick` in order, with their arguments and the clock time.
 * The number of keyframes is implementation-defined: the calls of `css` of a run that starts are compared with
 * the progress at k / n for the n + 1 calls that there are, and with an easing function that is not linear the value of a property is
 * interpolated between the two keyframes around the elapsed time for this n.
 *
 * An element for which the model has no styles must also have no animation left that sets a property: in a browser such an
 * animation would show, while the fake animations of the harness write to the inline style, where another one clears it.
 *
 * Families: hand-written scenarios (see SCENARIOS) and random-*: random templates and steps.
 *
 *   node tools/lean-packages/13-transitions-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import * as easings from 'svelte/easing';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-13-transitions-06';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/**
 * @typedef {{ in?: boolean, out?: boolean, global?: boolean, fn: number }} Dir
 * @typedef {{ el: number, dirs: Dir[], anim?: number, kids?: Node_[] } | { if: number, var: number, kids: Node_[] } | { each: number, var: number, body: Node_[] }} Node_
 * @typedef {{ delay?: number, duration?: number, easing?: string, css?: string | Piece[], tick?: boolean }} Raw
 * @typedef {string | { t: number } | { u: number }} Piece
 * @typedef {{ kind: 'cond' | 'list', init: number[] }} Var
 * @typedef {{ name: string, spec: string[], props: string[], description: string, prog: Node_[], vars: Var[], raws: Raw[], fns: { deferred?: boolean, cfgs: number[] }[], steps: ({ set: [number, number[]][] } | { frame: number })[] }} Scenario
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
					return `${tab}<div ${attrs.join(' ')}>${kids(n.kids ?? [], suffix)}</div>`;
				}
				if ('if' in n) return `${tab}{#if v${n.var}}${kids(n.kids, suffix)}{/if}`;
				return `${tab}{#each v${n.var} as k${n.each} (k${n.each})}${kids(n.body, `${suffix}-\${k${n.each}}`)}{/each}`;
			})
			.join('\n');
	const body = nodes(s.prog, '', '\t');
	/** @type {string[]} */
	const names = [...new Set([...body.matchAll(/(?:in|out|transition|animate):([fa]\d+)/g)].map((m) => m[1]))].sort();
	const sets = s.steps.flatMap((t) => ('set' in t ? [t.set] : []));
	const raw = (/** @type {Raw} */ c, /** @type {number} */ i) => {
		const props = [];
		if (c.delay !== undefined) props.push(`delay: ${c.delay}`);
		if (c.duration !== undefined) props.push(`duration: ${c.duration}`);
		if (c.easing) props.push(`easing: easing.${c.easing}`);
		if (c.css) props.push(`css: css(key, ${JSON.stringify([c.css].flat())})`);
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

/**
 * A \`css\` function that returns the pieces; { t: k } is the number k * t, and { u: k } the number k * u.
 * @param {string} key @param {any[]} pieces
 */
const css = (key, pieces) => (/** @type {number} */ t, /** @type {number} */ u, /** @type {any[]} */ ...rest) => {
	log(key, 'css', t, u, ...rest);
	return pieces.map((p) => (typeof p === 'string' ? p : Number(('t' in p ? p.t * t : p.u * u).toFixed(6)))).join('');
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
	return deferred ? () => configs[i](key) : configs[i](key);
};

${s.fns.map((f, i) => `export const f${i} = make(${f.cfgs[0]}, ${Boolean(f.deferred)});`).join('\n')}
${anims.map((a) => `export const a${a} = (/** @type {Element} */ node) => configs[${a}](\`\${node.id} animate\`);`).join('\n')}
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
	return { prog: nodes(s.prog), raws: s.raws.map((c) => ({ ...c, css: Boolean(c.css) })), texts: s.raws.map((c) => [c.css ?? []].flat()), fns: s.fns, env: [...s.vars.map((v, i) => [i, v.init]), ...s.fns.map((_, i) => [n + i, [i]])], intro: true, steps: s.steps };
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
/** The number of keyframe intervals of the model for a duration. @param {number} d */
const intervals = (d) => Math.max(1, Math.ceil(d / (1000 / 60)));

/** The rational numbers of a value as decimal numbers. @param {string} v */
const decimal = (v) => v.replace(/-?\d+\/\d+/g, (q) => String(Number(num(q).toFixed(9))));

/**
 * The expected value of a property that a run with an easing function gives: the piece of the text for it, and the
 * data from which the test computes it for its number of keyframes. The value of the model is that for its number.
 * @param {string} prop @param {string} value @param {Raw} raw @param {string} key @param {any[]} play
 */
function eased(prop, value, raw, key, play) {
	const [, q, t1, target] = play.map(num);
	const pieces = [raw.css ?? []].flat();
	const i = pieces.findIndex((p) => typeof p === 'string' && p.trim().endsWith(`${prop}:`));
	const piece = pieces[i + 1];
	const unit = String(pieces[i + 2] ?? '').split(';')[0].trim();
	if (i < 0 || typeof piece !== 'object') return undefined;
	const n = intervals((raw.duration ?? 0) * Math.abs(target - t1));
	const p = [Math.floor(q * n + 1e-9), Math.floor(q * n + 1e-9) + 1].map((k) => {
		const t = t1 + (target - t1) * /** @type {any} */ (easings)[raw.easing ?? 'linear'](k / n);
		return 't' in piece ? piece.t * t : piece.u * (1 - t);
	});
	const want = p[0] + (p[1] - p[0]) * (q * n - Math.floor(q * n + 1e-9));
	if (Math.abs(want - parseFloat(decimal(value))) > 1e-6) throw new Error(`the model gives ${value} for ${prop}, not ${want}`);
	return { key, piece, unit, easing: raw.easing, t1, target, q };
}

/**
 * The expected calls of each step, for each directive of each element, and the styles of each element after it.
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
		/** @type {Record<string, Record<string, any>>} */
		const styles = {};
		for (const [label, values] of out.styles[i]) {
			if (label in styles) throw new Error(`two elements ${label}`);
			styles[label] = {};
			for (const [prop, value] of values) {
				if (!s.props.includes(prop)) throw new Error(`the property ${prop} is not in the list`);
				const play = out.plays[i].find((/** @type {any[]} */ p) => {
					const run = out.runs[p[0]];
					return run.el === label && s.raws[run.cfg].easing && String([s.raws[run.cfg].css].flat().filter((x) => typeof x === 'string').join('')).includes(prop);
				});
				const run = play && out.runs[play[0]];
				styles[label][prop] = (play && eased(prop, value, s.raws[run.cfg], `${run.el} ${DIRS[run.dir]}`, play)) || decimal(value);
			}
		}
		return { ...(step ? ('set' in step ? { set: true } : { frame: step.frame }) : {}), calls: logs, styles };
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
/** `prop: k * t unit`. @param {string} prop @param {number} k @param {string} [unit] @returns {Piece[]} */
const by = (prop, k, unit = 'px') => [`${prop}: `, { t: k }, unit];
/** The same with u. @param {string} prop @param {number} k @param {string} [unit] @returns {Piece[]} */
const byU = (prop, k, unit = 'px') => [`${prop}: `, { u: k }, unit];

/** Texts of `css` functions. @type {(string | Piece[])[]} */
const TEXTS = [
	['  width :\t', { t: 100 }, 'px ;\n opacity:', { u: 1 }, ';\n'],
	['margin-left: ', { t: 40 }, 'px;background-color:red;;height: 3px'],
	['color: blue; float: left; color :green;height:', { u: 7 }, 'px'],
	['--size: ', { t: 8 }, 'px; border-top-width:', { t: 6 }, 'px; ;opacity: 0'],
	';width: 5px',
	'height: 5px; width; opacity: 0',
	' ',
	'font-weight: bold;--Mixed-Case:1'
];
const DELAYED = [
	{ duration: 100, css: by('width', 100), tick: true },
	{ delay: 30, duration: 100, css: [...by('width', 100), '; ', ...byU('opacity', 1, '')], tick: true },
	{ delay: 50, css: by('height', 40), tick: true },
	{ delay: 30, duration: 50, css: byU('margin-left', 20), tick: true },
	{ delay: 30, duration: 50, tick: true }
];

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'parse',
		spec: ['transition.run.css-parse', 'transition.run.css'],
		description: 'Each property: value of the text that css returns sets the property, without white space around the names and values; the last one of a property counts, and what follows an empty declaration is ignored',
		props: ['width', 'opacity', 'margin-left', 'background-color', 'height', 'color', 'float', '--size', 'border-top-width', 'font-weight', '--Mixed-Case'],
		vars: [cond(false)],
		raws: TEXTS.map((css) => ({ duration: 100, css })),
		fns: plain(TEXTS.map(() => ({}))),
		prog: [{ if: 1, var: 0, kids: TEXTS.map((_, i) => el(i + 1, [both(i)])) }],
		steps: [{ set: [[0, ON]] }, ...frames(0, 25, 99, 100), { set: [[0, OFF]] }, ...frames(140, 200)]
	},
	{
		name: 'play',
		spec: ['transition.run.css', 'transition.run.css-upfront', 'transition.run.fill'],
		description: 'While a run plays, the styles are those of css(t, 1 - t) at the elapsed time, for intros at mount and later, outros and reversed runs, and css is called only when a run starts',
		props: ['width', 'opacity', 'height'],
		vars: [cond(true)],
		raws: [{ duration: 100, css: [...by('width', 100), ';', ...byU('opacity', 1, '')], tick: true }, { duration: 160, css: byU('height', 80) }, { duration: 60, css: by('width', 30, 'em') }],
		fns: plain([{}, {}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [only(1), outro(2)])] }, el(3, [both(1)])],
		steps: [...frames(0, 7, 50, 73, 99), { set: [[0, OFF]] }, ...frames(99, 120, 131), { set: [[0, ON]] }, ...frames(131, 150, 200, 300), { set: [[0, OFF]] }, ...frames(301, 333, 380, 400)]
	},
	{
		name: 'easing',
		spec: ['transition.run.css', 'transition.run.css-upfront'],
		description: 'With an easing function the styles are interpolated between the keyframes, whose progress is the easing of their fraction of the duration',
		props: ['width', 'opacity'],
		vars: [cond(false)],
		raws: ['cubicInOut', 'quadOut', 'linear'].map((easing) => ({ duration: 200, easing, css: [...by('width', 100), '; ', ...byU('opacity', 1, '')] })),
		fns: plain([{}, {}, {}]),
		prog: [{ if: 1, var: 0, kids: [0, 1, 2].map((i) => el(i + 1, [both(i)])) }],
		steps: [{ set: [[0, ON]] }, ...frames(0, 50, 93, 100), { set: [[0, OFF]] }, ...frames(110, 125, 400), { set: [[0, ON]] }, ...frames(477)]
	},
	{
		name: 'delay',
		spec: ['transition.run.intro-initial-state', 'transition.run.css-upfront', 'transition.run.css', 'transition.run.fill'],
		description: 'During the delay of an intro the element has the styles of css(0, 1), and tick has been called with (0, 1), from the end of the flush that requested it; an outro applies nothing during its delay',
		props: ['width', 'opacity', 'height', 'margin-left'],
		vars: [cond(true), cond(false)],
		raws: DELAYED,
		fns: plain(DELAYED),
		prog: [
			{ if: 1, var: 0, kids: DELAYED.map((_, i) => el(i + 1, [both(i)])) },
			{ if: 2, var: 1, kids: [el(6, [only(1), outro(3)]), el(7, [only(3)]), el(8, [outro(1)])] }
		],
		steps: [...frames(0, 29, 30, 40, 55), { set: [[1, ON]] }, ...frames(84, 85, 120, 300), { set: [[0, OFF], [1, OFF]] }, ...frames(329, 330, 349, 365, 400, 500)]
	},
	{
		name: 'replace-running',
		spec: ['transition.run.intro-initial-state', 'transition.run.css', 'transition.run.css-upfront'],
		description: 'An intro that replaces a running outro applies no styles and does not call tick during its delay: the outro goes on until the intro starts; an outro with a delay replaces an intro in the same way',
		props: ['width', 'opacity'],
		vars: [cond(false)],
		raws: [{ delay: 40, duration: 200, css: [...by('width', 100), '; ', ...byU('opacity', 1, '')], tick: true }],
		fns: [{ cfgs: [0] }, { cfgs: [0], deferred: true }],
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(20, 40, 120), { set: [[0, OFF]] }, ...frames(140, 159, 160, 180), { set: [[0, ON]] }, ...frames(190, 219, 220, 240), { set: [[0, OFF]] }, ...frames(250), { set: [[0, ON]] }, ...frames(260, 280, 285, 290, 300, 600)]
	},
	{
		name: 'replace-finished',
		spec: ['transition.run.intro-initial-state', 'transition.run.fill'],
		description: 'An outro that has finished keeps its last keyframe while its unit waits for another outro, and also during the delay of an intro that replaces it; an intro that finishes during the delay of the outro that replaces it keeps its last keyframe',
		props: ['width', 'opacity', 'height'],
		vars: [cond(true)],
		raws: [{ delay: 30, duration: 40, css: [...by('width', 100), '; ', ...byU('opacity', 1, '')], tick: true }, { duration: 200, css: by('height', 50) }],
		fns: plain([{}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)])] }],
		steps: [...frames(300), { set: [[0, OFF]] }, ...frames(330, 350, 370, 400), { set: [[0, ON]] }, ...frames(410, 429, 430, 460), { set: [[0, OFF]] }, ...frames(471, 489, 490, 510, 600), { set: [[0, ON]] }, ...frames(700, 900)]
	},
	{
		name: 'fill',
		spec: ['transition.run.fill', 'transition.run.css-upfront', 'transition.run.intro-initial-state'],
		description: 'An intro removes its styles when it finishes, and an outro keeps its last keyframe until its target is removed or selected again, also without a duration',
		props: ['width', 'height', 'margin-left', 'opacity'],
		vars: [cond(true)],
		raws: [{ duration: 50, css: by('width', 60) }, { duration: 200, css: [...by('height', 90), ';opacity: ', { u: 1 }] }, { css: [...by('margin-left', 10), ';', ...byU('opacity', 1, '')], tick: true }, { delay: 20, css: byU('margin-left', 9), tick: true }],
		fns: plain([{}, {}, {}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [both(0)]), el(2, [both(1)]), el(3, [both(2)]), el(4, [both(3)]), el(5, [only(1), outro(0)]), el(6, [outro(2)])] }],
		steps: [...frames(0, 49, 50, 100, 200), { set: [[0, OFF]] }, ...frames(219, 220, 249, 250, 330), { set: [[0, ON]] }, ...frames(340, 350, 500, 600), { set: [[0, OFF]] }, ...frames(700, 800)]
	},
	{
		name: 'each-group',
		spec: ['transition.run.fill', 'transition.run.intro-initial-state', 'transition.run.css'],
		description: 'Items whose outro has finished and that wait for the other items of their group keep their styles, and lose them after they are selected again',
		props: ['width', 'opacity'],
		vars: [list([1, 2, 3])],
		raws: [{ delay: 10, duration: 100, css: [...by('width', 100), '; ', ...byU('opacity', 1, '')], tick: true }],
		fns: plain([{}]),
		prog: [{ each: 1, var: 0, body: [el(1, [both(0)])] }],
		steps: [
			...frames(5, 60, 200), { set: [[0, [2, 3]]] }, ...frames(250), { set: [[0, []]] }, ...frames(280, 315, 320), { set: [[0, [3, 1, 4]]] }, ...frames(325, 330, 380, 600)
		]
	},
	{
		name: 'in-out',
		spec: ['transition.run.css', 'transition.run.fill', 'transition.run.css-upfront'],
		description: 'The styles of an in: and an out: directive of one element are applied together, and content that is selected again loses the styles of the outro',
		props: ['width', 'height', 'opacity'],
		vars: [cond(false)],
		raws: [{ duration: 200, css: by('width', 100) }, { duration: 80, css: [...byU('height', 40), '; opacity: 0.5'], tick: true }],
		fns: plain([{}, {}]),
		prog: [{ if: 1, var: 0, kids: [el(1, [only(0), outro(1)]), el(2, [outro(0)]), el(3, [only(1)])] }],
		steps: [{ set: [[0, ON]] }, ...frames(50), { set: [[0, OFF]] }, ...frames(60, 100, 140), { set: [[0, ON]] }, ...frames(150, 200), { set: [[0, OFF]] }, ...frames(290, 380, 420)]
	},
	{
		name: 'animate',
		spec: ['transition.run.css', 'transition.run.css-upfront', 'transition.run.fill', 'transition.run.intro-initial-state'],
		description: 'The runs of animate: directives apply css(0, 1) during their delay, the keyframes while they play, and nothing afterwards, together with the styles of the transitions',
		props: ['margin-left', 'opacity'],
		vars: [list([1, 2, 3])],
		raws: [{ delay: 20, duration: 100, css: by('margin-left', 100) }, { duration: 50, css: by('opacity', 1, '') }],
		fns: plain([{}, {}]),
		prog: [{ each: 1, var: 0, body: [el(1, [both(1)], { anim: 0 })] }],
		steps: [...frames(100), { set: [[0, [2, 1, 3]]] }, ...frames(119, 120, 170), { set: [[0, [1, 2]]] }, ...frames(180, 195, 230, 270, 400)]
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
		const ds = [[both(n(4))], [only(n(2)), outro(2 + n(2))], [both(n(4))], [outro(n(4))]][n(4)];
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
		spec: ['transition.run.css', 'transition.run.css-upfront', 'transition.run.fill', 'transition.run.intro-initial-state'],
		props: ['width', 'opacity', 'height', 'margin-left'],
		description: 'The styles of a random template with transitions after random steps',
		vars: [cond(false), cond(true), list([1, 2])],
		raws: [
			{ duration: 100, css: by('width', 100), tick: true },
			{ delay: 20, duration: 100, css: [...byU('opacity', 1, ''), '; ', ...by('height', 50)], tick: true },
			{ css: by('margin-left', 10), tick: true },
			{ delay: 30, css: byU('margin-left', 10) }
		],
		fns: [{ cfgs: [0] }, { cfgs: [1], deferred: n(2) === 0 }, { cfgs: [2], deferred: n(2) === 0 }, { cfgs: [3] }],
		prog: [{ if: ++id, var: 0, kids: nodes(1) }, { each: ++id, var: 2, body: [el(++id, dirs())] }],
		steps
	};
}
/** Seeds; a scenario whose expected log depends on the order within a frame is skipped. @type {number[]} */
const SEEDS = Array.from({ length: 24 }, (_, i) => i + 1);
const RANDOM = 6;

// ---- the tests -----------------------------------------------------------------------------------
const TEST = (/** @type {Scenario} */ s, /** @type {any[]} */ steps) => `// Generated by tools/lean-packages/13-transitions-06.js from the Lean model
// (formal/lean/SvelteRender/Pkg13Transitions06.lean, Annex D). Do not edit: regenerate.
import * as easing from 'svelte/easing';
import { defineTest } from '#harness';

/**
 * What the mount and each step do. \`calls\`: for each directive of each element, in order: [time, 'tick', t, u],
 * [time, 'css', t, u], or [time, 'keyframes', t1, target, easing] for the calls of css of a run that starts.
 * \`styles\`: for each element, the properties that it has after the step (it has no others of \`props\`); an object
 * is a value between two keyframes of a run with an easing function, at the fraction q of its duration.
 * @type {any[]}
 */
const steps = [
${steps.map((x) => '\t' + JSON.stringify(x)).join(',\n')}
];
const props = ${JSON.stringify(s.props)};

export default defineTest({
	spec: ${JSON.stringify(s.spec)},
	description: ${JSON.stringify(`${s.description} (generated from the Lean model; client only: hydration plays no intros)`)},
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, raf, logs, window }) {
		const near = (/** @type {number} */ a, /** @type {number} */ b) => typeof a === 'number' && Math.abs(a - b) < 1e-9;
		const original = window.Element.prototype.getBoundingClientRect;
		const animate = window.Element.prototype.animate;
		/** The animations that set a property. */
		const styling = new Set();
		// \`currentTime\` of the fake animations is that of the last update: a run that reads the progress of a run
		// whose animation was created later would get an old value. Web Animations compute it from the clock
		window.Element.prototype.animate = function (/** @type {any} */ keyframes, /** @type {any} */ options) {
			const animation = animate.call(this, keyframes, options);
			if ([keyframes].flat().some((k) => k && Object.keys(k).some((name) => !['offset', 'easing', 'composite'].includes(name)))) styling.add(animation);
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
			/** The number of keyframe intervals of the last run of each directive. @type {Record<string, number>} */
			const intervals = {};
			for (const [i, step] of steps.entries()) {
				if (step.set) {
					buttons[sets++].click();
					flushSync();
				} else if (step.frame !== undefined) raf.tick(step.frame);
				const lines = logs.slice(start).map((l) => JSON.parse(String(l)));
				start = logs.length;
				/** @type {Record<string, any[][]>} */
				const actual = {};
				for (const [key, ...entry] of lines) (actual[key] ??= []).push(entry);
				const at = 'step ' + i + (step.frame === undefined ? '' : ' (frame at ' + step.frame + ')') + ', ';
				assert.deepEqual(Object.keys(actual).sort(), Object.keys(step.calls).sort(), at + 'directives that called css or tick: ' + JSON.stringify(actual));
				for (const key of Object.keys(actual)) {
					const got = actual[key];
					const text = at + key + ': ' + JSON.stringify(got);
					let k = 0;
					for (const [time, name, ...args] of step.calls[key]) {
						if (name === 'keyframes') {
							const [t1, target, ease] = args;
							let n = k;
							while (n < got.length && got[n][1] === 'css') n++;
							const calls = got.slice(k, n);
							k = n;
							assert.ok(calls.length >= 2, text + ': at least two keyframes');
							intervals[key] = calls.length - 1;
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
					assert.equal(k, got.length, text + ': nothing else, expected ' + JSON.stringify(step.calls[key]));
				}
				const elements = [...target.querySelectorAll('output div')];
				assert.deepEqual(elements.map((e) => e.id).sort(), Object.keys(step.styles).sort(), at + 'elements');
				for (const element of elements) {
					// the fake animations write the inline style, which hides an animation that stays below another one
					if (Object.keys(step.styles[element.id]).length === 0) {
						assert.ok(!element.getAnimations().some((a) => styling.has(a)), at + element.id + ' has no styles, but an animation that applies some');
					}
					const style = /** @type {any} */ (element).style;
					for (const prop of props) {
						const got = String(style.getPropertyValue(prop) || (prop.startsWith('--') && style[prop]) || '');
						let want = step.styles[element.id][prop] ?? '';
						if (typeof want === 'object') {
							const { key, piece, unit, easing: ease, t1, target, q } = want;
							const y = q * intervals[key];
							const k = Math.floor(y + 1e-9);
							const [a, b] = [k, k + 1].map((j) => {
								const t = t1 + (target - t1) * /** @type {any} */ (easing)[ease](j / intervals[key]);
								return 't' in piece ? piece.t * t : piece.u * (1 - t);
							});
							want = a + (b - a) * (y - k) + unit;
						}
						// jsdom rounds numbers to 4 decimals
						const [x, y] = [got, want].map((v) => /** @type {string[]} */ (/^(-?[\\d.]*(?:e-?\\d+)?)([^]*)$/.exec(v)));
						assert.ok(x[2] === y[2] && (x[1] === y[1] || (x[1] !== '' && y[1] !== '' && Math.abs(Number(x[1]) - Number(y[1])) < 1.01e-4)), at + element.id + ', ' + prop + ': "' + got + '", expected "' + want + '"');
					}
				}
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
const outs = JSON.parse(execFileSync(BIN, ['transition-styles'], { input: JSON.stringify(all.map(input)), encoding: 'utf8', maxBuffer: 1 << 28 }));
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
