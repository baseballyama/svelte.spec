#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-04) for `slide` and `draw` of
 * svelte/transition (sec-transition-slide, sec-transition-draw), from the Lean model of
 * SvelteRender/Pkg21StdlibMotion04*.lean: the command `svelte-model slide-draw`, which runs
 * `transition`, `specDecls` and `step`, the functions that the theorems are about.
 *
 * - slide-axis-y, slide-axis-other: configuration and declarations (lib.transition.slide.config, .css, .axis-x);
 * - slide-unresolved: each dimension with and without a number (lib.transition.slide.unresolved);
 * - slide-display, slide-display-prod: the values of `display` that make `slide` warn (lib.transition.slide.warning);
 * - slide-warning-once: calls before and after microtask checkpoints (lib.transition.slide.warning-once);
 * - draw-length: `stroke-linecap` and stroke widths (lib.transition.draw.length, .css);
 * - draw-duration: `duration`, `speed`, `delay` and `easing` (lib.transition.draw.duration, .config).
 *
 * Before it writes, the script checks the model itself, and fails if
 * - src/transition/index.js of the reference is not a text that lib/transition-ast.js reads (it compares
 *   the statement of the warning), or its regular expression is not that of the model (the terms of
 *   `slide` and `draw` are compared by 21-stdlib-motion-03.js);
 * - on 400 pseudorandom calls, the declarations of the clause and those of the real module in Node.js,
 *   with stubs of `getComputedStyle` and of the elements whose answers change between the call and `css`,
 *   differ, or the text of `css`, a duration, delay or easing.
 *
 *   node tools/lean-packages/21-stdlib-motion-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import * as library from 'svelte/transition';
import { transitionTerms } from './lib/transition-ast.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-21-stdlib-motion-04');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const model = (/** @type {any} */ input) => {
	const out = JSON.parse(execFileSync(BIN, ['slide-draw'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(out.error);
	return out;
};

// ---- the statement of the warning ---------------------------------------------------------------
{
	const code = fs.readFileSync(path.join(ROOT, 'node_modules/svelte/src/transition/index.js'), 'utf8');
	transitionTerms(code);
	const source = model({ regExp: true });
	if (!code.includes(`/${source}/.test(style.display)`)) throw new Error(`the regular expression of the model is ${source}`);
}

// ---- values ---------------------------------------------------------------------------------------
/** A Number in the notation of the model. */
function encode(/** @type {number} */ x) {
	if (!Number.isFinite(x)) return String(x);
	if (x === 0) return Object.is(x, -0) ? '-0' : '0';
	let e = 0;
	while (!Number.isInteger(x)) (x *= 2), e--;
	while (Math.abs(x) >= 2 ** 53) (x /= 2), e++;
	return [x, e];
}
const number = (/** @type {any} */ v) => (typeof v === 'string' ? Number(v) : Number(v[0]) * 2 ** v[1]);

/** The functions of the user, `userCall` of the model. */
const fns = [(/** @type {number} */ x) => x, (/** @type {number} */ x) => 1 - x, (/** @type {number} */ x) => x * 2];
const FNS = '[(x) => x, (x) => 1 - x, (x) => x * 2]';

function encodeValue(/** @type {any} */ v) {
	if (v === undefined) return 'undefined';
	if (v === null) return 'null';
	if (typeof v === 'number') return { num: encode(v) };
	if (typeof v === 'string') return { str: v };
	return { fn: fns.indexOf(v) };
}
/** A value as JavaScript source. */
const js = (/** @type {any} */ v) =>
	typeof v === 'function' ? `fns[${fns.indexOf(v)}]` : Object.is(v, -0) ? '-0' : typeof v === 'string' ? JSON.stringify(v) : String(v);
const jsObject = (/** @type {Record<string, any>} */ o) => (Object.keys(o).length ? `{ ${Object.entries(o).map(([k, v]) => `${k}: ${js(v)}`).join(', ')} }` : '{}');

/**
 * A call: the computed styles, the parameters (undefined: omitted) and the arguments of css.
 * @typedef {{ fn: 'slide' | 'draw', style: Record<string, string>, params?: Record<string, any>, length?: number, calls: Array<[number, number]> }} Call
 */
const SAMPLES = [0, 0.125, 0.4, 0.5, 0.75, 1];
const paramsOf = (/** @type {Record<string, any> | undefined} */ p) => (p ? { props: Object.entries(p).map(([k, v]) => [k, encodeValue(v)]) } : 'undefined');

/** The declarations of a css text, normalized as sec-stdlib-motion-conventions allows. */
const decls = (/** @type {string} */ css) =>
	css.split(';').map((s) => s.trim()).filter(Boolean).map((s) => {
		const i = s.indexOf(':');
		return [s.slice(0, i).trim(), s.slice(i + 1).trim()];
	});

function sameValue(/** @type {any} */ modelled, /** @type {any} */ actual) {
	if (typeof modelled !== 'object') return modelled === encodeValue(actual);
	if ('num' in modelled) return Object.is(number(modelled.num), actual) || Math.abs(number(modelled.num) - actual) <= 1e-12 * Math.max(1, Math.abs(actual));
	if ('str' in modelled) return actual === modelled.str;
	if ('fn' in modelled) return actual === fns[modelled.fn];
	return typeof actual === 'function' && !fns.includes(actual);
}

/** The computed styles at the calls of css: none of them may have an effect. */
const LATER = /** @type {Record<string, string>} */ ({
	opacity: '0.111', strokeLinecap: 'round', strokeWidth: '555px',
	...Object.fromEntries(['height', 'width', ...['Top', 'Bottom', 'Left', 'Right'].flatMap((s) => [`padding${s}`, `margin${s}`, `border${s}Width`])].map((p) => [p, '333px']))
});

/** The results of the model for a list of calls, compared with the module in Node.js. */
function results(/** @type {Call[]} */ calls) {
	const outs = model({
		calls: calls.map((c) => ({ fn: c.fn, style: c.style, later: LATER, length: encode(c.length ?? 0), params: paramsOf(c.params), calls: c.calls.map((x) => x.map(encode)), samples: SAMPLES.map(encode) }))
	});
	calls.forEach((c, i) => {
		const out = outs[i];
		let style = c.style;
		let length = c.length ?? 0;
		const node = /** @type {any} */ ({ getTotalLength: () => length });
		// a live declaration, as in CSSOM
		/** @type {any} */ (globalThis).getComputedStyle = () => new Proxy({}, { get: (_, p) => style[/** @type {string} */ (p)] ?? '' });
		const config = /** @type {any} */ (library[c.fn](node, c.params));
		// css uses the values of the time of the call
		(style = LATER), (length = 7777);
		const fail = (/** @type {string} */ what, /** @type {any} */ a, /** @type {any} */ b) => {
			throw new Error(`${what} differs for ${JSON.stringify(c)} ${jsObject(c.params ?? {})}:\nmodel     ${JSON.stringify(a)}\nreference ${JSON.stringify(b)}`);
		};
		for (const k of ['delay', 'duration', 'easing']) if (!sameValue(out[k], config[k])) fail(k, out[k], String(config[k]));
		if (typeof config.easing === 'function') SAMPLES.forEach((t, j) => sameValue(out.samples[j], config.easing(t)) || fail(`easing(${t})`, out.samples[j], config.easing(t)));
		c.calls.forEach((x, j) => {
			const actual = decls(config.css(...x));
			if (JSON.stringify(actual) !== JSON.stringify(out.decls[j])) fail('the declaration list', out.decls[j], actual);
			// the text of the model for the source is that of the module too, character for character
			if (config.css(...x) !== out.css[j]) fail('the text', out.css[j], config.css(...x));
		});
	});
	return outs;
}

// ---- the model against the module on pseudorandom calls ----------------------------------------
{
	let state = 2104n;
	const random = () => {
		state = (state * 6364136223846793005n + 1442695040888963407n) & 0xffffffffffffffffn;
		return Number(state >> 11n) * 2 ** -53;
	};
	const pick = (/** @type {any[]} */ l) => l[Math.floor(random() * l.length)];
	const length = () => pick(['auto', '', '0px', '-3px', '50%', '.5px', '+2px', '.px', ' 7px', `${Math.round(random() * 1e4) / 100}px`]);
	const pools = /** @type {Record<string, () => any>} */ ({
		delay: () => pick([undefined, null, 100, random() * 1000]),
		duration: () => pick([undefined, undefined, null, 0, 250, 'x', fns[2]]),
		easing: () => pick([undefined, null, ...fns]),
		axis: () => pick([undefined, null, 'x', 'y', 'y', 'z', '', 1]),
		speed: () => pick([undefined, null, 0, 0.5, '2', random() * 3])
	});
	/** @type {Call[]} */
	const calls = [];
	for (let i = 0; i < 400; i++) {
		const fn = i % 2 ? 'slide' : 'draw';
		const names = ['delay', 'duration', 'easing', fn === 'slide' ? 'axis' : 'speed'];
		calls.push({
			fn,
			style: {
				opacity: pick(['0', '1', '0.5', String(Math.round(random() * 1e6) / 1e6)]), height: length(), width: length(),
				...Object.fromEntries(['Top', 'Bottom', 'Left', 'Right'].flatMap((s) => [[`padding${s}`, length()], [`margin${s}`, length()], [`border${s}Width`, length()]])),
				strokeLinecap: pick(['butt', 'round', 'square', '']),
				strokeWidth: pick(['1px', '2.75px', '10px', '0.5px', '12', 'none'])
			},
			length: pick([0, 100, random() * 300]),
			params: i < 2 ? undefined : Object.fromEntries(names.filter(() => random() < 0.6).map((k) => [k, pools[k]()])),
			calls: [[0, 1], [1, 0], [random(), random()], [pick([-0, NaN, Infinity, 1e-9, 0.05, 3]), pick([-0, NaN, -Infinity, 1e-300, -2])]]
		});
	}
	results(calls);
}

// ---- tests ----------------------------------------------------------------------------------------
const kebab = (/** @type {string} */ s) => s.replace(/[A-Z]/g, (c) => '-' + c.toLowerCase());
const cssOf = (/** @type {Record<string, string>} */ style) => Object.entries(style).map(([k, v]) => `${kebab(k)}: ${v}`).join('; ');

/** @type {Map<string, string>} */
const files = new Map();
const HEAD = `// Generated by tools/lean-packages/21-stdlib-motion-04.js from the Lean model of slide and draw
// (formal/lean/SvelteRender/Pkg21StdlibMotion04*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
const CLIENT = ' (client only: the functions read computed styles of DOM elements)';

const outValue = (/** @type {any} */ v) => (typeof v === 'string' ? v : 'num' in v ? js(number(v.num)) : 'str' in v ? JSON.stringify(v.str) : `fns[${v.fn}]`);

/** A test of calls: configuration and declarations. */
function emitCalls(/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {Call[]} */ calls) {
	const outs = results(calls);
	const rows = calls.map((c, i) => {
		const out = outs[i];
		const easing = out.easing === 'null' || 'fn' in out.easing ? outValue(out.easing) : `[${out.samples.map(outValue).join(', ')}]`;
		const css = c.calls.map(([t, u], j) => `[${js(t)}, ${js(u)}, ${JSON.stringify(out.decls[j])}]`);
		return `\t{ style: ${JSON.stringify(cssOf(c.style))},${c.length === undefined ? '' : ` length: ${c.length},`} params: ${c.params ? jsObject(c.params) : 'undefined'},
		delay: ${outValue(out.delay)}, duration: ${outValue(out.duration)}, easing: ${easing},
		css: [${css.join(', ')}] }`;
	});
	files.set(`${name}/main.svelte.js`, `export * from 'svelte/transition';\n`);
	files.set(
		`${name}/test.js`,
		`${HEAD}
/** Functions given as parameters. */
const fns = ${FNS};
const SAMPLES = ${JSON.stringify(SAMPLES)};

/** The calls: \`easing\` is the given value, or a list of values at SAMPLES; \`css\` has t, u and the declarations. */
const rows = [
${rows.join(',\n')}
];

/** The tolerance of sec-stdlib-motion-conventions. */
const close = (a, b) => Object.is(a, b) || Math.abs(a - b) <= 1e-9 * Math.max(1, Math.abs(b));
const same = (a, b) => (typeof a === 'number' && typeof b === 'number' ? close(a, b) : a === b);

/** The declarations of a css text. */
const decls = (css) => css.split(';').map((s) => s.trim()).filter(Boolean).map((s) => {
	const i = s.indexOf(':');
	return [s.slice(0, i).trim(), s.slice(i + 1).trim()];
});
/** A number and its unit, or a text. */
const value = (s) => /^(-?(?:\\d+\\.?\\d*|\\.\\d+)(?:e[-+]?\\d+)?)([a-z%]*)$/.exec(s);
const sameText = (a, b) => {
	const x = value(a), y = value(b);
	return x && y ? close(Number(x[1]), Number(y[1])) && x[2] === y[2] : a === b;
};

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(description + CLIENT)},
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert }) {
		rows.forEach((row, i) => {
			const node = document.createElement('div');
			node.setAttribute('style', row.style);
			// jsdom has no SVG geometry
			node.getTotalLength = () => row.length;
			document.body.append(node);
			const message = 'row ' + i;
			const config = row.params ? module.${calls[0].fn}(node, row.params) : module.${calls[0].fn}(node);
			for (const k of ['delay', 'duration']) assert.ok(same(config[k], row[k]), message + ': ' + k + ' is ' + String(config[k]) + ', not ' + String(row[k]));
			if (!Array.isArray(row.easing)) assert.equal(config.easing, row.easing, message + ': easing');
			else SAMPLES.forEach((t, j) => assert.ok(close(config.easing(t), row.easing[j]), message + ': easing(' + t + ') is ' + config.easing(t) + ', not ' + row.easing[j]));
			// css uses the values of the time of the call (sec-svelte-transition)
			node.setAttribute('style', ${JSON.stringify(cssOf({ borderStyle: 'solid', ...LATER }))});
			node.getTotalLength = () => 7777;
			for (const [t, u, expected] of row.css) {
				const actual = decls(config.css(t, u));
				const ok = actual.length === expected.length && actual.every(([p, v], j) => p === expected[j][0] && sameText(v, expected[j][1]));
				if (!ok) assert.deepEqual(actual, expected, message + ', css(' + t + ', ' + u + ')');
			}
			node.remove();
		});
	}
});
`
	);
}

/** A box with a different number for every dimension. */
const BOX = {
	opacity: '0.8', borderStyle: 'solid',
	height: '40px', paddingTop: '2px', paddingBottom: '4px', marginTop: '6px', marginBottom: '8px', borderTopWidth: '1px', borderBottomWidth: '3px',
	width: '80px', paddingLeft: '10px', paddingRight: '12px', marginLeft: '14px', marginRight: '16px', borderLeftWidth: '5px', borderRightWidth: '7px'
};
// t * 20 is below 1 only for the second call; u is not 1 - t in the last one
/** @type {Array<[number, number]>} */
const TU = [[0, 1], [0.03, 0.97], [0.5, 0.5], [1, 0], [0.7, 0.9]];
const slide = (/** @type {Record<string, any> | undefined} */ params, style = BOX, calls = TU) => /** @type {Call} */ ({ fn: 'slide', style, params, calls });

emitCalls(
	'slide-axis-y',
	['lib.transition.slide.config', 'lib.transition.slide.css'],
	'slide without parameters, with undefined ones and with axis "y": delay, duration and easing, and the declarations of the vertical dimensions',
	[slide(undefined), slide({ axis: undefined, delay: undefined, duration: undefined, easing: undefined }, BOX, [[0.5, 0.5]]),
		slide({ axis: 'y', delay: 150, duration: 1200, easing: fns[1] }, BOX, [[0.5, 0.5]]), slide({ delay: null, duration: null, easing: null }, BOX, [[0.5, 0.5]])]
);
emitCalls(
	'slide-axis-other',
	['lib.transition.slide.axis-x'],
	'slide with axis "x", another String, null and a Number uses the horizontal dimensions and min-width',
	[slide({ axis: 'x' }), ...['z', 'Y', '', null, 1].map((axis) => slide({ axis }, BOX, [[0.5, 0.5]]))]
);
{
	// the element is not rendered, so the computed values of its dimensions are not used values
	const hidden = { ...BOX, display: 'none' };
	/** @type {Array<[number, number]>} */
	const half = [[0.5, 0.5]];
	const autoOf = (/** @type {string[]} */ ...names) => ({ ...hidden, ...Object.fromEntries(names.map((n) => [n, 'auto'])) });
	emitCalls(
		'slide-unresolved',
		['lib.transition.slide.unresolved'],
		'slide of an element that is not rendered: a dimension with the computed value auto is left out, alone or with others, on both axes, and one with a percentage is not',
		[
			slide({}, autoOf('height'), half), slide({}, autoOf('marginTop'), half), slide({}, autoOf('marginBottom'), half), slide({}, autoOf('height', 'marginTop', 'marginBottom'), half),
			slide({ axis: 'x' }, autoOf('width'), half), slide({ axis: 'x' }, autoOf('marginLeft'), half), slide({ axis: 'x' }, autoOf('marginRight', 'height'), half),
			slide({}, { ...hidden, height: '50%' }, half)
		]
	);
}

const draw = (/** @type {Record<string, any> | undefined} */ params, strokeLinecap = 'butt', strokeWidth = '4px', length = 100, calls = /** @type {Array<[number, number]>} */ ([[0.5, 0.5]])) =>
	/** @type {Call} */ ({ fn: 'draw', style: { strokeLinecap, strokeWidth }, length, params, calls });
emitCalls(
	'draw-length',
	['lib.transition.draw.length', 'lib.transition.draw.css'],
	'the length that draw uses for stroke-dasharray, stroke-dashoffset and the duration: the integer part of the stroke width is added for the line caps round and square, not for butt',
	[
		draw(undefined, 'butt', '4px', 100, TU), draw(undefined, 'round', '4px', 100, TU), draw({ speed: 0.5 }, 'square', '4px'),
		draw({ speed: 0.5 }, 'butt', '2.75px'), draw({ speed: 0.5 }, 'round', '2.75px'), draw({}, 'square', '0.9px', 33.5), draw({}, 'round', '12.5px', 0)
	]
);
emitCalls(
	'draw-duration',
	['lib.transition.draw.config', 'lib.transition.draw.duration'],
	'the configuration of draw: 800, the length divided by speed, a duration function called with the length, and a duration that hides speed, with the defaults of delay and easing',
	[
		draw(undefined), draw({ delay: undefined, duration: undefined, easing: undefined, speed: undefined }), draw({ speed: 0.4 }, 'round'), draw({ speed: 0 }),
		draw({ duration: fns[2] }, 'round'), draw({ duration: fns[2], speed: 0.4 }), draw({ duration: 250, speed: 0.4 }), draw({ duration: 0, speed: 0.4 }), draw({ duration: null, speed: 0.4 }),
		draw({ delay: 150, easing: fns[1] }), draw({ delay: null, easing: null })
	]
);

// ---- the warning ----------------------------------------------------------------------------------
/** @typedef {'checkpoint' | 'queue' | { fn: string, display: string, params?: Record<string, any> }} Step */
/** A test of a program: the warnings of each step. */
function emitProgram(/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {boolean} */ dev, /** @type {Step[]} */ steps) {
	const out = /** @type {string[][]} */ (model({ dev, program: steps.map((s) => (typeof s === 'string' ? s : { fn: s.fn, display: s.display, params: paramsOf(s.params) })) }));
	const rows = steps.map((s, i) => (typeof s === 'string' ? `\t${JSON.stringify(s)}` : `\t[${JSON.stringify(s.fn)}, ${JSON.stringify(s.display)}, ${out[i].length}${s.params ? `, ${jsObject(s.params)}` : ''}]`));
	files.set(`${name}/main.svelte.js`, `export * from 'svelte/transition';\n`);
	files.set(
		`${name}/test.js`,
		`${HEAD}
/**
 * The steps: a call (function, display, the number of warnings that it emits, parameters), "queue" (a
 * microtask is queued) or "checkpoint" (the test goes on in a task that was queued before the calls since the last
 * "checkpoint", so a microtask checkpoint has completed, and no task that these calls queued has run).
 */
const steps = [
${rows.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(description + CLIENT)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: ${dev} },
	// test() inspects the warnings itself
	level: 'diagnostic',
	runtimeWarnings: ${JSON.stringify(out.flat())},
	async test({ module, assert, warnings }) {
		const task = () => new Promise((fulfil) => setTimeout(fulfil));
		let next = task();
		for (const [i, step] of steps.entries()) {
			if (step === 'checkpoint') {
				await next;
				next = task();
				continue;
			}
			if (step === 'queue') {
				queueMicrotask(() => {});
				continue;
			}
			const [fn, display, expected, params] = step;
			const node = document.createElement('div');
			node.setAttribute('style', 'display: ' + display);
			document.body.append(node);
			const before = warnings.length;
			assert.equal(typeof module[fn](node, params).css, 'function');
			assert.deepEqual([...warnings].slice(before), Array(expected).fill('transition_slide_display'), 'step ' + i + ': ' + fn + ' with display: ' + display);
			node.remove();
		}
	}
});
`
	);
}

const DISPLAYS = ['inline', 'block', 'inline-block', 'inline-flex', 'flex', 'inline-grid', 'grid', 'table', 'inline-table', 'none', 'table-row', 'table-cell', 'flow-root', 'contents', 'list-item'];
const each = (/** @type {string[]} */ l) => l.flatMap((display) => /** @type {Step[]} */ ([{ fn: 'slide', display }, 'checkpoint']));
emitProgram('slide-display', ['lib.transition.slide.warning'], 'in development mode slide warns once for each display that contains contents, inline or table, and not for the others; fade does not warn', true, [
	...each(DISPLAYS), { fn: 'fade', display: 'inline' }, 'checkpoint', { fn: 'slide', display: 'inline', params: { axis: 'x', duration: 0 } }
]);
emitProgram('slide-display-prod', ['lib.transition.slide.warning'], 'in production mode slide warns for no display', false, each(['inline', 'inline-block', 'table', 'table-cell', 'contents', 'block']));
emitProgram(
	'slide-warning-once', ['lib.transition.slide.warning-once'],
	'after a warning slide does not warn before the next microtask checkpoint, for any element and display, and warns again after it; a call that does not warn does not hide the next one',
	true,
	[
		{ fn: 'slide', display: 'inline' }, { fn: 'slide', display: 'inline' }, { fn: 'slide', display: 'contents' }, 'queue', { fn: 'slide', display: 'table' }, 'checkpoint',
		{ fn: 'slide', display: 'table' }, { fn: 'slide', display: 'inline' }, 'checkpoint', 'checkpoint',
		{ fn: 'slide', display: 'block' }, { fn: 'fade', display: 'inline' }, { fn: 'slide', display: 'inline' }, { fn: 'slide', display: 'block' }, { fn: 'slide', display: 'inline' }, 'checkpoint',
		{ fn: 'slide', display: 'inline' }
	]
);

// ---- output -------------------------------------------------------------------------------------
const existing = new Set(fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : []);
if (check) {
	const problems = [];
	for (const [f, text] of files) {
		if (!existing.has(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of existing) if (!files.has(f)) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${files.size / 2} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`wrote ${files.size / 2} tests to ${path.relative(ROOT, OUT)}`);
}
